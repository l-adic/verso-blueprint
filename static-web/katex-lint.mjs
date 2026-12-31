import { createInterface } from "node:readline";
import { renderFormula } from "../src/VersoBlueprint/Commands/preview-runtime-hydration.mjs";

function sanitizeMessage(message) {
  return String(message ?? "")
    .replace(/\u0332/g, "")
    .replace(/\s+/g, " ")
    .trim();
}

function readPayload(raw) {
  if (!raw) return null;
  try {
    return JSON.parse(raw);
  } catch {
    return null;
  }
}

function loadKatex(katexSource) {
  if (typeof katexSource !== "string" || !katexSource) return null;
  try {
    const katexModule = { exports: {} };
    // This is Verso's compile-time embedded KaTeX distribution, not user input.
    Function("module", "exports", katexSource)(
      katexModule,
      katexModule.exports
    );
    const loaded = katexModule.exports?.default ?? katexModule.exports;
    return typeof loaded.renderToString === "function" ? loaded : null;
  } catch {
    return null;
  }
}

function toCodepointIndex(input, utf16Index) {
  return Array.from(input.slice(0, utf16Index)).length;
}

function toCodepointLength(input, utf16Start, utf16Length) {
  return Array.from(input.slice(utf16Start, utf16Start + utf16Length)).length;
}

function renderError(
  error,
  input,
  { sourceText = null, sourceOffsetUtf16 = 0, inPrelude = null } = {}
) {
  const positionUtf16 =
    typeof error === "object" &&
    error !== null &&
    typeof error.position === "number"
      ? error.position
      : null;
  const lengthUtf16 =
    typeof error === "object" &&
    error !== null &&
    typeof error.length === "number"
      ? error.length
      : null;
  const resolvedPrelude =
    typeof inPrelude === "boolean"
      ? inPrelude
      : typeof positionUtf16 === "number" && positionUtf16 < sourceOffsetUtf16;
  const position =
    typeof positionUtf16 === "number"
      ? toCodepointIndex(input, positionUtf16)
      : null;
  const length =
    typeof positionUtf16 === "number" && typeof lengthUtf16 === "number"
      ? toCodepointLength(input, positionUtf16, lengthUtf16)
      : null;
  const sourcePosition =
    sourceText !== null &&
    !resolvedPrelude &&
    typeof positionUtf16 === "number"
      ? toCodepointIndex(sourceText, Math.max(positionUtf16 - sourceOffsetUtf16, 0))
      : null;
  const sourceLength =
    sourceText !== null &&
    !resolvedPrelude &&
    typeof positionUtf16 === "number" &&
    typeof lengthUtf16 === "number"
      ? toCodepointLength(
          sourceText,
          Math.max(positionUtf16 - sourceOffsetUtf16, 0),
          lengthUtf16
        )
      : null;
  const message = sanitizeMessage(
    typeof error === "object" &&
      error !== null &&
      typeof error.rawMessage === "string"
      ? error.rawMessage
      : error instanceof Error
        ? error.message
        : String(error)
  );
  return {
    ok: false,
    message,
    position,
    length,
    sourcePosition,
    sourceLength,
    inPrelude: resolvedPrelude,
  };
}

function renderSuccess() {
  return {
    ok: true,
    message: "",
    position: null,
    length: null,
    sourcePosition: null,
    sourceLength: null,
    inPrelude: false,
  };
}

function lintPayload(payload, katex, preludeCache = null) {
  if (!payload || typeof payload.source !== "string") return null;

  const texPrelude =
    typeof payload.texPrelude === "string" ? payload.texPrelude.trim() : "";
  const source = payload.source;
  const displayMode = payload.mode === "display";
  const combinedInput = texPrelude ? `${texPrelude}\n${source}` : source;
  const sourceOffset = texPrelude ? texPrelude.length + 1 : 0;

  let preludeError = null;
  if (texPrelude && preludeCache?.has(texPrelude)) {
    preludeError = preludeCache.get(texPrelude);
  } else if (texPrelude) {
    try {
      katex.renderToString(texPrelude, {
        throwOnError: true,
        displayMode: false,
      });
    } catch (error) {
      preludeError = renderError(error, texPrelude, { inPrelude: true });
    }
    preludeCache?.set(texPrelude, preludeError);
  }

  if (preludeError) return preludeError;

  try {
    katex.renderToString(combinedInput, { throwOnError: true, displayMode });
    return renderSuccess();
  } catch (error) {
    return renderError(error, combinedInput, {
      sourceText: source,
      sourceOffsetUtf16: sourceOffset,
    });
  }
}

// The macros that a prelude defines. Returns null if the prelude does more than
// define macros, or if KaTeX rejects it.
function loadMacros(prelude, katex) {
  const macros = {};
  const sample = "\\frac{a}{b}";
  const html = (input, displayMode, macros) =>
    katex.renderToString(input, { output: "html", displayMode, macros });
  // Some style commands show only inline and some only in display mode.
  const definesOnlyMacros = (displayMode) =>
    html(`${prelude}\n${sample}`, displayMode, {}) ===
    html(sample, displayMode, { ...macros });
  try {
    katex.renderToString(prelude, { macros, globalGroup: true });
    return definesOnlyMacros(false) && definesOnlyMacros(true) ? macros : null;
  } catch {
    return null;
  }
}

// KaTeX copies its input into the MathML annotation of each formula, and into the
// error text of a formula that it cannot parse. Passing the macros separately
// keeps the prelude out of both.
function createFormulaRenderer(prelude, katex) {
  const macros = loadMacros(prelude, katex);
  const [renderer, texPrelude] = macros
    ? [
        {
          renderToString: (input, options) =>
            katex.renderToString(input, { ...options, macros: { ...macros } }),
        },
        "",
      ]
    : [katex, prelude];
  return ({ mode, source }) => {
    try {
      const displayMode = mode === "display";
      const html = renderFormula(renderer, source, texPrelude, displayMode, "htmlAndMathml");
      return { ...renderSuccess(), html };
    } catch (error) {
      return renderError(error, source);
    }
  };
}

async function runWorker() {
  const lines = createInterface({ input: process.stdin, crlfDelay: Infinity });
  const iterator = lines[Symbol.asyncIterator]();
  const initialization = await iterator.next();
  const init = initialization.done ? null : readPayload(initialization.value);
  const katex = loadKatex(init?.katexSource);
  if (!katex) {
    lines.close();
    return false;
  }

  process.stdout.write(`${JSON.stringify({ ready: true })}\n`);
  const preludeCache = new Map();
  let renderSource = null;
  while (true) {
    const request = await iterator.next();
    if (request.done) return true;
    const payload = readPayload(request.value);
    let result;
    if (typeof payload?.renderPrelude === "string") {
      renderSource = createFormulaRenderer(payload.renderPrelude.trim(), katex);
      result = renderSuccess();
    } else if (payload?.render) {
      result = renderSource?.(payload.render);
    } else {
      result = lintPayload(payload, katex, preludeCache);
    }
    if (!result) {
      lines.close();
      return false;
    }
    process.stdout.write(`${JSON.stringify(result)}\n`);
  }
}

const ok = await runWorker();
if (!ok) {
  process.exitCode = 1;
}
