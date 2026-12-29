# VIR client support

`import VersoBlueprintVir` exposes VIR's resource values and export markers.
It does not acquire or initialize a browser runtime. Generated Blueprint sites
also publish a Lake-prepared Blueprint client program and its
matching runtime. Reading a static page does not require VIR. Interactive
features such as graph controls and popups start the program on demand.
Lean manages the page UI through `DomM`. Declaration previews load the React
host lazily and use verso-cast to render Lean content. The browser and
Infoview hosts use the React bindings from the same pinned VIR dependency.
Run `lake build` before `npm run build:react-host` and `npm run build:widget-host`
to make that dependency available locally.

The Infoview owns its React root. Its widgets render as children and leave
root hydration to the editor. The widget host checks every import at program
creation with `requireHostBindings`. The page checks bindings on first
use because its React provider loads on demand. Rebuild the page and widget
programs and both JavaScript hosts together when updating VIR or Cast.

A JavaScript callback can throw any value. Live page callbacks preserve that
value through the native promise chain. The widget boundary and preview
stores convert it to readable text only when reporting a failure.
The [page scope](../src/VersoBlueprintVir/PageUi/Dom.lean) passes its signal
to VIR's `DomM.onSettled` so neither callback can enter Lean after
disposal. A live panel still checks that the result matches its current
selection. [UPC-0046](roadmap/cards/UPC-0046-vir-promise-lifetime/README.md)
records the lifetime tests.

## Which loader belongs in the editor?

Blueprint opens its own graph and preview programs from RPC data. Its
Infoview host bundles one copy of the VIR SDK. It does not load VIR's own
widget. [VIR #403](https://github.com/leanprover/lean-vir/pull/403) lets
clients that already embed that widget import its `prepareRuntime` export.

Keep the standalone import while VIR’s own widget would otherwise be unused.
In a comparison against the #403 source, externalizing `prepareRuntime`
reduced the Blueprint bundle from 188,801 to 61,394 bytes but introduced
a 330,001-byte widget dependency. Even minifying that dependency separately
gave a combined 242,097 bytes. These are uncompressed JavaScript sizes.

Revisit the decision if Blueprint embeds VIR's widget or VIR provides a
shared loader module without the widget UI. Count the modules the editor
actually loads. Sharing the loader still leaves the host responsible for
program identity, cancellation and disposal.

## Calling Lean from JavaScript

The small example below calls a pure Lean function from JavaScript.
Use the package's pinned Lean toolchain; VIR source and runtime compatibility
must match. Lake acquires the exact precompiled runtime over HTTPS, requiring
`curl`. There is no local Wasm build or fallback runtime.

## Math rendering

The static page and detached previews share the DOM renderer in
`Commands/preview-runtime-hydration.mjs`. Cast supplies formula leaves for
the page and editor. The page renders HTML and MathML, while the editor uses
MathML alone. Every formula gets fresh macro state. An explicit prelude,
including the empty string, wins over a loaded manifest. Only a client with
neither source uses the enclosing page's macro table. Named page macros
stay local to that page.

Detached consumers should load the source manifest or supply its `texPrelude`
directly. The HTML cache no longer carries project macros. Slides uses the
manifest to seed the deck's inline table, so offline rendering still works.

After editing the shared renderer, run `npm run build:react-host` for the
browser host and standalone `static-web/math.js` script, and
`npm run build:widget-host` for the editor. Static pages still render math
without starting VIR or downloading React.

## Runtime regression

The example exports `VersoBlueprintVirClientTests.Program.title : String → String`.
Its asset library declares the ordinary Lake prerequisite:

```lean
needs := #[`+VersoBlueprintVirClientTests.Program:virResourcePack]
```

The resource module uses VIR directly:

```lean
public import Vir.Resources.Assets

public def resources : Vir.Resources.ResourceSet :=
  include_vir_assets (modules := #[VersoBlueprintVirClientTests.Program])
```

The publisher calls `resources.forSite`, writes the returned files, and supplies
the returned runtime/program URLs to JavaScript's `createProgram`. No generated
build paths, manifest rewrites or VBP runtime wrapper are needed.

From this repository's checkout:

```sh
lake exe vir-client-example _out/vir-client-example
```

Run the focused regression through the existing browser harness:

```sh
uv run --project tests/browser --extra test python -m pytest tests/browser/test_vir_client.py -q --browser chromium
```

The fixture builds and serves the example using the usual worktree output paths.
The test reads only the published output, calls the real Wasm interpreter,
compares empty/ASCII/Unicode inputs against native Lean, and checks rejection,
recovery and disposal. The same fixture also publishes the application example
below. It uses the repository's existing Playwright dependencies and a Chromium
browser; no widget, React or npm dependencies are involved.

## Native readers for published chunks

Blueprint derives the native `json-safe-v1` reader beside its writer from the
same Lean type. Use `Informal.PreviewBody.readChunk` for prose and
`VersoBlueprint.DeclSnippet.readDeclChunk` for declarations. Apply
`validateManualChunk` before indexing declarations. The ordinary Lean JSON
instances describe a different representation. Browser programs
use VIR’s generated `json-safe-v1` decoders on the provider’s JSON values.

A page mount owns two Lean caches, one for declarations and one for typed
bodies. The inline, child, relation and graph surfaces share them.
The main and child inline panels each bind a Cast renderer to a separate
portal so opening the same declaration twice keeps each hover in its panel.
A pending request serves all readers of that chunk. Each cache keeps eight
decoded chunks in order of recent use. Failed reads can be retried on the
next demand. Disposing the mount aborts its requests and releases both caches.
A custom `fetchJson(url, signal)` provider may use the optional signal to stop
work early. The lifetime guard also covers providers that ignore it.

A summary link carries the same lookup key as an inline reference. Both use
the inline panel, including for a first focus on a link inside the trigger.
Code status badges and source chips already have local content. On entry
`PageUi.Template` clones the element in the adjacent `<template>` into one
shared panel. Document listeners also cover content inserted after mount.
Hydration runs math and registered callbacks without scanning for triggers.

## Resource ownership

Applications own their published resources and call `dispose()` when finished.
The [VIR client guide](https://github.com/leanprover/lean-vir/blob/v4.37.1/docs/guides/EMBEDDED_RESOURCES.md)
describes the upstream API. This example is a repository fixture, not a document
generator or a replacement for `lake exe vbp build`.

## Page context and lifetime

Each page context captures its base URL and fetch provider once. A slide deck
imports the same page module. Concurrent readers share the in-flight request
for each file, and a failed fetch or decode leaves that file available for
retry. Creating a context has no DOM effects. Separate contexts can read
independent sites, but exactly one owns the document UI. Page startup or an
explicit mount claims it before any asynchronous work. Dispose the old UI
before mounting another site. Named preview hydrators belong to the context
that registered them. They run again when that context reclaims the document.
Lean skips hydration for transient status messages and requests math rendering
only for content that needs it. Each named callback runs independently. Enable
`bp-debug-preview` to see the name and error of a failing callback.

`Commands/page-ui-vir.mjs` keeps the bootstrap listeners, mount promise and
controller with the document claim. Releasing it detaches the claim before
firing abort listeners. If a listener starts another site, its mount gets
fresh state. Disposal removes the bootstrap and Reveal listeners and makes
queued events inert, even if the page never loaded VIR.

Each Lean mount owns a `DomScope`. Its listeners, requests, graph bindings and
hide timers share the mount's abort signal. Each hover interaction keeps
one cancellable delay through VIR's `AbortSignal.delay?`. Entering the panel,
pinning it or replacing the delay cancels the previous timer. Content arriving
after the pointer leaves preserves the scheduled hide. A failed mount releases its partial
bindings before a retry. Disposal aborts callbacks first, then releases
resources in reverse order, even when a cleanup throws.

The mount builds each panel once and holds its title, body, status and
close button directly. A relation uses its inner preview title and body so
changing the selected row preserves the list. Both inline panels own a Cast
portal outside the scrolling body. The mount removes its panels and portals
on failure or disposal.

Treat the returned entries as immutable.
Publish the manifest, HTML cache and program resources from the same build.

### Popup dismissal

Open panels and Cast tooltips share VIR's document stack. A single Escape
dismisses the top interaction. In a nested declaration preview this can be
the token tooltip, then the child panel, then the main panel. The next Escape
is available to the host. A panel returns keyboard focus to its trigger if
focus was inside. Outside presses walk down the stack until a layer keeps
the event inside. A pinned graph preview stays open while graph controls are
in use. Closing a panel over another trigger leaves it closed until the
reader moves the pointer back or focuses the trigger.

A top-level preview can be cancelled during its first request. A preview
opened from inside another panel joins the stack when it becomes visible.
Closing the containing panel first cancels the pending selection. Updating
an open panel preserves its position under any nested tooltip.
`hidePreviewSurfaces()` closes every surface registered by this mount,
including panels waiting on data or temporarily detached during a slide change.
Other elements with the same CSS classes are left alone.

### Placement

An anchored preview follows a DOM element. The surface positions the panel
on opening and uses VIR's `UI.observeGeometry` to follow both the trigger and
the panel through resizing and scrolling. Switching triggers, docking the
preview, closing it or disposing the page stops the previous observation.
The placement calculation in `VersoBlueprintRuntime.PopupPlacement` keeps
the current side when it still fits.

The graph legend and options sit inside the toolbar. CSS positions them
below all rows of controls, so they follow a wrapping toolbar without a
resize listener.

### Graphs and slides

Changing graph views replaces the SVG. The page mounts a Lean preview surface
on the persistent canvas. It owns the panel, behavior, active node and hide
timer. Graphviz supplies the node and the current variant selects its preview.
Changing the mode or placement updates the surface and its controls together.

Rendering the same block again reuses its bindings until the page is disposed.
Disposal cancels pending renders, unmounts the content and removes the panels.
VIR's `AbortSignal.unlessAborted` checks retained panel commands before they
can enter Lean. Render the block with the new context to draw a fresh SVG and
bind the controls. Replace the block too when switching to different graph data.

Slide grafts and preview popups use the same link hydrator. A graft without
`siteBase` keeps relative links. A popup outside a graft uses the deck's sole
explicit base if there is one. With no base or conflicting bases it keeps
relative links. Changing the order of the grafts cannot change the destination.

Awaiting `VersoBlueprint.slides.hydrate(root)` waits for graph initialization.
A failed mount rejects that promise. Startup and Reveal callbacks report
failures to the console because the event dispatcher does not await them.

## Preview lookup

The site generator selects a default preview for each available node. Page
links and typed prose carry the selected key. Declaration docstrings are
captured before the site has chosen its defaults. The first docstring
reference therefore asks `VersoBlueprint.Vir.Manifest` to index the default
rows of the already loaded manifest. The docstring and the manifest both
carry the canonical Lean name, including any quotes. The authored spelling
is used only for display.

Every inline preview trigger carries one `data-bp-preview-key`. Two links to
the same body share that key. Placement, dismissal and focus follow the
active element, so leaving an earlier link cannot close the later one.

`ResolvedReference.render` selects the same element for native HTML and
Cast. A destination gives a link. A preview with no destination gives a
button. A missing target leaves the authored text with no trigger.
Focus opens a preview. Activating its button moves focus to the panel
only if the reader is still on the same trigger when the body arrives.
Escape restores the control that opened it.
Direct key lookups skip the index. All the portals of one page share it
until the page is disposed.

The browser indexes preview entries by key. It skips the node, group and
source document catalogs. Lean builds source chips and their panel templates
during generation. The page controller displays the template directly, so
opening a source chip needs no manifest or fragment request. Native consumers
can still follow an entry's `sources` through `PreviewManifest.File.sourceDocument?`.
The entry's `sourceLocation` stays available for navigation.

`TypedPopup` looks up a group's ordered keys in the loaded manifest, applies
sparse occurrence changes and requests the required chunks concurrently.
A rich inline member can request its own fragment. The group fails as a unit
if a required member is unavailable.

A direct manifest or fragment lookup fulfills with the original entry or
`null` for an absent key. A failed fetch or decode rejects the shared promise
with a readable error. Lean uses that same attempt to choose the panel message,
so a retry cannot change what an earlier caller sees. For external markup,
only an absent fragment means that no preview body was generated.

Run the private data transport checks and exercise the real page, including
declaration links and their nested previews, with the following commands.

```sh
node --test tests/preview_runtime_data.test.mjs
uv run --project tests/browser --extra test python -m pytest tests/browser/test_vir_client.py tests/browser/test_vir_popup_lifetime.py -q --browser chromium
```

## Program lifetime and external-markup selection

The external-markup example exercises the Lean selector through VIR. Generated
sites publish matching resources through `ResourceSet.forSite`. No test module
or example asset is needed by a production site. Builds prepare the program
through the resource library's `needs` declaration for
`+VersoBlueprintVir.Program:virResourcePack`.

`Commands/blueprint-vir-client.mjs` owns lazy startup and disposal of the
shared program. Concurrent requests share a single startup attempt. A failed
startup can retry. A page retained in the back/forward cache keeps its
program. On final `pagehide`, the client aborts the program signal, then
releases the React host and finally the program. This lets the page UI unmount
React roots and Cast portals while both are available. Program disposal is
terminal, including during startup. Serve the full generated output over HTTP.

## Runtime graph IDs

Creating a graph from runtime data uses the same program to call
`VersoBlueprint.HtmlId.encode : String → String`, which delegates to the existing
native `Informal.HtmlId.key`. The browser encodes the graph key once, then composes
its seven control IDs with browser-owned monotonic counters. No JSON encoding or
per-character/per-control VIR calls are needed for this export. Graphviz, DOT
options, DOM construction and layout remain in JavaScript.

The graph runtime reads pre-generated IDs directly. Pages and slides share
`Commands/graph.mjs`, which mounts the page UI for graph interactions.
The graph module exposes rendering functions directly to the slide runtime.
Runtime graph keys must contain valid Unicode scalar values: a JS string with a
lone UTF-16 surrogate is rejected before the call rather than silently replaced
by the UTF-8 boundary. Ordinary Unicode, astral characters and empty strings are
covered by native/browser encoder tests; empty graph-data keys remain invalid
under the graph schema.

## External-markup application example

The published `index.html` is an interactive external-markup preview. It uses
the included sample or a generated `blueprint-manifest.json` selected from your
filesystem. The visible, searchable list includes authored names, facets,
titles and attachment counts, including nodes with no external markup. Select
a name to see its available language/slot pairs, then choose a language, source
slot and display method. Serve the output directory over HTTP, rather than
opening it as a `file:` URL.

The policy is `VersoBlueprint.ExternalMarkup.select`, available through
`import VersoBlueprintVir.ExternalMarkup`. It selects the first matching
attachment in preference order, skips native preferences, and preserves the
existing missing-markup/missing-renderer failure precedence. The caller handles
the native-preview path before requesting external-markup fallback.

The example invokes `VersoBlueprint.ExternalMarkup.selectMarkup`
directly through VIR's typed `program.call` boundary (no JSON serialization).
Requests contain only normalized language/slot descriptors, content-presence flags
and renderer-availability flags. Results identify the original attachment and
preference by index. Raw source, provenance and renderer functions never
cross the VIR boundary. The example's `selector.mjs` handles string
normalization and preserves the selected objects. The example displays
the selected source as literal text or invokes its own callback.

The publisher uses `writeBlueprintRuntimeModules` for the existing VBP host
modules and upstream `ResourceSet.forSite` for the matching VIR assets. Lake
declares the HTML/MJS example files and shared JSON cases as executable inputs.
The native publisher checks the expected selections; Chromium compares those
results with VIR execution and explicit expected fixtures, tests normalization,
callback identity/error recovery and disposal, and exercises the live controls
and manifest upload. Only the example ships this adapter.
