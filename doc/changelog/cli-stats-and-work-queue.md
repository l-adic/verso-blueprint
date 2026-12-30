- [cli] Add `incompleteByTag` to `vbp query stats` (derived per node from
  captured completion state, matching `labels --completion incomplete --tag`)
  and add `--include-prose`, `--tag <tag>`, and `--exclude-tag <tag>` filters
  to `vbp query work-queue` sharing readiness with `prose-backlog --ready-only`.
