# Branching workflow

This repository uses a small, reviewable Git workflow.

- `main` is the stable branch published for readers.
- `results/math-collection` is the feature branch for this upload batch.
- Future additions should use a short-lived branch named `results/<topic>` or `proof/<topic>`.
- Keep one logical result per commit when practical.
- Merge into `main` only after checking the file list, duplicate policy, and README links.

The current upload was assembled on `results/math-collection`, then merged into `main` so both the review history and the published state remain visible.
