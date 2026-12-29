# AGENTS.md

Rules for AI coding agents working in this repo: a React talk timer whose domain logic (`src/domain.ts`) is formally verified with [LemmaScript](https://github.com/midspiral/LemmaScript) on the Dafny backend.

How LemmaScript itself works — the two Dafny files, the additions-only rule, `regen`, how contracts translate, the Dafny workflow — is in [LemmaScript/AGENTS.md](https://github.com/midspiral/LemmaScript/blob/main/AGENTS.md). Read it before your first edit to `src/domain.ts` or any `.dfy` file. This file holds the rules specific to this repo.

## Before every commit

Run all of these and commit only when every one passes. CI runs the same things and a push to `main` also deploys to GitHub Pages, so `main` must stay green.

1. `lsc check` — no file argument, so it batches over `LemmaScript-files.txt` exactly as CI does.
2. `npm run check:proofs` — verifies `src/domain.proofs.dfy`, which `lsc check` does not cover.
3. `npm run typecheck` and `npm run build` — `tsconfig.json` is strict with `noUnusedLocals` / `noUnusedParameters`, so a leftover helper fails the build.
4. `git status` — every `*.dfy.gen` and `*.dfy` change produced by steps 1–2 is staged in the same commit as the `.ts` change that caused it. CI regenerates and runs `git diff --exit-code` on these files; a stale or untracked generated file fails the build even when the proof is fine.

When a check fails, report the failure with its output. A commit message or summary says "verified" only for what a passing run in this session actually covered.

## Files and who owns them

| File | Owner | Rule |
|---|---|---|
| `src/domain.ts` | you | Source of truth for the program and its contracts. |
| `src/domain.dfy.gen` | `lsc` | Generated. Change it by changing `domain.ts` and regenerating. |
| `src/domain.dfy` | `lsc` + you | `.dfy.gen` plus proof additions, additions-only. |
| `src/domain.proofs.dfy` | you | Hand-written behavioral lemmas over `domain.dfy`. |
| `LemmaScript-files.txt` | you | Manifest of verified sources, one repo-relative `.ts` path per line. |
| `README.md` "What has been verified", `SPEC.md` | you | The human-readable claims. Must match the proofs. |
| `*.dfy.base`, `*.dfy.merged`, `.lemmascript/` | `lsc` | Local merge/recovery state and run log. Keep out of commits. |

- **Manifest ↔ generated files.** Every `X.dfy.gen` in the repo has its `X.ts` listed in `LemmaScript-files.txt`, and every listed `.ts` has a committed `.dfy.gen` and `.dfy`. CI verifies only what the manifest lists; an unlisted file is unverified no matter what sits next to it. When you add, rename, move, or delete a verified `.ts`, update the manifest, the `gen`/`check`/`regen` scripts in `package.json`, and the README layout table in the same commit.
- **A second hand-written proof file** needs a line in `check-extra.sh`; otherwise nothing verifies it.

## Changing `src/domain.ts`

- **Run `lsc regen src/domain.ts` after any edit to `domain.ts`.**
- **Keep your `lsc` current with LemmaScript `main`** before regenerating. CI generates with LemmaScript `main`; an older local `lsc` can emit a different `.dfy.gen` and fail CI's up-to-date check with no proof problem at all. If a `regen` produces a large diff unrelated to your edit, this is the cause — say so rather than committing the churn silently.
- **Write domain code in the style the file already uses:** pure functions, immutable updates via spread/`slice`, recursion with `//@ decreases` rather than loops, `//@ pure` on anything that a spec or another pure function mentions. Integers only (times are whole milliseconds); `-1` as the "none" sentinel (`expectedDuration`, `activeSection`, `minBySection`).
- **Handlers are total.** An action with a bad index returns the model unchanged (`if (idx < 0 || idx >= m.laps.length) return m;`). `//@ requires` is erased at runtime and nothing checks it in the UI, so the only preconditions on exported entry points are `inv(m)` / `histInv(h)`, which hold by construction. Put any other input condition in the code as a guard or a clamp (see `clampLaps` for imported data).
- **Every state-changing function carries `//@ requires inv(m)` and `//@ ensures inv(\result)`** (or `histInv` for history functions). If you add a field to `Model`, decide what `inv` says about it and add that conjunct.
- **Adding an `Action` variant touches five places:** the `Action` type; an `apply<Name>` handler with the `inv` contract; its `case` in `apply`; its `case` in the hand-added `match` inside `apply_ensures` in `domain.dfy`; and the action count plus feature lines in `README.md` / `SPEC.md`.
- **Renaming a function renames its Dafny symbols** (`foo`, `foo_ensures`). Grep `domain.dfy` additions, `domain.proofs.dfy`, and `README.md` for the old name and update all of them.
- **Keep `domain.ts` free of React, DOM, time, and storage imports.** The UI depends on the domain, never the reverse.
- **Regex, floats, `Date`, async, and I/O stay in `App.tsx`.** They are outside the verified model.

## Proofs

- **Fix a failing proof by proving it.** Add helper lemmas, asserts, or lemma calls in `domain.dfy` / `domain.proofs.dfy`. `assume`, `{:axiom}`, `{:verify false}`, `expect`, `decreases *`, and `//@ assume` in the TS are off the table; `lsc check` rejects them in `domain.dfy`, and the same standard applies by convention to `domain.proofs.dfy`, where no tool enforces it.
- **The spec is the product.** Weakening an `//@ ensures`, adding a `//@ requires`, weakening a lemma's `ensures`, strengthening its `requires`, or deleting a lemma changes what the project claims. Do it only when the user asked for it or has agreed, and call it out explicitly in your summary.
- **If the verifier rejects code you believe is correct, suspect the code first.** A failed `inv` proof on a new handler is usually a real bug (an unclamped value, a stale `activeSection`). Report what the verifier caught.
- **Where a proof addition goes:** facts needed to discharge a generated `*_ensures` lemma go in `domain.dfy` at the point of use; standalone behavioral properties go in `domain.proofs.dfy`.
- **Lemmas in `domain.proofs.dfy`** are PascalCase, grouped under the existing section banners, and preceded by a `// [verified] <plain-English statement>` comment that matches a `SPEC.md` line.
- **Iterate on one lemma, finish on the whole file.** `dafny verify --standard-libraries --filter-symbol=<Name> src/domain.proofs.dfy` while working; the full commands from "Before every commit" at the end.
- **A proof that passes only sometimes is not done.** For a timeout, split the lemma or add intermediate asserts until it is stable; raising the time limit is a last resort and needs a comment saying why.
- **Match CI's Dafny (4.11.0).** Check `dafny --version` before trusting a local result that disagrees with CI.

## Keeping the claims honest

- **`SPEC.md` tags are a contract.** `[verified]` means a named lemma in `domain.dfy` or `domain.proofs.dfy` proves that line; `[trusted]` means it is implemented in unverified code. A new feature line starts as `[trusted]` and is promoted only when its lemma verifies.
- **README "What has been verified" names real lemmas.** When you add, rename, or remove a lemma, update the sentence that cites it. Every lemma name in backticks there must exist in the Dafny files.
- **README "Not verified" lists everything in `App.tsx` that carries logic** (time parsing/formatting, Markdown import/export, the wall clock). When you add such logic to the UI, add it to that list — or move it into `domain.ts` and prove something about it.
- **State what a proof assumes.** Verification is about the model: integers rather than IEEE doubles, and only the functions in `domain.ts`. Describe results in those terms.

## UI (`src/App.tsx`)

- **All state transitions go through the verified API:** `initHistory`, `doAction`, `undo`, `redo`, and `apply` via an `Action`. Building a `Model` or `History` object literal in the UI, or editing one with spread, bypasses `inv` and voids the guarantees.
- **Aggregates come from the domain** (`selectedTotal`, `sumByTag`, `sumBySection`, `runningTotals`, …). When the UI needs a new derived number, add a function to `domain.ts` rather than computing it inline.
- **Data from outside** (Markdown import, clipboard, anything parsed) enters through an action that clamps it, like `ImportLaps`.
- **Pass whole-millisecond integers** into the domain. Round at the boundary.
- **The build is a single self-contained HTML file** (`vite-plugin-singlefile`, deployed to Pages). Keep assets inlineable and avoid runtime network dependencies.

## Git and CI

- One logical change per commit, with the `.ts`, `.dfy.gen`, `.dfy`, proofs, and docs for that change together, so every commit on `main` verifies.
- Commit `package-lock.json` whenever `package.json` dependencies change; CI's deploy job uses `npm ci`.
- The verify job is the shared workflow `midspiral/LemmaScript/.github/workflows/verify.yml@main`. A CI failure with no change here may come from LemmaScript `main` moving; check that before editing proofs.
- Commit and push only when the user asks.
