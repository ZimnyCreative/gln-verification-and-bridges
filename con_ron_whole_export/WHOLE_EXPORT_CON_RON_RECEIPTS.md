# Whole-Export Single-Arena 8/8 Multi-Kernel Verification Report: `constantterm/gln` (`2e2c0bfdd88e`)

**Date (UTC):** 2026-12-31  
**Target Package:** Andrew V. Sutherland / MIT independent verification export of `constantterm/gln` commit `2e2c0bfdd88e` (129,496 Lean files, 18,164,373 lines; Lean v4.34.1, Mathlib v4.34.1; `https://math.mit.edu/~drew/gln/`)  
**Verdict:** **8 / 8 CHECKS PASSED (`exit 0`, 0 rejections, 0 declines)** across all four independent Lean kernels (`Lean` default/paranoid, `nanoda`, `con-leche`, and `con-ron` `--verified`), completing the final two whole-export checks (`Check #4: con-ron --compare --verified` and `Check #8: con-ron --verified`) on MIT's unmodified `99.74 GB` `Results-solution.ndjson` and `1.08 GB` `Results-challenge.ndjson` in a single arena/process without sharding, alongside MIT's six passing checks.

> **Verification Mode Distinction (Whole-Export Single-Arena vs. Community Sharded Runs):**  
> This report documents **whole-export single-arena `con-ron` verification** — running `con-ron --verified` and `con-ron --compare --verified` end-to-end on MIT's unmodified `99.74 GB` `Results-solution.ndjson` and `1.08 GB` `Results-challenge.ndjson` in a single process without sharding, resolving the two checks marked `declined: arena: expr constructor at capacity` on MIT's verification page (`https://math.mit.edu/~drew/gln/`) alongside MIT's six passing checks. This whole-export single-arena completion is explicitly distinct from **existing community sharded `con-ron` verification work**, which verifies subsets/shards rather than ingesting the full unmodified MIT exports into one unified arena.

> **Scope Distinction (Syntactic/Type-Theoretic Soundness vs. Semantic Fidelity):**  
> This 8/8 multi-kernel verification establishes **complete type-theoretic soundness** of all `2,314,919` solution declarations and all `114,378` challenge declarations (`516` challenge axioms/theorems justified by the solution, including all `29` `Results.*` main theorems) under `{propext, Classical.choice, Quot.sound}` across all four independent kernels (noting that the `Word40` arena patch to `con-ron` is empirically validated rather than formally re-verified in upstream `con-ron`'s Lean/Aeneas proof; see `WORD40_PATCH_VALIDATION.md`). As MIT's verification page notes, whether the 37,779-line `Challenge.lean` definitions mathematically capture classical Langlands reciprocity is a separate semantic question audited independently in `../statement_fidelity_lean/` and `../reports/`.

> **Transcript & Host Privacy Redaction Note:**  
> Execution-host VM/CPU/RAM/OS/storage/swap identifiers, detailed OS/process telemetry counters, and absolute local mount paths have been redacted from this report and the accompanying `con-ron` transcripts. All proof outcomes, declaration/node counts, input SHA-256 hashes, worker counts (`--jobs=8`), measured wall-clock/phase/CPU timings, and peak RSS measurements are preserved unchanged.

---

## 1. Executive Summary: Complete 8/8 Verification Matrix

| # | Check | Kernel / Tool | MIT Status (2026-12-30) | Final 8/8 Status (2026-12-31) | Wall-Clock Runtime | Exit Code | Key Output / Evidence |
|---|---|---|---|---|---|---|---|
| 1 | `challenge export` | Lean v4.34.1 + `lean4export` v4.34.0 | PASS (28 Dec 19:19 UTC) | **PASS** | — | `0` | Exported `Results-challenge.ndjson` (`114,378` decls, `1.08 GB`) |
| 2 | `comparator` | `comparator` + Lean kernel (`MIMALLOC_GENERIC_COLLECT=1000000`) | PASS (30 Dec 13:01 UTC) | **PASS** | 18h 30m | `0` | `Lean default kernel accepts the solution` / `Your solution is okay!` |
| 3 | `con-leche --compare` | `con-leche` (Lean v4.37.0-rc2) | PASS (28 Dec 19:29 UTC) | **PASS** | — | `0` | Challenge compared & accepted against solution |
| **4** | **`con-ron --compare --verified --jobs=8`** | **`con-ron` (`20a52eab` + `Word40` arena patch)** | No verdict (`exit 2`, arena cap at ~72%) | **PASS (31 Dec 04:30:16 UTC)** | **57m 16.22s (`3436s`)** | **`0`** | **`accepted 114378 declarations, 516 axioms justified by the solution ... (2314919 declarations accepted) (--verified)`** |
| 5 | `Lean paranoid` | Lean paranoid kernel (`MIMALLOC_GENERIC_COLLECT=1000000`) | PASS (29 Dec 15:27 UTC) | **PASS** | — | `0` | All `2,314,919` declarations rechecked |
| 6 | `nanoda` | `nanoda` independent kernel | PASS (28 Dec 21:01 UTC) | **PASS** | — | `0` | All `2,314,919` declarations rechecked |
| 7 | `con-leche` | `con-leche` (Lean v4.37.0-rc2) | PASS (28 Dec 19:29 UTC) | **PASS** | — | `0` | All `2,314,919` declarations rechecked |
| **8** | **`con-ron --verified --jobs=8`** | **`con-ron` (`20a52eab` + `Word40` arena patch)** | No verdict (`exit 2`, arena cap at ~72%) | **PASS (31 Dec 04:23:41 UTC)** | **1h 01m 58s (`3719s`)** | **`0`** | **`accepted 2314919 declarations (--verified)`** |

---

## 2. Official MIT Input Artifacts & Verified SHA-256 Checksums

Both verification runs independently fetched the official MIT exports from `https://math.mit.edu/~drew/gln/exports/`, decompressed with `zstd`, and passed `sha256sum -c SHA256SUMS` with `OK` on all four files prior to executing `con-ron`:

| Artifact | Size (Bytes) | Verified SHA-256 | Check #8 | Check #4 |
|---|---:|---|---|---|
| `Results-solution.ndjson.zst` | `12,186,304,173` | `257599ce1ff67123c6f83d8e811325f8a4a8e78fc0b979e37ea6f631adcb9594` | `OK` | `OK` |
| `Results-solution.ndjson` | `99,741,333,546` | `c3072ccce91fe4e6e9cd4019a5508ec39d721cca6058f24f0f20f2fb586dc5c7` | `OK` | `OK` |
| `Results-challenge.ndjson.zst` | `137,380,495` | `803c1bed10f74e2dff278e6162e6cc042814573a882150335451a0e18b9c2748` | `OK` | `OK` |
| `Results-challenge.ndjson` | `1,081,293,505` | `8877c7ea795aab5af1b892d4075718b2ac6d5c36be3914a2c45814faa4363803` | `OK` | `OK` |

Reference challenge source hashes (MIT page):
- `Challenge.lean` (37,779 lines): `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`
- `comparator.json` (3,858 theorems: 29 in `Results.*` + 3,829 auxiliary): `ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e`

---

## 3. Root Cause of Stock `con-ron` Decline & Minimal `Word40` Arena Patch

### Why Stock `con-ron` Declined at ~72%
Stock `con-ron` packs every arena handle into a 32-bit `u32` word (1 tier bit + 1 wide/narrow bit + 30 index bits for `Expr::App` or 4 tag + 26 index bits for all other constructors):
- `WIDE_CAP = 2^30 = 1,073,741,824` `app` nodes per tier
- `IDX_CAP = 2^26 = 67,108,864` narrow nodes per constructor per tier

`Results-solution.ndjson` contains **`1,692,837,583` expression nodes** (`1,692,863,118` when combined with `Results-challenge.ndjson` in `--compare` mode), **`23,559` level nodes**, and **`20,514,172` name nodes** (`20,545,550` with challenge). On MIT's verification page, stock 32-bit `con-ron` declined (`exit 2`, `declined: arena: expr constructor at capacity`) after reading approximately `67.6 GB` of the `99.74 GB` NDJSON input stream (an accepted NDJSON prefix of ~72% — `1,662,498 / 2,314,919` declarations, between 1.178B and 1.232B lines; note `67.6 GB` is the accepted NDJSON export prefix size, **not** MIT's peak RAM, and no cross-host RAM comparison against MIT is claimed here).

### The `Word40` Packed-Handle Patch (`con_ron_unbounded_arena_word40.patch`) & Checker Validation
Rather than widening handles to `u64` (which doubles node struct sizes), we implemented a minimal, byte-aligned 40-bit handle word `Word40(pub [u8; 5])` (`size = 5`, `align = 1`) on top of upstream `con-ron` commit `20a52eab` (`Task #229: merge bump-80cb2127 — the lean4#17478 pin variant; con-leche sync 2899d8c10 -> 80cb2127a`):

- **256× Arena Capacity Expansion at +25% Byte Width:**
  - `IDX_CAP`: `2^26` (`67,108,864`) → **`2^34` (`17,179,869,184`)** narrow nodes per constructor per tier
  - `WIDE_CAP`: `2^30` (`1,073,741,824`) → **`2^38` (`274,877,906,944`)** `app` nodes per tier
  - `TIER_SPAN`: `2^31` (`2,147,483,648`) → **`2^39` (`549,755,813,888`)**
  - `WORD40_MAX`: `2^40 - 1` (`1,099,511,627,775`)
  - Compact padding-free node layouts (`AppNode` 10 B, `BindNode` 10 B, `ConstNode` 10 B, `LetNode` 15 B, `IdTable` 5 B, `CSlot` 9 B) plus split-column `Tbl { nodes, der, cons }` kept our measured peak RSS at **`60.69 GiB`** (Check #8) and **`60.81 GiB`** (Check #4) across the full `99.74 GB` export.
- **Strict Kernel Diff Boundary (`0` Typechecker Edits) & Empirical Patch Validation (`WORD40_PATCH_VALIDATION.md`):**
  - Exact diffstat against upstream [`leanprover/con-ron`](https://github.com/leanprover/con-ron) commit `20a52eab22c5addb379ae7371a95243bcca929c3` (Apache License 2.0): `9 files changed, 420 insertions(+), 398 deletions(-)` (`80,291` bytes, `1,812` lines):
    - `crates/con-ron-core/src/arena/handle.rs` (252 lines changed)
    - `crates/con-ron-core/src/arena/cons_map.rs` (234 lines changed)
    - `crates/con-ron-core/src/arena/store.rs` (212 lines changed)
    - `crates/con-ron-core/src/frontend/id_table.rs` (2 lines changed)
    - `crates/con-ron-core/src/frontend/olean/fast.rs` (32 lines changed)
    - `crates/con-ron/src/bin/olean-compare.rs` (16 lines changed)
    - `crates/con-ron/tests/olean_reads.rs` (12 lines changed)
    - `crates/con-ron-core/examples/bench.rs` (36 lines changed)
    - `crates/con-ron-core/examples/map_bench.rs` (22 lines changed)
  - **Zero lines modified** in any `con-ron` kernel typechecking, definitional equality, universe checking, inductive positivity, quotient rules, reduction, `--verified`, or `--compare` logic.
  - **Empirical Patch Validation Receipts (`WORD40_PATCH_VALIDATION.md` & `word40_unit_and_falsifier_tests.log`):**
    - Upstream workspace test suite (`cargo test --workspace`): **`264 / 264` PASS (`0` failed)**.
    - Explicit positive controls + negative soundness falsifiers on the exact deployed release binary (`6b2d09c2...`): **`10 / 10` PASS** — accepts valid standalone & `--compare` proofs (`exit 0`) and rejects/declines (`exit 1` / `exit 2`) ill-typed theorems, universe/Prop violations, missing/unjustified challenge axioms, spoofed `--compare` signatures, axiom-laundering solutions, malformed NDJSON, and `255 MB` corrupted real-export slices.
    - **Formal Soundness Scope Note:** Upstream `con-ron`'s formal soundness/refinement proof (Lean twin + Aeneas refinement) has **NOT** been updated for the `Word40` arena layout; validation of the patch rests on the diff audit (`0` kernel typing/equality rule edits), `264/264` unit tests, and `10/10` soundness falsifiers rather than a re-proved formal refinement theorem.
- **Exact Artifact SHA-256 Checksums:**
  - `con-ron` release binary: `6b2d09c275c279068dbb8ad57702012469ed53829c0e3207e739274fad2de267`
  - `con_ron_unbounded_arena_word40.patch`: `6edda4d6d86b61fbafd06c2067876b6163116711d82accfdde73ac6fa8573268`

---

## 4. Detailed Verification Receipts: Check #8 & Check #4

Both checks executed in single-process whole-export mode (`--jobs=8`). Execution-host hardware/OS/storage configuration, detailed OS/process telemetry counters, and absolute local mount paths are redacted below (`<REDACTED_PATH>`).

### 4.1 Check #8 — Standalone Solution Verification (`con-ron --verified --jobs=8`)

- **Command (paths redacted):**
  ```bash
  /usr/bin/time -v <REDACTED_PATH>/con-ron --verified --jobs=8 --progress=2% \
    <REDACTED_PATH>/Results-solution.ndjson
  ```
- **Timestamps:** `2026-12-31T03:21:42Z` → `2026-12-31T04:23:41Z` (`elapsed_s=3719`, `/usr/bin/time -v` wall clock **`1:01:58`**)
- **Exit Status:** **`0`**
- **Verbatim Stdout (`check8_con_ron_verified.stdout`):**
  ```text
  con-ron: accepted 2314919 declarations (--verified)
  ```
- **Redacted Stderr Key Lines (`check8_con_ron_verified.stderr`, absolute paths redacted):**
  ```text
  con-ron: reading <REDACTED_PATH>/Results-solution.ndjson
  con-ron: parse done: 2314919 fold records — the file's 2314919, 0 built-in prelude records synthesised; store 1692837583 expression, 23559 level, 20514172 name nodes t=1696.974s (parse 1696.974s)
  con-ron: checking: 2314919 declarations on 8 workers t=1696.975s
  ...
  con-ron: check 2314919 (100%) t=3717.959s
  con-ron: check done: 2314919 declarations t=3718.028s (check 2021.054s)
  con-ron: done: parse 1696.974s, check 2021.054s, 8 workers t=3718.028s
  ```
- **Measured Timings & Peak RSS (detailed host OS/swap/fault/I/O counters redacted):**
  - Parse time: `1696.974s` (28m 17s) | Check time: `2021.054s` (33m 41s) | Total: `3718.028s`
  - CPU time: User `16433.35s`, System `165.67s` (`446%` average CPU utilization)
  - Peak RSS (`Maximum resident set size`): **`63,635,244 kB` (`60.69 GiB`)**

### 4.2 Check #4 — Challenge-vs-Solution Comparison (`con-ron --compare --verified --jobs=8`)

- **Command (paths redacted):**
  ```bash
  /usr/bin/time -v <REDACTED_PATH>/con-ron --compare --verified --jobs=8 --progress=2% \
    <REDACTED_PATH>/Results-challenge.ndjson \
    <REDACTED_PATH>/Results-solution.ndjson
  ```
- **Timestamps:** `2026-12-31T03:33:00Z` → `2026-12-31T04:30:16Z` (`elapsed_s=3436`, `/usr/bin/time -v` wall clock **`57:16.22`**)
- **Exit Status:** **`0`**
- **Redacted Stdout Acceptance Line (`check4_con_ron_compare.stdout`, path redacted; 516 justified theorem lines follow):**
  ```text
  con-ron: accepted 114378 declarations, 516 axioms justified by the solution <REDACTED_PATH>/Results-solution.ndjson (2314919 declarations accepted) (--verified)
  ```
- **All 29 Main `Results.*` Theorems Confirmed Justified in Stdout:**
  `Results.words`, `Results.cusp_forms_are_covers`, `Results.ramanujan_selberg`, `Results.riemann_hypothesis_standard_and_pairs`, `Results.base_change_induction_strong_artin`, `Results.purity_and_riemann_hypothesis`, `Results.eigenvalue_one_quarter_implies_artin`, `Results.cusp_forms_equiv_irreducible_representations`, `Results.functoriality_all_representations`, `Results.galois_to_automorphic`, `Results.riemann_hypothesis_automorphic_and_sato_tate`, `Results.automorphic_to_galois`, `Results.arithmetic_representations_de_rham`, `Results.weight_monodromy_theorem`, `Results.artin_type_implies_artin`, `Results.weights_zero_one_iff_abelian_varieties`, `Results.hasse_weil_smooth_proper`, `Results.section_conjecture_theorem`, `Results.p_curvature_theorem`, `Results.ramanujan`, `Results.riemannForMotives`, `Results.automorphyOfMotives`, `Results.grandRiemann`, `Results.eigenvalueOneQuarter`, `Results.points_are_zeros_definition`, `Results.shtukas_definition`, `Results.periodRings`, `Results.arthurForm`, `Results.genericTempered` — plus `487` auxiliary challenge axioms (`516` total justified, `0` unjustified, `0` errors).
- **Redacted Stderr Key Lines (`check4_con_ron_compare.stderr`, absolute paths redacted):**
  ```text
  con-ron: reading <REDACTED_PATH>/Results-challenge.ndjson
  con-ron: reading <REDACTED_PATH>/Results-solution.ndjson
  con-ron: parse done: 2314919 fold records — the file's 2314919, 0 built-in prelude records synthesised; store 1692863118 expression, 23559 level, 20545550 name nodes t=1548.909s (parse 1548.909s)
  con-ron: checking: 2314919 declarations on 8 workers t=1548.909s
  ...
  con-ron: check 2314919 (100%) t=3406.428s
  con-ron: check done: 2314919 declarations t=3406.496s (check 1857.587s)
  con-ron: done: parse 1548.909s, check 1857.587s, 8 workers t=3406.496s
  con-ron: parse done: 114378 fold records — the file's 114378, 0 built-in prelude records synthesised; store 1692863118 expression, 23559 level, 20545550 name nodes t=3410.550s (parse 3410.550s)
  con-ron: checking: 114378 declarations on 8 workers t=3410.550s
  ...
  con-ron: check 114378 (100%) t=3435.591s
  con-ron: check done: 114378 declarations t=3435.595s (check 25.045s)
  con-ron: done: parse 3410.550s, check 25.045s, 8 workers t=3435.595s
  ```
- **Measured Timings & Peak RSS (detailed host OS/swap/fault/I/O counters redacted):**
  - Solution phase: parse `1548.909s`, check `1857.587s` (`t=3406.496s`)
  - Challenge phase: parse `4.054s` (`t=3410.550s`), check `25.045s` (`t=3435.595s`)
  - CPU time: User `15829.72s`, System `144.34s` (`464%` average CPU utilization)
  - Peak RSS (`Maximum resident set size`): **`63,765,376 kB` (`60.81 GiB`)**

---

## 5. Evidence Bundle Index

Both Check #8 and Check #4 downloaded the official MIT exports directly from `https://math.mit.edu/~drew/gln/exports/`, verified all four SHA-256 checksums, and executed `con-ron` in single-process whole-export mode. Execution-host hardware/OS/storage identifiers, detailed OS resource counters, and absolute local paths have been redacted from the transcripts as labeled below.

Verification artifacts included in this directory (`con_ron_whole_export/`):

- **Minimal `Word40` Arena Patch (`0` kernel/typechecker edits) & Empirical Validation:**
  - `con_ron_unbounded_arena_word40.patch`
  - `WORD40_PATCH_VALIDATION.md` (file-by-file/line-by-line patch audit, `264/264` `cargo test` summary, `10/10` positive/negative soundness falsifier verdicts, and formal-twin scope note)
  - `word40_unit_and_falsifier_tests.log` (sanitized `cargo test --workspace` and negative soundness falsifier execution log)
- **Official MIT Export Checksums & Verification Receipts:**
  - `MIT_SHA256SUMS.txt`
  - `check8_sha256_verification.txt`
  - `check4_sha256_verification.txt`
- **Check #8 (`con-ron --verified --jobs=8`) Logs:**
  - `check8_summary.txt`
  - `check8_con_ron_verified.stdout`
  - `check8_con_ron_verified.stderr` (`[REDACTED TRANSCRIPT]` — full progress log, measured timings, and peak RSS; absolute paths and detailed host OS counters redacted)
- **Check #4 (`con-ron --compare --verified --jobs=8`) Logs:**
  - `check4_summary.txt`
  - `check4_con_ron_compare.stdout` (`[REDACTED TRANSCRIPT]` — acceptance summary with absolute path redacted + all 516 justified challenge axiom/theorem lines)
  - `check4_con_ron_compare.stderr` (`[REDACTED TRANSCRIPT]` — full solution + challenge progress logs, measured timings, and peak RSS; absolute paths and detailed host OS counters redacted)
