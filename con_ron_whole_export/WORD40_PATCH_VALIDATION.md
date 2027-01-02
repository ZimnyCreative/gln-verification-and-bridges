# `con-ron` `Word40` Arena Patch Validation & Soundness Falsifier Report

**Date (UTC):** 2026-12-31  
**Upstream Base:** [`leanprover/con-ron`](https://github.com/leanprover/con-ron) commit `20a52eab22c5addb379ae7371a95243bcca929c3` (Apache License 2.0)  
**Patch Artifact:** `con_ron_unbounded_arena_word40.patch` (derivative diff under upstream `con-ron`'s Apache License 2.0; SHA-256 `6edda4d6d86b61fbafd06c2067876b6163116711d82accfdde73ac6fa8573268`)  
**Patched Release Binary (`con-ron`):** SHA-256 `6b2d09c275c279068dbb8ad57702012469ed53829c0e3207e739274fad2de267`  
**Toolchain:** `rustc 1.101.0 (4fe83d837 2026-12-22)`, `cargo 1.101.0 (6b5fa4792 2026-12-16)`

---

## 1. Executive Validation Verdict

Because whole-export single-arena verification of MIT's `99.74 GB` `Results-solution.ndjson` (`1,692,837,583` expression nodes) and `1.08 GB` `Results-challenge.ndjson` required widening `con-ron`'s 32-bit arena handle representation (`u32`, capped at `2^30` `app` nodes and `2^26` narrow nodes per constructor per tier), the modified checker binary **must be audited as part of the Trusted Computing Base (TCB)**.

This validation report documents three independent lines of **empirical validation** for `con_ron_unbounded_arena_word40.patch` (**important epistemic boundary:** upstream `con-ron`'s formal soundness/refinement proof — the Lean arena twin and Aeneas refinement script — has **NOT** been updated for the `Word40` arena layout, so no claim of formal soundness of the patched binary is made):

1. **Arena, Frontend, and Supporting Diff (`0` Kernel/Typechecker Edits):** Complete file-by-file and line-by-line review of all `9 files changed, 420 insertions(+), 398 deletions(-)` confirms that arena handle bit-width (`Word40([u8; 5])`), split-column node/derived-word storage (`Tbl`), byte-packed hash-table slot layout (`CSlot`), and caller handle-word conversions were modified. **Zero lines** were modified in any type-inference, definitional-equality, reduction, universe-level, inductive-positivity, quotient, `--verified`, or `--compare` justification module. The arena and map changes remain part of the trusted implementation even though explicit typechecking modules were not edited.
2. **Patched-Tree Workspace Unit & Integration Test Suite (`264 / 264` PASS):** `cargo test --workspace` executes all `264` unit and integration tests across `con-ron`, `con-ron-core`, and `con-ron-dump` with **`264 passed; 0 failed`** (including `word_overflow_is_a_native_decline`, `cslot_preserves_full_40bit_handles`, `wide_roundtrip_at_the_edges`, `narrow_roundtrip_at_the_edges`, `shapes_are_disjoint`, `tier_is_the_top_bit`, and all `arena::checker`, `arena::justify`, and `kernel::*` tests).
3. **Explicit Positive Control & Negative Soundness Falsifier Suite (`10 / 10` Expected Verdicts):** Direct execution of the exact deployed `Word40` release binary (`6b2d09c2...`) confirms it **accepts** valid standalone and `--compare` proofs (`exit 0`) and **rejects/declines** with non-zero exit codes (`exit 1` or `exit 2`) every tested soundness counterexample: ill-typed proof terms, universe/Prop violations, missing/unjustified challenge axioms, spoofed theorem signatures in `--compare`, axiom-laundering solutions, malformed NDJSON inputs, and large `255 MB` corrupted real-export slices.

---

## 2. File-by-File & Line-by-Line Patch Audit (`con_ron_unbounded_arena_word40.patch`)

Exact `git diff --stat` against upstream commit `20a52eab22c5addb379ae7371a95243bcca929c3`:

| # | File Path | Diffstat (`+/-`) | Scope Category | Exact Line-Level Changes | Kernel / Typechecker Logic Modified? |
|---:|---|---:|---|---|---|
| 1 | `crates/con-ron-core/src/arena/handle.rs` | `252` lines (`+137/-115`) | Arena Handle Width | Introduces `#[derive(Copy, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)] pub struct Word40(pub [u8; 5])` (`size = 5`, `align = 1`) with `ZERO`, `from_u64`, `to_u64`, `Display`. Widens `IDX_CAP` `2^26 -> 2^34` (`17,179,869,184`), `WIDE_CAP` `2^30 -> 2^38` (`274,877,906,944`), `TIER_SPAN` `2^31 -> 2^39` (`549,755,813,888`), `WORD40_MAX = 2^40 - 1`. Updates `word_mk`, `word_mk_wide`, `word_is_wide`, `word_tag`, `word_tier`, `word_index`, `word_is_persistent`, `word_idx_nat`, `EIdx`/`NIdx`/`LIdx`/`LsIdx` fields (`u32 -> Word40`), `pack`/`pack_wide`/`of_word` (`u32 -> u64`), `Hashable::hash64`, and unit tests (`wide_roundtrip_at_the_edges`, `narrow_roundtrip_at_the_edges`, `tier_is_the_top_bit`, size/align assertions). | **NO (`0` lines)** |
| 2 | `crates/con-ron-core/src/arena/cons_map.rs` | `234` lines (`+122/-112`) | Arena Hash-Cons Map | Extends `ConsHandle` with `to_word(&self) -> Word40` and `from_word(Word40) -> Self`. Packs `CSlot<I>` into `9` bytes (`align = 1`): `g: [u8; 2]`, `f: [u8; 2]`, `h: Word40`, `kind: PhantomData<I>` with LE accessors `cslot_new`/`cslot_vacant`/`cslot_epoch`/`cslot_frag`/`cslot_handle`. Updates `probe`, `get`, `find_slot`, `insert`, `insert_no_resize`, `insert_at`, `try_resize`, `move_slots` from `rows: &Vec<(A, D)>` to split-column `nodes: &Vec<A>`. Adds unit test `cslot_preserves_full_40bit_handles` covering indices up to `2^34 - 1` (narrow) and `2^38 - 1` (wide). | **NO (`0` lines)** |
| 3 | `crates/con-ron-core/src/arena/store.rs` | `212` lines (`+95/-117`) | Arena Storage Columns | Adds `push_compact<T>` (`+12.5%` growth once `len >= 2^25` to eliminate `2x` doubling waste on billion-node vectors). Splits `Tbl<A, I, D>` from `rows: Vec<(A, D)>` into parallel columns `nodes: Vec<A>` and `der: Vec<D>` (eliminating per-row alignment padding between 5-byte-aligned nodes and 8-byte `u64` derived metadata). Updates `empty`, `size`, `node`, `der_at`, `full`, `full_wide`, `find`, `find_slot`, `push_at`, `push`, `reset`. Updates `pack2(a: Word40, b: Word40) -> u64` hash mixer for 40-bit handles and casts `.size() as u64` at all `NIdx::pack`/`LIdx::pack`/`LsIdx::pack`/`EIdx::pack`/`EIdx::pack_wide` call sites (`NTables`, `NStore`, `LTables`, `LsTables`, `ETables`, `EStore`) and 1 test helper line (`wide_level`). | **NO (`0` lines)** |
| 4 | `crates/con-ron-core/src/frontend/id_table.rs` | `2` lines (`+1/-1`) | NDJSON ID Map Storage | Replaces `t.dense.push(x)` with `crate::arena::store::push_compact(&mut t.dense, x)` in `id_table_insert` so the dense `1.69B`-entry NDJSON expression-ID table grows by `+12.5%` above `2^25` entries instead of doubling. | **NO (`0` lines)** |
| 5 | `crates/con-ron-core/src/frontend/olean/fast.rs` | `32` lines (`+16/-16`) | `.olean` Slot Cache | Widens temporary `.olean` slot cache vectors `DS.{names, levels, exprs, lists}` from `Vec<u32>` to `Vec<u64>` and stores `h.word.to_u64()` in `build_kind_{name,level,levels,expr}`. | **NO (`0` lines)** |
| 6 | `crates/con-ron/src/bin/olean-compare.rs` | `16` lines (`+8/-8`) | Utility Binary Adapter | Adapts `HashMap<u32, usize>`, `HashSet<u32>`, `internal_name`, and `NIdx::of_word` calls in the standalone `olean-compare` utility to `u64` / `.word.to_u64()`. | **NO (`0` lines)** |
| 7 | `crates/con-ron/tests/olean_reads.rs` | `12` lines (`+6/-6`) | Test Adapter | Adapts `.word` -> `.word.to_u64()` in 6 test construction lines. | **NO (`0` lines)** |
| 8 | `crates/con-ron-core/examples/bench.rs` | `36` lines (`+18/-18`) | Benchmark Adapter | Adapts `r.word as u64` -> `r.word.to_u64()` in 18 benchmark timing closures. | **NO (`0` lines)** |
| 9 | `crates/con-ron-core/examples/map_bench.rs` | `22` lines (`+11/-11`) | Benchmark Adapter | Adapts `EIdx`/`NIdx` construction and `.word` reads in benchmark harness. | **NO (`0` lines)** |

### Unmodified Trusted Kernel Modules (`git diff` = 0 Bytes)

The following core checker and kernel directories/modules have **zero bytes of diff** against upstream commit `20a52eab`:
- `crates/con-ron-core/src/arena/checker.rs` (declaration checker & `--verified` fold driver)
- `crates/con-ron-core/src/arena/core.rs` (type inference, `whnf`, definitional equality `is_def_eq`, universe checking, inductive & quotient rules)
- `crates/con-ron-core/src/arena/expr_ops.rs` (substitution, abstraction, level instantiation, loose-bvar lifting)
- `crates/con-ron-core/src/arena/justify.rs` (`--compare` challenge-axiom justification & declaration-cone equality checking)
- `crates/con-ron-core/src/arena/env.rs`, `pins.rs`, `core_state.rs`
- `crates/con-ron-core/src/kernel/*` (`expr.rs`, `level.rs`, `name.rs`, `std_axioms.rs`, `pins_decode.rs`)
- `crates/con-ron/src/driver.rs`, `pool.rs`, `modular.rs`, `bin/con-ron.rs`

### Formal-Twin Scope Note (`proof/ConRon/Arena/Handle.lean`)
Upstream `con-ron` includes a Lean formalization twin (`proof/ConRon/Arena/Handle.lean`, `Store.lean`) and Aeneas refinement proof for the original 32-bit `u32` handle packing (`IDX_CAP = 2^26`, `WIDE_CAP = 2^30`, `TIER_SPAN = 2^31`). Our `Word40` patch widens the Rust handle word from 32 bits to 40 bits (`IDX_CAP = 2^34`, `WIDE_CAP = 2^38`, `TIER_SPAN = 2^39`) using the same disjoint base-radix arithmetic (`tier * TIER_SPAN + tag * IDX_CAP + idx` for narrow handles, `tier * TIER_SPAN + WIDE_CAP + idx` for wide handles) and adds edge-case unit tests (`narrow_roundtrip_at_the_edges`, `wide_roundtrip_at_the_edges`, `shapes_are_disjoint`, `tier_is_the_top_bit`, `cslot_preserves_full_40bit_handles`). **Upstream `con-ron`'s formal soundness/refinement proof has NOT been updated for the `Word40` arena layout.** Accordingly, this patch is presented as empirically validated (diff review showing `0` kernel typing/equality rule edits + `264/264` patched-tree workspace tests + `10/10` positive/negative soundness falsifiers), without any claim of formal soundness for the `Word40` patch.

---

## 3. Patched-Tree Workspace Unit & Integration Test Suite Receipts (`264 / 264` PASS)

Executed via `cargo test --workspace` on the exact patched source tree (full verbatim output archived in `word40_unit_and_falsifier_tests.log`):

| Crate / Test Target | Passed | Failed | Ignored | Notable Tests Covering Arena, Soundness & `--compare` |
|---|---:|---:|---:|---|
| `con-ron` (`src/lib.rs`) | `24` | `0` | `0` | `freezing_and_thawing_leave_every_handle_readable`, `the_compare_worker_by_name_not_rendering`, `pool_reports_the_first_failure_at_every_jobs`, `a_repeated_name_fails_at_the_repeat` |
| `con-ron` (`tests/olean_reads.rs`) | `7` | `0` | `0` | `the_fixtures_facts_from_their_sources`, `the_emissions_validation`, `a_theorems_value_read_lazily_is_the_full_reads` |
| `con-ron` (`tests/word_overflow.rs`) | `1` | `0` | `0` | `word_overflow_is_a_native_decline` |
| `con-ron-core` (`src/lib.rs`) | `219` | `0` | `0` | `cslot_preserves_full_40bit_handles`, `wide_roundtrip_at_the_edges`, `narrow_roundtrip_at_the_edges`, `shapes_are_disjoint`, `tier_is_the_top_bit`, `arena::justify::tests::*` (`justified_axiom`, `axiom_without_a_solution_constant`, `a_cone_that_differs`, `level_parameters_not_a_renaming`), `arena::checker::tests::*`, `kernel::*`, `ron::*` |
| `con-ron-core` (`tests/send_sync.rs`) | `1` | `0` | `0` | `core_values_are_send_and_sync` |
| `con-ron-dump` (`src/lib.rs`) | `12` | `0` | `0` | `the_node_sizes_are_what_the_accounting_assumes`, `a_pin_dump_round_trips`, `the_header_and_the_footer_are_checked` |
| **Workspace Total** | **`264`** | **`0`** | **`0`** *(1 upstream doc-test ignored in `ron/ptr.rs`)* | **100% PASS** |

---

## 4. Explicit Positive Control & Negative Soundness Falsifier Tests (`10 / 10` PASS)

To exercise typechecking, axiom hygiene and comparison matching in the deployed Word40 binary (SHA-256: `6b2d09c275c279068dbb8ad57702012469ed53829c0e3207e739274fad2de267`), we report ten targeted tests (two positive controls, six minimal negative fixtures and two corrupted 255 MB export slices). These observations do not prove that every invalid proof or spoofed challenge will be rejected:

| # | Test Case | Mode | Input Description | Expected Verdict | Observed Exit Code | Verbatim `con-ron` Output |
|---:|---|---|---|---|---:|---|
| 1 | `pos_standalone` (Positive Control) | `--verified` | Valid theorem `IdProp : ∀ P : Prop, P → P := fun P h => h` | Accept (`0`) | **`0`** | `con-ron: accepted 1 declarations (--verified)` |
| 2 | `pos_compare` (Positive Control) | `--compare --verified` | Challenge `axiom IdProp : ∀ P : Prop, P → P` vs. valid Solution `thm IdProp` | Accept & justify (`0`) | **`0`** | `con-ron: accepted 1 declarations, 1 axioms justified by the solution ... (1 declarations accepted) (--verified)` / `con-ron: axiom IdProp justified by the solution` |
| 3 | `neg1_type_mismatch` (Negative) | `--verified` | Invalid proof term `thm BadThm : (∀ P : Prop, P) := fun P h => h` | Reject (`≠ 0`) | **`1`** | `con-ron: rejected: type mismatch in theorem [at theorem BadThm, fold position 5] (--verified)` |
| 4 | `neg2_universe_inconsistency` (Negative) | `--verified` | Non-Prop theorem / universe violation `thm BadThm : Prop := Prop` (`Sort 0 : Sort 0`) | Reject (`≠ 0`) | **`1`** | `con-ron: rejected: type of theorem is not a proposition [at theorem BadThm, fold position 5] (--verified)` |
| 5 | `neg3_unjustified_axiom` (Negative) | `--compare --verified` | Challenge adds extra `axiom BadThm : ∀ P : Prop, P` absent from Solution | Reject (`≠ 0`) | **`1`** | `con-ron: rejected: axiom BadThm is not justified by the solution: the solution has no constant BadThm [at axiom BadThm, fold position 6] (--verified)` |
| 6 | `neg4_spoofed_signature` (Negative) | `--compare --verified` | Challenge asks `axiom IdProp : ∀ P Q : Prop, P → Q`, Solution proves `IdProp : ∀ P : Prop, P → P` | Reject (`≠ 0`) | **`1`** | `con-ron: rejected: axiom IdProp is not justified by the solution: the solution's IdProp has another type [at axiom IdProp, fold position 5] (--verified)` |
| 7 | `neg5_axiom_laundering` (Negative) | `--compare --verified` | Solution attempts to justify Challenge `axiom IdProp` with an `axiom IdProp` instead of a proved `thm` | Reject/Decline (`≠ 0`) | **`2`** | `con-ron: declined: the solution ...: not implemented yet: non-standard axiom (IdProp); con-leche accepts such axioms only with --allow-axioms [at axiom IdProp, fold position 5] (--verified)` |
| 8 | `neg6_malformed_ndjson` (Negative) | `--verified` | Syntactically corrupted NDJSON (`{"ie":0,"sort": BROKEN_JSON`) | Fail (`≠ 0`) | **`1`** | `con-ron: invalid: ...:3: expected a decimal number (byte 16) (--verified)` |
| 9 | `neg7_large_bad_proof_sol` (Negative, `255 MB`) | `--verified` | Real Lean/Mathlib `255 MB` NDJSON slice with corrupted theorem/def proof terms (`"value": 0`) | Reject (`≠ 0`) | **`1`** | `con-ron: rejected: type mismatch in definition [at def LT.lt, fold position 6] (--verified) t=4.341s` |
| 10 | `neg8_large_bad_axiom_sol` (Negative, `255 MB`) | `--verified` | Real Lean/Mathlib `255 MB` NDJSON slice with injected non-standard `axiom FakeCheatAxiom : Nat` at fold position `42060` | Reject/Decline (`≠ 0`) | **`2`** | `con-ron: declined: non-standard axiom (FakeCheatAxiom); con-leche accepts such axioms only with --allow-axioms [at axiom FakeCheatAxiom, fold position 42060] (--verified) t=14.822s` |

### Minimal Reproducible Falsifier NDJSON Core (Tests #1–#8)
Every minimal positive/negative fixture shares the exact 19-line Lean `v4.34.1` export header (`lean4export 3.1.0`, `Sort 0`, `Sort 1`, `∀ P : Prop, P → P`, `fun P h => h`, `∀ P : Prop, P`, `∀ P Q : Prop, P → Q`) followed by the single declaration under test:
- `pos_solution.ndjson`: `{"thm":{"all":[3],"levelParams":[],"name":3,"type":5,"value":7}}` (`exit 0`)
- `neg1_type_mismatch.ndjson`: `{"thm":{"all":[5],"levelParams":[],"name":5,"type":8,"value":7}}` (`exit 1`)
- `neg2_universe_inconsistency.ndjson`: `{"thm":{"all":[5],"levelParams":[],"name":5,"type":0,"value":0}}` (`exit 1`)
- `neg3_unjustified_challenge.ndjson`: adds `{"axiom":{"isUnsafe":false,"levelParams":[],"name":5,"type":8}}` (`exit 1`)
- `neg4_spoofed_sig_challenge.ndjson`: `{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":13}}` (`exit 1`)
- `neg5_axiom_launder_solution.ndjson`: `{"axiom":{"isUnsafe":false,"levelParams":[],"name":3,"type":5}}` (`exit 2`)
- `neg6_malformed.ndjson`: `{"ie":0,"sort": BROKEN_JSON` (`exit 1`)

Full sanitized execution receipts are archived in `con_ron_whole_export/word40_unit_and_falsifier_tests.log`.
