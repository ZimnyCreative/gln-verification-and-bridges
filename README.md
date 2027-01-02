# GLn Independent Whole-Export `con-ron` Verification & Lean `v4.34.1` Statement-Fidelity Bridges

Independent verification receipts, arena-capacity patch, and Lean `v4.34.1` statement-fidelity bridge modules for [`constantterm/gln`](https://github.com/constantterm/gln) (commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`) and Prof. Andrew V. Sutherland's published MIT `lean4export` artifacts ([`https://math.mit.edu/~drew/gln/`](https://math.mit.edu/~drew/gln/)).

**Historical base release:** The 82 bridge count and 0/29, 27/29, 2/29 classification below describe the original base-release audit; see [ERRATA.md](ERRATA.md) for corrections and subsequent findings. The verification statements are scoped to the documented receipts, not fresh replays.

---

## 1. Summary of Contents

### (a) Whole-Export Single-Arena `con-ron` Verification (`con_ron_whole_export/`)

On [`https://math.mit.edu/~drew/gln/`](https://math.mit.edu/~drew/gln/), six of eight verification checks passed (`challenge export`, `comparator`, `con-leche --compare`, `Lean paranoid`, `nanoda`, `con-leche`), while the two whole-export `con-ron` checks (`Check #4: con-ron --compare --verified` and `Check #8: con-ron --verified`) exited with code `2` (`declined: arena: expr constructor at capacity`) because stock 32-bit `con-ron` caps `Expr::App` at $2^{30}$ nodes and narrow constructors at $2^{26}$ nodes per tier, whereas MIT's unmodified `99.74 GB` `Results-solution.ndjson` contains `1,692,837,583` expression nodes (`1,692,863,118` with `Results-challenge.ndjson`).

- **Arena Patch (`con_ron_whole_export/con_ron_unbounded_arena_word40.patch`):** A 9-file (`+420 / -398` lines) diff against upstream [`leanprover/con-ron`](https://github.com/leanprover/con-ron) commit `20a52eab22c5addb379ae7371a95243bcca929c3` widening arena handles from `u32` to byte-aligned 40-bit `Word40([u8; 5])` (`WIDE_CAP = 2^38`, `IDX_CAP = 2^34`) with split-column storage (`Tbl { nodes, der, cons }`) and 9-byte `CSlot`.
- **Empirical Validation vs. Formal Soundness Scope (`con_ron_whole_export/WORD40_PATCH_VALIDATION.md`):** The `Word40` patch is **empirically validated** via `264 / 264` passing workspace unit/integration tests on the patched tree (`cargo test --workspace`), `10 / 10` explicit positive controls and negative soundness falsifiers on the deployed release binary (`word40_unit_and_falsifier_tests.log`), and line-by-line diff review confirming `0` lines modified in any kernel typing, definitional-equality, reduction, universe, inductive, quotient, `--verified`, or `--compare` module. **Upstream `con-ron`'s formal soundness/refinement proof (Lean twin + Aeneas refinement) has NOT been updated for the `Word40` arena layout**; no formal soundness claim is made for the patched binary.
- **Whole-Export Single-Arena Receipts (`con_ron_whole_export/WHOLE_EXPORT_CON_RON_RECEIPTS.md`):** Running against MIT's unmodified, SHA-256-verified NDJSON exports in a single arena/process without sharding (no priority or superiority claim is made relative to modular or sharded runs), both checks exited `0` (execution-host hardware/OS/storage identifiers, detailed OS resource counters, and absolute local run paths redacted in the published transcripts):
  - **Check #8 (`con-ron --verified --jobs=8`):** `exit 0`, `accepted 2314919 declarations (--verified)`, `1h 01m 58s`, peak RSS `60.69 GiB`.
  - **Check #4 (`con-ron --compare --verified --jobs=8`):** `exit 0`, `accepted 114378 declarations, 516 axioms justified by the solution ... (2314919 declarations accepted) (--verified)` (including all `29` `Results.*` headline theorems), `57m 16.22s`, peak RSS `60.81 GiB`.

### (b) Lean `v4.34.1` Statement-Fidelity Bridges & 29-Theorem Gap Matrix (`statement_fidelity_lean/`, `reports/`)

Kernel-checked type-theoretic soundness of `Results-solution.ndjson` does not by itself answer whether the `37,779`-line `Challenge.lean` definitions match classical mathematical statements. This package provides `82` kernel-checked Lean `v4.34.1` bridge theorems (against stock Mathlib `v4.34.1`, commit `d13f23b723b8a846827a245b89c10fc7d3f11612`), dependency-cone/non-vacuity probes, and a 3-tier gap matrix across all `29` `Results.*` theorems:

- **Top-Level Monolithic Headline Classification (`reports/STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md`):**
  - **`0 / 29`** monolithic top-level headline theorems are fully bridged to stock Mathlib `v4.34.1` (stock Mathlib lacks native higher-rank adelic automorphic representations, $\ell$-adic étale cohomology, Chow motives, Fontaine period rings, the global topological Langlands group, and general reductive group schemes).
  - **`27 / 29`** top-level theorems (`#1`–`#24`, `#27`–`#29`) are **Tier (2) `PARTIAL_FORMAL_BRIDGE + CUSTOM_THEORY_AUDIT`**, with `82` kernel-checked bridges (`36` in `BridgesA` + `46` in `BridgesB`), domain non-vacuity witnesses, and `Classical.epsilon` totalization sealing, paired with explicit audits of all remaining unbridged custom theories.
  - **`2 / 29`** top-level theorems (`#25` `Results.points_are_zeros_definition`, `#26` `Results.shtukas_definition`) are **Tier (3) `HUMAN_EXPERT_INTERPRETATION_GAP`** (internal author-specific rank-lattice and number-field shtuka framework exports).
- **Sub-Claim Package Split (`reports/SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md`):** Among the `10` classical sub-claim packages compiled against `import Mathlib`-only target files (`IndependentTargets_01_15.lean`, `IndependentTargets_16_29.lean`):
  - **Sub-Tier `1A` (`1` package — direct pre-existing upstream stock-Mathlib constant):** Classical Riemann Hypothesis (`#4`, `#23`, anchored directly to `_root_.RiemannHypothesis` in `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185-186`, plus `completedRiemannZeta` / `analyticOrderNatAt` in `#23` and `#25`).
  - **Sub-Tier `1B` (`9` packages — newly formulated target definitions written in stock-Mathlib `v4.34.1` vocabulary, explicitly sub-classified by mathematical gap type):**
    - **`1B-Direct-Elementary` (`#19` Grothendieck–Katz scalar/matrix ODE $p$-curvature forms over $\mathbb{Q}(X)$ / $K(X)$):** Classical hypotheses and conclusions stated directly in native Mathlib polynomials, rational functions, matrices, and derivatives (`↔`, `0` `sorryAx`, `0` `Classical.epsilon` nodes in `#19`'s `7,247`-decl cone, no missing cohomology machinery; exact hypotheses documented in `SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md`).
    - **`1B-Analytic-Regularity` (`#3`/`#20` Classical Selberg $\lambda_1 \ge 1/4$ on $\Gamma_0(N)\backslash\mathbb{H}$, `#7`/`#24` Maass $\lambda = 1/4$ Hecke eigenvalue algebraicity):** Stated directly on smooth $\Gamma_0(N)$ cusp eigenforms, explicitly noting the classical elliptic-regularity correspondence to the self-adjoint $L^2(\Gamma_0(N)\backslash\mathbb{H}, \chi)$ spectral domain (not yet formalized in Mathlib `v4.34.1`).
    - **`1B-Missing-Theory-Proxy` (`#6`/`#21` Hasse-Weil abstract rep + existential `β,μ,N,ε`, `#1+#11+#13` Sato-Tate abstract rep + `G^1`, `#15`/`#24` Fontaine-Mazur weight-zero `PadicAlgCl ℓ` topology, `#16` custom abelian-variety/Tate-module wrapper, `#1+#17`/`#21`/`#22` Deligne Weil point-count polynomials without $H^i_{\text{ét}}$ Frobenius identification, `#18` custom SGA 1 $\pi_1^{\text{ét}}$ & Kähler genus, and `#19`'s geometric scheme form):** Upstream Mathlib `v4.34.1` lacks the underlying cohomological, scheme-theoretic, or profinite theory; all hypotheses, bridge directions (`↔` vs. `→`), and remaining mathematical identification gaps are documented line-by-line.
- **Dependency-Cone & Non-Vacuity Audit (`reports/CHALLENGE_CONE_AND_NONVACUITY_AUDIT.md`):** Exhaustive finite-DAG counts across the full `19,844,093`-line `Results-challenge.ndjson` export (SHA-256 `8877c7ea795aab5af1b892d4075718b2ac6d5c36be3914a2c45814faa4363803`; `26,427` `def`s, `85,349` `thm`s, `67` `opaque`s, `4` `axiom`s, `4` `quot`s, `2,527` `inductive`s, `2,750` `ctor`s, `2,529` `rec`s; `unresolved = 0`) establish `0` `sorryAx` in theorem/declaration types, `0` unmonitored `sorryAx` outside `comparator.json` (`516/516` `sorryAx`-bearing `thm`s enforced in `comparator.json`, SHA-256 `ed38cb3f...`), `0` `Classical.epsilon` nodes in `#19`'s cone, `470/470` transitive `Challenge.lean` helper leaves referenced by the `82` bridges covered in `comparator.json`, and `0` `sorry`/`admit`/`axiom`/`unsafe`/`extern`/`implemented_by` tokens across `129,496` non-`Challenge.lean` solution `.lean` files (`constantterm/gln` commit `9924a353b78b`). For open-ended semantic/vacuity loophole review: **none found in the specified audit**.

---

## 2. Repository Layout

```text
gln-verification-and-bridges/
├── README.md
├── LICENSE                                         # Apache License 2.0 (Zimny Creative authored files)
├── NOTICE                                          # Attribution & upstream license notices
├── SHA256SUMS.txt                                  # SHA-256 checksums of all files in this archive
├── con_ron_whole_export/
│   ├── con_ron_unbounded_arena_word40.patch        # Diff vs. leanprover/con-ron@20a52eab (Apache-2.0)
│   ├── WORD40_PATCH_VALIDATION.md                  # Diff audit, 264/264 unit tests, 10/10 falsifiers
│   ├── word40_unit_and_falsifier_tests.log         # Sanitized cargo test & soundness falsifier log
│   ├── WHOLE_EXPORT_CON_RON_RECEIPTS.md            # Check #4 & Check #8 whole-export receipts
│   ├── MIT_SHA256SUMS.txt                          # Official MIT export SHA-256 checksums
│   ├── check4_con_ron_compare.{stdout,stderr}      # Redacted Check #4 output, timings & peak RSS
│   ├── check4_{sha256_verification,summary}.txt
│   ├── check8_con_ron_verified.{stdout,stderr}     # Check #8 stdout & redacted stderr/timings
│   └── check8_{sha256_verification,summary}.txt
├── statement_fidelity_lean/
│   ├── lean-toolchain                              # leanprover/lean4:v4.34.1
│   ├── lakefile.toml                               # Pins mathlib4 rev d13f23b723b8a846827a245b89c10fc7d3f11612
│   ├── lake-manifest.json
│   ├── BridgesA/
│   │   ├── IndependentTargets_01_15.lean           # import Mathlib only (97 decls, 0 sorryAx)
│   │   ├── FormalBridges_01_15.lean                # 36 kernel-checked bridges (#1-#15)
│   │   └── AxiomOriginAudit_01_15.lean
│   ├── BridgesB/
│   │   ├── IndependentTargets_16_29.lean           # import Mathlib only (370 decls, 0 sorryAx)
│   │   └── FormalBridges_16_29.lean                # 46 kernel-checked bridges (#16-#29)
│   ├── SemanticAuditProofs.lean                    # Kernel-checked semantic & ODE probes
│   ├── ColdAuditProbes.lean                        # Independent kernel stress-test probes
│   └── AxiomOriginAudit_All29.lean                 # Unified all-29 axiom-origin audit
└── reports/
    ├── STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md # Unified 29-theorem 3-tier gap matrix
    ├── SHARD_A_THEOREMS_01_15_MATRIX.md            # Detailed matrix for #1-#15
    ├── SHARD_B_THEOREMS_16_29_MATRIX.md            # Detailed matrix for #16-#29
    ├── SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md  # Line-by-line Sub-Tier 1A vs. 1B audit
    ├── CHALLENGE_CONE_AND_NONVACUITY_AUDIT.md      # Full NDJSON statement-cone & non-vacuity audit
    ├── all29_axiom_origin_audit.log                # Unified Lean v4.34.1 kernel audit log
    ├── all29_transitive_sorry_leaves.txt           # All 470 Challenge.lean helper leaves (470/470 in comparator.json)
    ├── all_29_clause_locations.txt                 # Exact Challenge.lean line map for all 29 theorems
    └── cold_cone_full_summary.json                 # Machine-readable 29-theorem cone summary
```

---

## 3. Independent Replay Instructions

### 3.1 Replaying Whole-Export `con-ron` Verification (Check #8 & Check #4)

**Requirements:** `git`, Rust toolchain (`rustc` / `cargo`), `curl`, `zstd`, `sha256sum`, `~120 GB` free disk space, and `>= 64 GiB` RAM (peak RSS `~60.8 GiB`; swap recommended on 64 GiB hosts during the parse phase).

```bash
# 1. Clone upstream con-ron at the exact base commit and apply the Word40 arena patch
git clone https://github.com/leanprover/con-ron.git
cd con-ron
git checkout 20a52eab22c5addb379ae7371a95243bcca929c3
git apply /path/to/gln-verification-and-bridges/con_ron_whole_export/con_ron_unbounded_arena_word40.patch

# 2. Run the workspace test suite on the patched tree (expected: 264 passed; 0 failed)
cargo test --workspace

# 3. Build the release binary (overflow-checks = true, lto = "fat")
cargo build --release --bin con-ron

# 4. Download MIT's published exports and verify SHA256SUMS
mkdir -p exports && cd exports
curl -LO https://math.mit.edu/~drew/gln/exports/SHA256SUMS
curl -LO https://math.mit.edu/~drew/gln/exports/Results-challenge.ndjson.zst
curl -LO https://math.mit.edu/~drew/gln/exports/Results-solution.ndjson.zst
zstd -d Results-challenge.ndjson.zst Results-solution.ndjson.zst
sha256sum -c SHA256SUMS

# 5. Replay Check #8 (standalone solution verification)
../target/release/con-ron --verified --jobs=8 --progress=2% \
  Results-solution.ndjson

# 6. Replay Check #4 (challenge-vs-solution comparison)
../target/release/con-ron --compare --verified --jobs=8 --progress=2% \
  Results-challenge.ndjson Results-solution.ndjson
```

### 3.2 Replaying the Lean `v4.34.1` Statement-Fidelity Bridges & Audits

**Requirements:** `elan` / Lean `v4.34.1` (`lean-toolchain` pins `leanprover/lean4:v4.34.1`), `lake`, and `git` / `curl`. `Challenge.lean` and `comparator.json` are not redistributed in this archive and are fetched directly from `constantterm/gln` (`2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`) or MIT's bundle (`https://math.mit.edu/~drew/gln/`).

```bash
cd statement_fidelity_lean

# 1. Fetch upstream Challenge.lean and comparator.json and verify SHA-256 checksums
curl -fsSL https://raw.githubusercontent.com/constantterm/gln/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/Challenge.lean -o Challenge.lean
curl -fsSL https://raw.githubusercontent.com/constantterm/gln/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/comparator.json -o comparator.json
printf '%s\n' \
  '7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d  Challenge.lean' \
  'ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e  comparator.json' \
  | sha256sum -c -

# 2. Fetch Mathlib v4.34.1 prebuilt cache and build Challenge.olean
lake exe cache get
lake build Challenge

# 3. Replay clean-room stock-Mathlib targets (0 Challenge imports)
mkdir -p .lake/build/lib/lean/BridgesA .lake/build/lib/lean/BridgesB
lake env lean --tstack=400000 -o .lake/build/lib/lean/BridgesA/IndependentTargets_01_15.olean BridgesA/IndependentTargets_01_15.lean
lake env lean --tstack=400000 -o .lake/build/lib/lean/BridgesB/IndependentTargets_16_29.olean BridgesB/IndependentTargets_16_29.lean

# 4. Replay all 82 formal bridges (#1-#15 and #16-#29)
lake env lean --tstack=400000 -o .lake/build/lib/lean/BridgesA/FormalBridges_01_15.olean BridgesA/FormalBridges_01_15.lean
lake env lean --tstack=400000 -o .lake/build/lib/lean/BridgesB/FormalBridges_16_29.olean BridgesB/FormalBridges_16_29.lean

# 5. Replay semantic/non-vacuity probes and kernel axiom-origin audits
lake env lean --tstack=400000 SemanticAuditProofs.lean
lake env lean --tstack=400000 ColdAuditProbes.lean
lake env lean --tstack=400000 BridgesA/AxiomOriginAudit_01_15.lean
lake env lean --tstack=400000 AxiomOriginAudit_All29.lean
```

---

## 4. License & Attribution

- Zimny Creative's newly authored Lean `v4.34.1` modules, audit reports, and documentation in this repository are licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE)).
- `con_ron_whole_export/con_ron_unbounded_arena_word40.patch` is a diff against upstream [`leanprover/con-ron`](https://github.com/leanprover/con-ron) (commit `20a52eab22c5addb379ae7371a95243bcca929c3`), which is licensed under the **Apache License, Version 2.0**.
- See [`NOTICE`](NOTICE) for full upstream attributions (`leanprover/con-ron`, `constantterm/gln`, Lean 4, Mathlib4, and Prof. Andrew V. Sutherland's published MIT verification artifacts).
