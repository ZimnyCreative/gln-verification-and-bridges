# Dependency-Cone, Non-Vacuity, & Semantic-Probe Audit of `constantterm/gln`'s `37,779`-Line `Challenge.lean`

**Date (UTC):** 2026-12-31  
**Target Repository & Commit:** [`https://github.com/constantterm/gln`](https://github.com/constantterm/gln) at commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474` (Lean `v4.34.1` commit `5045d0056413266e57c625dcd7c365b10e377c52`, Mathlib `v4.34.1` commit `d13f23b723b8a846827a245b89c10fc7d3f11612`)  
**Audited MIT Verification Bundle (`https://math.mit.edu/~drew/gln/`):**
- `Challenge.lean` (`37,779` lines, `1,927,468` bytes): SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`
- `comparator.json` (`3,870` lines, `3,858` unique theorem obligations; `permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`): SHA-256 `ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e`
- `Results-challenge.ndjson` (`19,844,093` lines, `1,081,293,505` bytes; `lean4export` `v3.1.0`): SHA-256 `8877c7ea795aab5af1b892d4075718b2ac6d5c36be3914a2c45814faa4363803`
- Kernel-checked Lean `v4.34.1` probe modules: [`../statement_fidelity_lean/SemanticAuditProofs.lean`](../statement_fidelity_lean/SemanticAuditProofs.lean), [`../statement_fidelity_lean/ColdAuditProbes.lean`](../statement_fidelity_lean/ColdAuditProbes.lean)
- Machine-readable cone data: [`cold_cone_full_summary.json`](cold_cone_full_summary.json), [`all_29_clause_locations.txt`](all_29_clause_locations.txt)

---

## 1. Executive Audit Summary & Epistemic Scope

This report audits the kernel dependency cones, `sorryAx` / `comparator.json` coverage, `Classical.epsilon` totalization hygiene, and targeted semantic/non-vacuity stress-test probes for all `29` `Results.*` declarations in `Challenge.lean`.

- **Audit Verdict (Scoped):**
  - **Exhaustively Measured Finite-DAG & Source-Hygiene Counts (`= 0`):** Across `Results-challenge.ndjson` (`19,844,093` lines, SHA-256 `8877c7ea795aab5af1b892d4075718b2ac6d5c36be3914a2c45814faa4363803`, brace-aware parser covering all `def`/`thm`/`opaque`/`axiom`/`quot`/`inductive`/`ctor`/`rec` nodes, `unresolved = 0`), `comparator.json` (SHA-256 `ed38cb3f4b485b1110c11b77529d609d00f75b31283bc1e75ced2452e8e7b18e`), and `constantterm/gln` commit `9924a353b78b` (`129,496` non-`Challenge.lean` `.lean` files, comment/string-stripped scan): **`0`** `sorryAx` in theorem/declaration types, **`0`** unmonitored `sorryAx` outside `comparator.json` (`516/516` `sorryAx`-bearing `thm`s enforced), **`0`** `sorry`/`admit`/`axiom`/`unsafe`/`extern`/`implemented_by` tokens in the `129,496` solution `.lean` files, and **`0`** `Classical.epsilon` nodes in `#19`'s `7,247`-declaration statement cone.
  - **Open-Ended Semantic & Vacuity Loophole Review:** **None found in the specified audit** across the targeted Lean `v4.34.1` stress-test probes in `SemanticAuditProofs.lean` and `ColdAuditProbes.lean`.
- **Consistent Tier Classification:** This dependency-cone and non-vacuity audit complements — and does **not** override — the 3-tier formal statement-fidelity gap classification in [`STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md`](STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md) (`0/29` monolithic top-level headline theorems fully bridged to stock Mathlib `v4.34.1`, `27/29` partial headline bridges with audited custom theories, and `2/29` internal-framework expert interpretation gaps `#25`, `#26`; see also [`SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md`](SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md) for the Sub-Tier `1A` vs. `1B` split).

### Key Kernel-Verified Findings

1. **Complete Brace-Aware NDJSON Dependency-Cone Traversal (`19,844,093` Lines, `unresolved = 0`):**
   - Parsed every declaration kind in `Results-challenge.ndjson`: `26,427` `def`s, `85,349` `thm`s, `67` `opaque`s, `4` `axiom`s, `4` `quot`s, `2,527` `inductive` types (including all Lean `structure`s and `class`es), `2,750` `ctor`s, and `2,529` `rec`s (`unresolved = 0`).
   - Across all `29 / 29` `Results.*` theorems (`7,058` to `22,043` transitive kernel declarations per statement cone): **`sorry_in_statement_cone = false`**, `type_sorry = 0`, `non_thm_sorry = 0`.
   - The **only** 0-constructor inductives reachable in any statement cone are Lean core's `False` and `PEmpty`.
   - Exactly `516` `thm` declarations in `Results-challenge.ndjson` contain `sorryAx` in their proof body (`29` top-level `Results.*` theorems + `487` intermediate setup lemmas in `Challenge.lean`), and **`516 / 516` (`100%`, `not_in_comparator = 0`)** are mandatory proof obligations in `comparator.json` (`3,858 / 3,858` reverse-verified `thm`s in `comparator.json`).
2. **`Classical.epsilon` Totalization Hygiene:**
   - `Challenge.lean` contains `55` occurrences of `Classical.epsilon`, `0` direct occurrences of `Classical.choose`, `1` `Inhabited` instance (`Flag α := ⟨0⟩`, `L17078`), and `22` `if h : ∃ ... then h.choose else ...` expressions.
   - **Theorem #19 (`Results.p_curvature_theorem`, `7,247` declarations)** has **`uses_epsilon = false`** across its entire transitive kernel cone (`0` `Classical.epsilon`).
   - **Theorem #25 (`Results.points_are_zeros_definition`, `7,274` declarations)** has `uses_epsilon = true` via `GaussianFoundations.Flag.joint` (`Challenge.lean:11948`) and Mathlib's `Filter.lim`; `Flag.joint`'s defining laws (`instIsFiniteMeasureProdRealJoint`, `joint_univ`, `joint_and`, `d2_eq_zero`, `L11993–12018`) are `sorry`-theorems in `Challenge.lean` and therefore mandatory obligations in `comparator.json`.
   - **Theorem #1 (`Results.words`, `L37621–37626`)** and companion clauses (`Projector.Result` `L24450`, `Ring.Laws` `L27136`, `DeRhamRingEmbedding` `L5388`, `ProperChow.Duality` `L26898`, `#6` `Cusp.IsLoc`/`HasRealParameter`/`HasComplexParameter`) explicitly seal the defining predicates `P (Classical.epsilon P)` for the chosen witnesses (`IsRecs rec'`, `IsEps deligneEpsilon`, `IsPhiL`, `IsPhiG`, `Cusp.loc`, `parR`, `parC`, etc.) and prove `∃ a ε r, IsLocalLanglandsData a ε r`, discharging the `IsLocalLanglandsData` antecedent across `#1, #3–#6, #9–#13, #15–#17, #20–#24`.
3. **Targeted Lean `v4.34.1` Stress-Test & Non-Vacuity Probes (`SemanticAuditProofs.lean`, `ColdAuditProbes.lean`):**
   - **Classical RH & Zero-Free Exponential Refutation:** `_root_.RiemannHypothesis` resolves directly to Mathlib's `Mathlib/NumberTheory/LSeries/RiemannZeta.lean:185-186`. `ColdAuditProbes.lean` proves `completed_xi_rh_implies_mathlib_riemann_hypothesis` and `no_order_one_zero_free_exponential_has_bidirectional_vertical_decay` (refuting zero-free order-1 `exp(as + b)` completions), while `Challenge.lean` also asserts infinitely many critical-line zeros (`ZerosAndPoles.Orders` `L33587`, `ZerosAndPoles.Lifts` `L33608`).
   - **Local Langlands & Weil-Deligne Factors:** `ColdAuditProbes.lean` checks `WD` local factors on unramified Satake matrices and ramified Steinberg monodromy $N = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$; unramified diagonal Weil-Deligne representations yield $2^{\aleph_0}$ pairwise non-isomorphic classes, preventing 1-element collapse of `IsLocalLanglandsCorrespondence`.
   - **Grothendieck Section Conjecture Topology & Scope:** `ColdAuditProbes.lean` proves `bot_topologicalSpace_is_discrete` and `continuous_into_pi1_iff_locallyConstant_on_every_finite_etale_fibre`, confirming `EtaleFundamentalGroup ξ` (`L29479–29482`) carries the profinite evaluation topology induced from `⊥` (discrete, not indiscrete `⊤`), and `#18` includes full profinite proper ($g \ge 2$), open ($2g + r > 2$), and birational section conjectures alongside pro-$p$ variants.
   - **Selberg `1/4` Weight-0 Exceptional-Value Check:** `ColdAuditProbes.lean` confirms the discrete-series exception $\frac{\ell}{2}(1 - \frac{\ell}{2})$ in `Hyperbolic.real` (`L31026`) vanishes identically when $k_w = 0$, leaving strictly $\mu_w \in \mathbb{R}$ and $\mu_w \ge 1/4$.
   - **$p$-Curvature Differential Recurrence:** `SemanticAuditProofs.lean` verifies `higher` on concrete ODEs ($y' = cy$ and $2Xy' = y$).
4. **Resolution of Community Review Questions (`#118`, `#181`, `#234`, `#235`, `#238`):**
   - **Issue `#118`:** `Model.AdicReciprocity` (`L23721`) requires `Geometric ρ`, which explicitly includes `Continuous ρ` (`L23668`).
   - **Issue `#181`:** In addition to $\Gamma_0(N)$ over $\mathbb{Q}$ (`Rational N`, `L31117`), `SelbergBoundClassicalForms` (`L31131`) also proves `∀ F [NumberField F], (∀ n > 0, Selberg F n) ∧ Hyperbolic F` for principal congruence level $\Gamma(N)$ (`L30942`, `L30982`) over every number field $F$ and rank $n \ge 1$.
   - **Issue `#234` (`ZeroCountLeDegree`):** `ZeroCountLeDegree` (`AnabelianGeometry/Foundations/FunctionFields/Genus/Statement.lean:16`) is vacuously true, but is unused (`0` callers in `gln_repo`, `0` occurrences in `Challenge.lean`); `Genus/Main.lean:33` instead uses the guarded `ZeroCountLeDegreeOnZeros` (`RestrictedStatement.lean:11`).
   - **Issue `#235`:** In addition to projective `Field.HasseWeilSerre` (`L24290`), `Results.hasse_weil_smooth_proper` (`L37695`) also includes `Proper.GoodReduction ∧ Complete.Result ∧ ProperChow.Result ∧ FiniteType.Whole` covering non-projective smooth proper schemes (`SmoothOfRelativeDimension d f ∧ IsProper f`, `L26086`) and separated finite-type schemes (`L26524`, `L35157–35322`).
   - **Issue `#238` (`HeightedPlaceSystem.ht`):** Although `HeightedPlaceSystem` (`L27988`) in isolation permits `ht = 0`, `Results.shtukas_definition` (`L37755`, `L37222`) binds `W` via `Nonempty (W.In S)` (`L29250`), identifying `W.ht X = extendedHeight (sub X)` on a full sublattice of the Arakelov model `B.L`.

---

## 2. Complete Kernel-DAG Statement-Cone Metrics (All 29 `Results.*` Theorems)

Computed across all `19,844,093` lines of `Results-challenge.ndjson` (`unresolved = 0`, `type_sorry = 0`, `non_thm_sorry = 0`, `516/516` `sorryAx` `thm`s in `comparator.json`, `3,858/3,858` reverse-matched `thm`s in `comparator.json`; machine-readable JSON in [`cold_cone_full_summary.json`](cold_cone_full_summary.json)):

| # | Theorem (`Results.*`) | `Challenge.lean` Lines | Cone Decls | `def` + `opaque` | `ind` / `ctor` / `rec` | `0`-Ctor Inds | `sorryAx` in Cone | `uses_epsilon` |
|---:|---|---:|---:|---:|---:|---:|:---:|:---:|
| 1 | `words` | `37621–37626` | `20,840` | `7,830` | `901 / 965 / 903` | `False, PEmpty` | `false` | `true` |
| 2 | `cusp_forms_are_covers` | `37627–37629` | `13,993` | `5,228` | `677 / 730 / 679` | `False` | `false` | `true` |
| 3 | `ramanujan_selberg` | `37630–37633` | `12,920` | `4,876` | `621 / 673 / 623` | `False` | `false` | `true` |
| 4 | `riemann_hypothesis_standard_and_pairs` | `37634–37638` | `12,210` | `4,658` | `589 / 642 / 591` | `False` | `false` | `true` |
| 5 | `base_change_induction_strong_artin` | `37639–37642` | `15,623` | `5,880` | `675 / 735 / 677` | `False` | `false` | `true` |
| 6 | `purity_and_riemann_hypothesis` | `37643–37646` | `14,892` | `5,541` | `654 / 706 / 656` | `False` | `false` | `true` |
| 7 | `eigenvalue_one_quarter_implies_artin` | `37647–37649` | `13,500` | `5,155` | `640 / 692 / 642` | `False` | `false` | `true` |
| 8 | `cusp_forms_equiv_irreducible_representations` | `37650–37657` | `15,611` | `5,959` | `803 / 858 / 805` | `False` | `false` | `true` |
| 9 | `functoriality_all_representations` | `37658–37660` | `17,948` | `6,815` | `756 / 845 / 758` | `False` | `false` | `true` |
| 10 | `galois_to_automorphic` | `37661–37663` | `19,396` | `7,230` | `843 / 906 / 845` | `False, PEmpty` | `false` | `true` |
| 11 | `riemann_hypothesis_automorphic_and_sato_tate` | `37664–37671` | `18,531` | `7,040` | `879 / 946 / 881` | `False, PEmpty` | `false` | `true` |
| 12 | `automorphic_to_galois` | `37672–37676` | `15,669` | `5,758` | `640 / 693 / 642` | `False` | `false` | `true` |
| 13 | `arithmetic_representations_de_rham` | `37677–37680` | `14,500` | `5,319` | `621 / 673 / 623` | `False` | `false` | `true` |
| 14 | `weight_monodromy_theorem` | `37681–37683` | `18,170` | `6,719` | `809 / 872 / 811` | `False, PEmpty` | `false` | `true` |
| 15 | `artin_type_implies_artin` | `37684–37685` | `15,202` | `5,586` | `613 / 665 / 615` | `False` | `false` | `true` |
| 16 | `weights_zero_one_iff_abelian_varieties` | `37686–37691` | `19,644` | `7,288` | `890 / 953 / 892` | `False, PEmpty` | `false` | `true` |
| 17 | `hasse_weil_smooth_proper` | `37692–37698` | `20,841` | `7,767` | `953 / 1019 / 955` | `False, PEmpty` | `false` | `true` |
| 18 | `section_conjecture_theorem` | `37699–37724` | `17,575` | `6,467` | `792 / 837 / 794` | `False, PEmpty` | `false` | `true` |
| 19 | `p_curvature_theorem` | `37725–37729` | `7,247` | `2,693` | `424 / 465 / 426` | `False` | `false` | **`false`** |
| 20 | `ramanujan` | `37730–37731` | `12,920` | `4,876` | `621 / 673 / 623` | `False` | `false` | `true` |
| 21 | `riemannForMotives` | `37732–37733` | `22,043` | `8,277` | `986 / 1052 / 988` | `False, PEmpty` | `false` | `true` |
| 22 | `automorphyOfMotives` | `37734–37735` | `21,776` | `8,134` | `963 / 1029 / 965` | `False, PEmpty` | `false` | `true` |
| 23 | `grandRiemann` | `37736–37737` | `18,667` | `7,121` | `886 / 955 / 888` | `False, PEmpty` | `false` | `true` |
| 24 | `eigenvalueOneQuarter` | `37738–37739` | `16,817` | `6,291` | `682 / 735 / 684` | `False` | `false` | `true` |
| 25 | `points_are_zeros_definition` | `37753–37754` | `7,274` | `2,903` | `487 / 519 / 489` | `False` | `false` | **`true`** |
| 26 | `shtukas_definition` | `37755–37756` | `11,816` | `4,429` | `737 / 784 / 739` | `False` | `false` | `true` |
| 27 | `periodRings` | `37757–37758` | `9,466` | `3,445` | `446 / 486 / 448` | `False` | `false` | `true` |
| 28 | `arthurForm` | `37770–37774` | `7,058` | `2,616` | `440 / 473 / 442` | `False` | `false` | `true` |
| 29 | `genericTempered` | `37775–37776` | `7,209` | `2,634` | `435 / 467 / 437` | `False` | `false` | `true` |

---

## 3. Explicit Scope Boundaries

1. **Number Fields (Char $0$) vs. Function Fields:** Theorems `#1–#18`, `#20–#24`, `#28–#29` quantify over number fields `[Field F] [NumberField F]`. Theorem `#19` (`p_curvature_theorem`) holds over arbitrary characteristic-zero base fields `k`.
2. **$\mathrm{GL}_n$ vs. Split Reductive Groups (`#28`, `#29`):** Full reciprocity, functoriality, and GRH (`#1–#17`, `#20–#24`) concern $\mathrm{GL}_n$ (and transfers from $\prod_i \mathrm{Res}_{E_i/F}\mathrm{GL}_{n_i} \to \mathrm{GL}_m$). `#28` (`arthurForm`) and `#29` (`genericTempered`) apply to **split** reductive/Chevalley groups using `Challenge.lean`'s elementary-matrix `ArthurParameters` model (not non-split/quasi-split groups), and `#29` imposes `HasIwahoriVector` at finite places $v$.
3. **Universe `Type 0` (`Scheme.{0}`):** All quantified fields, schemes, and Hilbert spaces live in `Type 0`.
4. **Omitted Repository Directories (`AbcConjecture/`, `ZilberPink/`):** Present in the `constantterm/gln` git tree at `2e2c0bfdd88e`, but excluded from `Challenge.lean` and `comparator.json`.
5. **Human Domain-Expert Interpretation Gaps:** For all custom definitions outside stock Mathlib `v4.34.1` (higher-rank adelic automorphic representations, $\ell$-adic étale cohomology, Chow motives, Fontaine period rings, topological Langlands group, and `ArthurParameters`), domain-expert review of `Challenge.lean`'s formal definitions remains essential; see [`STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md`](STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md) and [`SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md`](SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md).
