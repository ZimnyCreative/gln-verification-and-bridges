# GLn verification and statement-fidelity bridges

Zimny Creative documents two completed single-process, whole-export `con-ron` checks and an independent Lean 4.34.1 statement-fidelity audit of the 29 `Results.*` headlines in [constantterm/gln](https://github.com/constantterm/gln), at commit `2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474`. The checks used the unmodified published [MIT verification exports](https://math.mit.edu/~drew/gln/).

The 82 bridge count and headline classifications below refer to the historical base-release audit. See [ERRATA.md](../ERRATA.md) for corrections and subsequent findings.

## Results and scope

| Artifact | Recorded result |
|---|---|
| Check #8, `con-ron --verified` | Exit 0; accepted 2,314,919 solution declarations |
| Check #4, `con-ron --compare --verified` | Exit 0; accepted 114,378 challenge declarations, with 516 challenge axioms justified by the solution |
| Bridge modules | 82 kernel-checked Lean 4.34.1 bridge theorems |
| Headline statement-fidelity matrix | 0/29 fully bridged to stock Mathlib; 27/29 partial formal bridges plus custom-theory audits; 2/29 human-expert interpretation gaps |

The two whole-export checks use a Word40 arena-capacity patch on upstream [con-ron](https://github.com/leanprover/con-ron) commit `20a52eab22c5addb379ae7371a95243bcca929c3`. Patch validation records 264 passing workspace tests on the patched tree and 10 passing positive/negative controls. The upstream formal soundness/refinement proof has **not** been updated for the modified representation. These are empirical checker receipts, distinct from unmodified or sharded checker runs.

The bridge audit concerns the mathematical statements, not merely the acceptance of their proofs. Partial bridges and audits do not establish equivalence of every classical headline; the two interpretation gaps concern `Results.points_are_zeros_definition` and `Results.shtukas_definition`. See the detailed matrices for individual target hypotheses, directions and remaining gaps.

## Reproduction

Start with the [full replay instructions in the repository README](../README.md), §3.

### Whole-export verification

1. Clone the specified upstream con-ron commit, apply the [Word40 patch](../con_ron_whole_export/con_ron_unbounded_arena_word40.patch), run `cargo test --workspace` and build the release binary.
2. Download both MIT exports and verify the published [SHA-256 checksums](../con_ron_whole_export/MIT_SHA256SUMS.txt), as specified in the README.
3. Run the standalone solution check and the challenge-versus-solution comparison, without sharding. Compare the outputs with the published receipts.

The README lists the prerequisites and complete invocation commands. The [whole-export report](../con_ron_whole_export/WHOLE_EXPORT_CON_RON_RECEIPTS.md) includes the path- and host-telemetry-redacted logs and input checksums. The [patch-validation report](../con_ron_whole_export/WORD40_PATCH_VALIDATION.md) describes the tests and remaining soundness limitation.

### Lean bridges

1. Use the pinned [Lean toolchain](../statement_fidelity_lean/lean-toolchain) and Mathlib revision in [lakefile.toml](../statement_fidelity_lean/lakefile.toml).
2. Retrieve and hash-check the upstream `Challenge.lean` and `comparator.json` at the exact revision in the README. Build the challenge and the independent targets first.
3. Replay both bridge modules and the semantic, non-vacuity and axiom-origin probes using the commands in README §3.2.

## Evidence and citation

- [29-theorem statement-fidelity gap matrix](../reports/STATEMENT_FIDELITY_29_THEOREM_GAP_MATRIX.md)
- [Sub-claim targets and hypothesis audit](../reports/SUBCLAIM_10_TARGET_AND_HYPOTHESIS_AUDIT.md)
- [Challenge dependency-cone and non-vacuity audit](../reports/CHALLENGE_CONE_AND_NONVACUITY_AUDIT.md)
- [Evidence archive checksums](../SHA256SUMS.txt)
- [License](../LICENSE) and [upstream attribution](../NOTICE)

Cite the [repository](https://github.com/ZimnyCreative/gln-verification-and-bridges) and exact commit used, alongside the upstream GLn and MIT artifacts when relevant.
