# Scope clarifications — 2027-01-02

- The original release records MIT's six successful checks plus two separate Zimny Creative whole-export checks with Word40 v1. The latter are empirical receipts, not stock con-ron passes or a proof of absolute soundness.
- Bridge counts: the original release contains 82 bridges (27/29 statements partially bridged; 2/29 interpretation gaps). [v1.1.0](https://github.com/ZimnyCreative/gln-verification-and-bridges/releases/tag/v1.1.0) reports 113 cumulative bridges and isolations (82 + 20 + 11), with 29/29 partially bridged and 0/29 fully bridged. No full classical equivalence is claimed.
- P1's smooth Selberg quarter bound assumes upstream `SolType_03_ramanujan_selberg` and a nonzero smooth cusp form. No extra Weyl/PDE assumption is required for the smooth case; the weight-zero L² result does require the stated Weyl/elliptic interface.
- P2's RH and purity conclusions are conditional on the stated upstream hypotheses; they are not standalone proofs. The purity result retains its specified origin and geometric hypotheses.
- The v1.1.0 mechanically extracted refinement evidence concerns Word40 v2. O5 (the whole-export replay using v2) remains open; earlier whole-export receipts use v1. The stock leanchecker receipts are module-local; the full P0 barrel run ended with SIGKILL, while constituent runs and the Lean build reportedly passed. The Rust logs record 268 passing tests and one ignored doctest per profile.

Original versioned archives, tags and proof receipts are unchanged. These are documentation clarifications, not new proof executions.
