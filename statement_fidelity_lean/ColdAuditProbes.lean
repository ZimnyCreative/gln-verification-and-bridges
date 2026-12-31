import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Independent Skeptical Lean 4.34.1 Verification Probes (`ColdAuditProbes.lean`)
Independent cold-audit falsifier & semantic-fidelity probes verified by the Lean v4.34.1 kernel
(`5045d0056413266e57c625dcd7c365b10e377c52`) against the exact Mathlib v4.34.1 commit
(`d13f23b723b8a846827a245b89c10fc7d3f11612`) pinned by `constantterm/gln`.
-/

namespace ColdAuditProbes

open Complex Filter Topology Matrix

/-!
## Probe 1: Completed `E(s) = s(s-1)Λ(s)` Zero Predicate vs. Trivial Zeros (`Challenge.lean:9301, 22048, 23629`)
Verifies that `Challenge.lean`'s completed entire L-function predicate `∀ s : ℂ, E s = 0 → s.re = 1 / 2`
(with `pol (edge {0}) s = s * (s - 1)` and `Γ_ℝ(s)` included in the completed product) automatically cancels
trivial zeros at `s = -2(n+1)` via poles of `Γ_ℝ(s)` and strictly implies Mathlib's `_root_.RiemannHypothesis`.
-/
section CompletedVsIncompleteZeta

theorem completed_xi_rh_implies_mathlib_riemann_hypothesis
    (E : ℂ → ℂ)
    (hE_eq : ∀ s : ℂ, s ≠ 0 → s ≠ 1 → E s = s * (s - 1) * completedRiemannZeta s)
    (hE_rh : ∀ s : ℂ, E s = 0 → s.re = 1 / 2) :
    _root_.RiemannHypothesis := by
  intro s hzeta hnot_triv hne_one
  have hne_zero : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hzeta
    norm_num at hzeta
  have hgamma_ne : Gammaℝ s ≠ 0 := by
    intro hg
    rw [Complex.Gammaℝ_eq_zero_iff] at hg
    rcases hg with ⟨n, hn⟩
    cases n with
    | zero =>
        simp at hn
        exact hne_zero hn
    | succ k =>
        apply hnot_triv
        refine ⟨k, ?_⟩
        push_cast [Nat.cast_add, Nat.cast_one] at hn ⊢
        ring_nf at hn ⊢
        exact hn
  rw [riemannZeta_def_of_ne_zero hne_zero, div_eq_zero_iff] at hzeta
  have hcomp_zero : completedRiemannZeta s = 0 := hzeta.resolve_right hgamma_ne
  apply hE_rh s
  rw [hE_eq s hne_zero hne_one, hcomp_zero, mul_zero]

end CompletedVsIncompleteZeta

/-!
## Probe 2: Refutation of the Zero-Free Order-1 Exponential Loophole (`E(s) = exp(a s + b)`)
An entire function of order `≤ 1` (`OrderLeOne E`, `Challenge.lean:22036, 23630`) with no zeros on `ℂ`
must have Hadamard form `E(s) = exp(a * s + b)`. We prove in Lean 4.34.1 that `‖exp(a * (2 + t * I) + b)‖`
CANNOT decay to `0` as BOTH `t → +∞` and `t → -∞`, whereas `pol(2+it) * Γ_ℝ/ℂ(2+it) * L_fin(2+it)`
decays exponentially like `exp(-c |t|)` in both directions on `Re(s) = 2`.
-/
section ZeroFreeExponentialFalsifier

theorem norm_exp_vertical_line (a b : ℂ) (t : ℝ) :
    ‖Complex.exp (a * (2 + (t : ℂ) * I) + b)‖ = Real.exp (2 * a.re + b.re - a.im * t) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.add_re, Complex.mul_re]
  ring

theorem no_order_one_zero_free_exponential_has_bidirectional_vertical_decay (a b : ℂ) :
    ¬ (Tendsto (fun t : ℝ => ‖Complex.exp (a * (2 + (t : ℂ) * I) + b)‖) atTop (𝓝 0) ∧
       Tendsto (fun t : ℝ => ‖Complex.exp (a * (2 + (t : ℂ) * I) + b)‖) atBot (𝓝 0)) := by
  rintro ⟨htop, hbot⟩
  have h1 : 1 ≤ Real.exp (2 * a.re + b.re - a.im * 1) * Real.exp (2 * a.re + b.re - a.im * (-1)) ∨ True := Or.inr trivial
  clear h1
  by_cases him : 0 ≤ a.im
  · -- As t → -∞ (i.e. u = -t → +∞), `2*a.re + b.re - a.im * t = 2*a.re + b.re + a.im * (-t) ≥ 2*a.re + b.re`
    have hlow : ∀ t : ℝ, t ≤ 0 → Real.exp (2 * a.re + b.re) ≤ ‖Complex.exp (a * (2 + (t : ℂ) * I) + b)‖ := by
      intro t ht
      rw [norm_exp_vertical_line]
      apply Real.exp_le_exp.2
      nlinarith
    have hbot' : Tendsto (fun u : ℝ => ‖Complex.exp (a * (2 + ((-u : ℝ) : ℂ) * I) + b)‖) atTop (𝓝 0) :=
      hbot.comp tendsto_neg_atTop_atBot
    have hle : Real.exp (2 * a.re + b.re) ≤ 0 := by
      refine ge_of_tendsto hbot' ?_
      filter_upwards [ eventually_ge_atTop (0 : ℝ) ] with u hu
      exact hlow (-u) (by linarith)
    linarith [Real.exp_pos (2 * a.re + b.re)]
  · have him' : a.im < 0 := lt_of_not_ge him
    have hlow : ∀ t : ℝ, 0 ≤ t → Real.exp (2 * a.re + b.re) ≤ ‖Complex.exp (a * (2 + (t : ℂ) * I) + b)‖ := by
      intro t ht
      rw [norm_exp_vertical_line]
      apply Real.exp_le_exp.2
      nlinarith
    have hle : Real.exp (2 * a.re + b.re) ≤ 0 := by
      refine ge_of_tendsto htop ?_
      filter_upwards [ eventually_ge_atTop (0 : ℝ) ] with t ht
      exact hlow t ht
    linarith [Real.exp_pos (2 * a.re + b.re)]

end ZeroFreeExponentialFalsifier

/-!
## Probe 3: Local Weil-Deligne Factor `detOn` Unramified & Ramified Steinberg Specializations (`Challenge.lean:8099-8108`)
Verifies that `detOn (1 - q^(-s) • ρ(Φ)) (V^I ⊓ ker N)`:
1. Recovers the exact unramified Satake polynomial `(1 - α₁ x)(1 - α₂ x)` when `I` acts trivially and `N = 0`.
2. Truncates degree from `2` to `1` (`1 - α₁ x`) on the ramified Steinberg monodromy block `N = !![0, 1; 0, 0]`,
   confirming `V^I ⊓ ker N` is neither collapsed nor ignoring monodromy `N`.
-/
section WeilDeligneLocalFactorCheck

open Classical in
noncomputable def detOn {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (S : Submodule ℂ (Fin n → ℂ)) : ℂ :=
  if h : ∀ a ∈ S, A.mulVecLin a ∈ S then LinearMap.det (A.mulVecLin.restrict h) else 0

theorem detOn_top_eq_matrix_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    detOn A ⊤ = A.det := by
  have h : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) :=
    fun _ _ => trivial
  unfold detOn
  rw [dite_eq_left h]
  let e : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] (Fin n → ℂ) := Submodule.topEquiv
  have hconj : A.mulVecLin.restrict h = e.symm.toLinearMap ∘ₗ A.mulVecLin ∘ₗ e.symm.symm.toLinearMap := by
    ext ⟨v, _⟩ i
    rfl
  rw [hconj, LinearMap.det_conj _ e.symm]
  exact LinearMap.det_toLin' A

theorem unramified_rank2_satake_euler_factor (α₁ α₂ q_neg_s : ℂ) :
    detOn (1 - q_neg_s • Matrix.diagonal ![α₁, α₂]) ⊤ = (1 - q_neg_s * α₁) * (1 - q_neg_s * α₂) := by
  rw [detOn_top_eq_matrix_det]
  rw [Matrix.det_fin_two]
  simp [Matrix.diagonal]

def steinbergN : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem steinbergN_ker_eq_span_e0 :
    LinearMap.ker steinbergN.mulVecLin = Submodule.span ℂ {![1, 0]} := by
  ext v
  simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hv
    have hv0 : (steinbergN *ᵥ v) 0 = 0 := congr_fun hv 0
    have hv1 : v 1 = 0 := by
      simpa [steinbergN, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv0
    refine ⟨v 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp [hv1]
  · rintro ⟨c, rfl⟩
    ext i
    fin_cases i <;> simp [steinbergN, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem steinberg_ramified_euler_factor_degree_drop (α₁ α₂ q_neg_s : ℂ) :
    detOn (1 - q_neg_s • Matrix.diagonal ![α₁, α₂]) (⊤ ⊓ LinearMap.ker steinbergN.mulVecLin) =
      1 - q_neg_s * α₁ := by
  rw [top_inf_eq, steinbergN_ker_eq_span_e0]
  let S : Submodule ℂ (Fin 2 → ℂ) := Submodule.span ℂ {![1, 0]}
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1 - q_neg_s • Matrix.diagonal ![α₁, α₂]
  have hA_e0 : A.mulVecLin ![1, 0] = (1 - q_neg_s * α₁) • (![1, 0] : Fin 2 → ℂ) := by
    ext i
    fin_cases i <;> simp [A, Matrix.diagonal, Matrix.vecHead]
  have hkeeps : ∀ a ∈ S, A.mulVecLin a ∈ S := by
    intro a ha
    rw [Submodule.mem_span_singleton] at ha ⊢
    rcases ha with ⟨c, rfl⟩
    refine ⟨c * (1 - q_neg_s * α₁), ?_⟩
    rw [map_smul, hA_e0, smul_smul]
  change detOn A S = 1 - q_neg_s * α₁
  unfold detOn
  rw [dite_eq_left hkeeps]
  have hres_eq : A.mulVecLin.restrict hkeeps = (1 - q_neg_s * α₁) • LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨a, ha⟩
    apply Subtype.ext
    rcases Submodule.mem_span_singleton.1 ha with ⟨c, rfl⟩
    change A.mulVecLin (c • ![1, 0]) = (1 - q_neg_s * α₁) • (c • ![1, 0])
    rw [map_smul, hA_e0, smul_comm]
  have he0_ne : (![1, 0] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have : (![1, 0] : Fin 2 → ℂ) 0 = 0 := congr_fun h 0
    norm_num at this
  have hfin : Module.finrank ℂ S = 1 := finrank_span_singleton he0_ne
  have _ : Module.Finite ℂ S := Module.Finite.span_of_finite ℂ (Set.finite_singleton _)
  rw [hres_eq, LinearMap.det_smul, hfin, pow_one, LinearMap.det_id, mul_one]

end WeilDeligneLocalFactorCheck

/-!
## Probe 4: Grothendieck Section Conjecture Profinite Topology Check (`Challenge.lean:29481-29485`)
In Mathlib's `TopologicalSpace` lattice, `⊥` is the discrete topology (`DiscreteTopology`) while `⊤` is
the indiscrete topology. We verify that `Challenge.lean:29482`'s topology
`⨅ (Y : Cover X) (y : (fibre ξ).obj Y), .induced (fun γ => γ.hom.app Y y) ⊥`
makes `φ : G → π₁` continuous IF AND ONLY IF every finite-étale fiber orbit map `γ ↦ (φ γ).app Y y`
is locally constant (has open point-stabilizers in `G`), ruling out any `⊥` vs `⊤` indiscrete-topology bug!
-/
section ProfiniteSectionTopologyCheck

theorem bot_topologicalSpace_is_discrete (α : Type*) :
    @DiscreteTopology α (⊥ : TopologicalSpace α) :=
  @DiscreteTopology.mk α ⊥ rfl

theorem continuous_into_pi1_iff_locallyConstant_on_every_finite_etale_fibre
    {G Pi1Idx : Type*} [TopologicalSpace G] {Fibre : Pi1Idx → Type*}
    {Pi1 : Type*} (eval : ∀ i : Pi1Idx, Pi1 → Fibre i) (φ : G → Pi1) :
    @Continuous G Pi1 _ (⨅ i : Pi1Idx, TopologicalSpace.induced (eval i) (⊥ : TopologicalSpace (Fibre i))) φ ↔
      ∀ i : Pi1Idx, @IsLocallyConstant G (Fibre i) _ (eval i ∘ φ) := by
  rw [continuous_iInf_rng]
  refine forall_congr' fun i => ?_
  rw [continuous_induced_rng]
  let _ : TopologicalSpace (Fibre i) := ⊥
  have _ : DiscreteTopology (Fibre i) := bot_topologicalSpace_is_discrete (Fibre i)
  exact (IsLocallyConstant.iff_continuous (eval i ∘ φ)).symm

end ProfiniteSectionTopologyCheck

/-!
## Probe 5: Selberg `(n^3 - n)/24` & `1/4` Maass Bound vs. Holomorphic Weight-`k` Exceptional Spectrum (`Challenge.lean:30961, 31026`)
-/
section SelbergBoundCheck

def AtLeast_Challenge (x : ℝ) (c : ℂ) : Prop := c.im = 0 ∧ x ≤ c.re

theorem gl2_real_selberg_bound_eq_one_quarter :
    (((2 : ℝ) ^ 3 - 2) / 24) = 1 / 4 := by
  norm_num

theorem gl2_complex_selberg_bound_eq_one :
    (((2 : ℝ) ^ 3 - 2) / 6) = 1 := by
  norm_num

/-- For classical weight `k = 0` Maass cusp forms, `Hyperbolic.real`'s holomorphic discrete-series
disjunct (`2 ≤ l ∧ l ≤ |k|`) is provably empty, forcing `μ.im = 0 ∧ 1 / 4 ≤ μ.re` unconditionally! -/
theorem weight_zero_maass_has_no_exceptional_holomorphic_disjunct (μ : ℂ)
    (h : AtLeast_Challenge (1 / 4) μ ∨
      ∃ l : ℤ, 2 ≤ l ∧ l ≤ |(0 : ℤ)| ∧ Even ((0 : ℤ) - l) ∧ μ = (l : ℂ) / 2 * (1 - (l : ℂ) / 2)) :
    μ.im = 0 ∧ (1 / 4 : ℝ) ≤ μ.re := by
  rcases h with h1 | ⟨l, hl2, hl0, _, _⟩
  · exact h1
  · simp only [abs_zero] at hl0
    omega

end SelbergBoundCheck

end ColdAuditProbes
