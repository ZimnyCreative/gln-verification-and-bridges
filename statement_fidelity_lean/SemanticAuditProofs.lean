import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Matrix.Basic
import Mathlib.FieldTheory.RatFunc.Basic

/-!
# Standalone Lean 4.34.1 Semantic Verification Checks on `Challenge.lean`
Every theorem in this file is kernel-checked by Lean v4.34.1 against the exact Mathlib v4.34.1
commit (`d13f23b723b8a846827a245b89c10fc7d3f11612`) pinned by `constantterm/gln`.
-/

namespace ForensicSemanticChecks

/-! ## 1. Exact Mathlib `_root_.RiemannHypothesis` Link (`Challenge.lean:37637`) -/
theorem mathlib_riemann_hypothesis_def_eq :
    _root_.RiemannHypothesis =
      (∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2) :=
  rfl

/-! ## 2. Exact `PCurvatureTheory.higher` Differential Identity (`Challenge.lean:35721-35727`) -/
section PCurvatureCheck
open Polynomial

noncomputable def higher {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 => q • (higher q A n).map derivative - ((n : R[X]) * derivative q) • higher q A n + higher q A n * A

def ZeroCurvature {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (higher q A p i j).coeff k

theorem higher_const_exp_test (c : ℤ) :
    ∀ n : ℕ, higher (1 : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => (C c : ℤ[X])) n =
      Matrix.of fun _ _ : Fin 1 => C ((c ^ n : ℤ))
  | 0 => by ext i j; fin_cases i; fin_cases j; simp [higher]
  | n + 1 => by
      have hderiv : ((Matrix.of fun _ _ : Fin 1 => C ((c ^ n : ℤ)) : Matrix (Fin 1) (Fin 1) ℤ[X]).map derivative) = 0 := by
        ext i j; fin_cases i; fin_cases j; simp only [Matrix.map_apply, Matrix.of_apply, derivative_C, Matrix.zero_apply]
      rw [higher, higher_const_exp_test c n, hderiv]
      ext i j; fin_cases i; fin_cases j
      simp [Matrix.mul_apply, pow_succ]

/-- Sanity test on `y' = c y` (`y = e^{cX}`): `ZeroCurvature 1 !![C c] p` holds for all large primes `p`
if and only if `c = 0` (the exact condition for `e^{cX}` to be algebraic over `ℚ[X]`). -/
theorem zeroCurvature_const_iff_zero (c : ℤ) :
    (∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ZeroCurvature (1 : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => C c) p) ↔ c = 0 := by
  constructor
  · rintro ⟨p₀, hp⟩
    by_contra hc
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max p₀ (c.natAbs + 2))
    have hzc := hp p (le_trans (le_max_left _ _) hp_ge) hp_prime 0 0 0
    rw [higher_const_exp_test] at hzc
    simp only [Matrix.of_apply, coeff_C_zero] at hzc
    have hdvd_pow : p ∣ c.natAbs ^ p := by
      rw [← Int.natAbs_pow]
      exact Int.natCast_dvd_natCast.1 (Int.dvd_natAbs.2 hzc)
    have hdvd : p ∣ c.natAbs := hp_prime.dvd_of_dvd_pow hdvd_pow
    have hle : p ≤ c.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hc)) hdvd
    omega
  · rintro rfl
    refine ⟨2, fun p _ hp i j k => ?_⟩
    fin_cases i; fin_cases j
    rw [higher_const_exp_test, zero_pow hp.ne_zero]
    simp

/-- Non-trivial algebraic solution test: `2 X y' = y` (`q = 2 X`, `A = !![1]`, solution `y = √(X + a)`,
algebraic of degree 2 over `ℚ[X]`): `ZeroCurvature (2 * X) !![1] p` holds for EVERY odd prime `p ≥ 3`! -/
theorem euler_half_power_recurrence :
    ∀ n : ℕ, higher (2 * X : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => (1 : ℤ[X])) n 0 0 =
      C ((∏ k ∈ Finset.range n, (1 - 2 * (k : ℤ)) : ℤ)) := by
  intro n
  induction n with
  | zero => simp [higher]
  | succ n ih =>
      have hmap : ((higher (2 * X : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => (1 : ℤ[X])) n).map derivative) 0 0 = 0 := by
        rw [Matrix.map_apply, ih, derivative_C]
      have hderiv : derivative (2 * X : ℤ[X]) = C 2 := by
        simp
      rw [higher]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hmap,
        Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
        mul_one, ih, hderiv, smul_eq_mul, mul_zero, zero_sub, Finset.prod_range_succ]
      rw [← C_eq_natCast, ← map_mul, ← map_mul, ← map_neg, ← map_add]
      congr 1
      ring

theorem euler_half_power_has_zero_p_curvature_all_odd_primes :
    ∀ p ≥ 3, p.Prime → ZeroCurvature (2 * X : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => (1 : ℤ[X])) p := by
  intro p hp3 hp i j m
  fin_cases i; fin_cases j
  change (p : ℤ) ∣ (higher (2 * X : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => (1 : ℤ[X])) p 0 0).coeff m
  rw [euler_half_power_recurrence]
  by_cases hm : m = 0
  · subst hm
    simp only [coeff_C_zero]
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
    let k₀ : ℕ := (p + 1) / 2
    have hk₀_lt : k₀ < p := by omega
    have hdvd_factor : (p : ℤ) ∣ (1 - 2 * (k₀ : ℤ)) := ⟨-1, by omega⟩
    exact dvd_trans hdvd_factor (Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hk₀_lt))
  · rw [coeff_C_of_ne_zero hm]
    exact dvd_zero _

end PCurvatureCheck

/-! ## 3. Scheme Hierarchy Check (`Challenge.lean:9620`, `26086`, `26524` — Re: Issue `#235`) -/
section SchemeHierarchy
open AlgebraicGeometry CategoryTheory

def IsSmoothProper_Challenge (d : ℕ) {X S : Scheme.{0}} (f : X ⟶ S) : Prop :=
  SmoothOfRelativeDimension d f ∧ IsProper f

def IsSeparatedOfFiniteType_Challenge {X S : Scheme.{0}} (f : X ⟶ S) : Prop :=
  IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f

theorem smoothProper_implies_separatedOfFiniteType {d : ℕ} {X S : Scheme.{0}} {f : X ⟶ S}
    (h : IsSmoothProper_Challenge d f) : IsSeparatedOfFiniteType_Challenge f := by
  have _ := h.1
  have _ := h.2
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end SchemeHierarchy

/-! ## 4. Issue `#234` Formal Proof: Why Unused `ZeroCountLeDegree` Was Vacuous & Why `ZeroCountLeDegreeOnZeros` Fixes It -/
section Issue234VacuityProof

theorem inL_neg_zero_divisor_forces_bounded_everywhere {Place Val : Type*} [CommGroupWithZero Val] [PartialOrder Val]
    (val : Place → Val) (unif : Place → Val) (D : Place → ℤ) (hD0 : ∀ V, D V = 0)
    (hInL : ∀ V, val V ≤ unif V ^ (-(-D V))) :
    ∀ V, val V ≤ 1 := by
  intro V
  simpa [hD0 V] using hInL V

theorem guarded_onZeros_allows_poles_outside_support {Place Val : Type*} [CommGroupWithZero Val] [PartialOrder Val]
    (val : Place → Val) (unif : Place → Val) :
    let D : Place → ℤ := fun _ => 0
    ∀ V, 0 < D V → val V ≤ unif V ^ (D V) := by
  intro D V hpos
  simp [D] at hpos

end Issue234VacuityProof

/-! ## 5. Issue `#238` Formal Proof: `HeightedPlaceSystem` `meet_neutral` Zero-Height Fibre Collapse (`Challenge.lean:28005`) -/
section Issue238HeightCheck

theorem zero_height_collapses_all_local_reduction_meets
    {Place Lat : Type*} [SemilatticeInf Lat] {Ht : Type*} [Zero Ht]
    (rk : Lat → ℝ) (ht : Lat → Ht) (meet : Place → ℝ → Lat → Lat → ℝ)
    (meet_neutral : ∀ (ω : Place) (Δ : ℝ) {X Y : Lat}, ht X = 0 → ht Y = 0 → meet ω Δ X Y = rk (X ⊓ Y))
    (h_zero_ht : ∀ X : Lat, ht X = 0) :
    ∀ (ω : Place) (Δ₁ Δ₂ : ℝ) (X Y : Lat), meet ω Δ₁ X Y = meet ω Δ₂ X Y ∧ meet ω Δ₁ X Y = rk (X ⊓ Y) := by
  intro ω Δ₁ Δ₂ X Y
  rw [meet_neutral ω Δ₁ (h_zero_ht X) (h_zero_ht Y), meet_neutral ω Δ₂ (h_zero_ht X) (h_zero_ht Y)]
  exact ⟨rfl, rfl⟩

end Issue238HeightCheck

end ForensicSemanticChecks
