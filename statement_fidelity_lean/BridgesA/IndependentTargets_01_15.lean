import Mathlib

/-!
# Independent Classical Mathematical Targets for `constantterm/gln` Theorems `#1`–`#15`
**Zero imports from `Challenge` or `gln_repo`.** Every definition and theorem target in this file
uses strictly stock Mathlib `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`).
-/

set_option autoImplicit false

namespace BridgesA.IndependentTargets

open NumberField IsDedekindDomain Polynomial Matrix Filter Topology MeasureTheory
open UpperHalfPlane CongruenceSubgroup Laplacian AlgebraicGeometry
open scoped ComplexConjugate MatrixGroups ContDiff Pointwise

/-! ## Theorem #1: Frobenius Existence & `PadicAlgCl ℓ ≃+* ℂ` -/

/-- Classical existence of a prime lying over `v` and an arithmetic Frobenius element in its
decomposition group for every Galois extension of number fields. -/
def Target01_FrobeniusExistsAtEveryPlace : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
    (v : HeightOneSpectrum (𝓞 F)),
    ∃ (P : Ideal (𝓞 L)), P.IsPrime ∧ P.LiesOver v.asIdeal ∧
      ∃ σ : MulAction.stabilizer (L ≃ₐ[F] L) P,
        ∀ x : 𝓞 L, (σ : L ≃ₐ[F] L) • x - x ^ Ideal.absNorm v.asIdeal ∈ P

/-- Existence of a field isomorphism `PadicAlgCl ℓ ≃+* ℂ` for every prime `ℓ`. -/
def Target01_PadicAlgClIsoComplex : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], Nonempty (PadicAlgCl ℓ ≃+* ℂ)

/-! ## Theorem #2: Unitary Irreducible Cover Representation Schema -/

/-- Irreducibility of a continuous unitary representation `G →ₜ* U(n)` on `ℂⁿ`. -/
def Target02_IsIrreducibleUnitary {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}
    (ρ : G →ₜ* Matrix.unitaryGroup (Fin n) ℂ) : Prop :=
  ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤

/-! ## Theorem #3: Classical Selberg `1/4` Conjecture on `Γ₀(N) \ ℍ` -/

/-- Pure stock-Mathlib definition of a classical weight-0 Maass cusp form on `Γ₀(N) \ ℍ` with
nebentypus `χ : DirichletCharacter ℂ N` and hyperbolic Laplacian eigenvalue `μ : ℂ`. -/
structure Target03_WeightZeroMaassCuspForm (N : ℕ) (χ : DirichletCharacter ℂ N) (μ : ℂ)
    (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = μ * f z
  modular : ∀ γ ∈ CongruenceSubgroup.Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth : ∀ γ : SL(2, ℤ), ∃ m : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ m
  cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

/-- Classical Selberg `1/4` conjecture for all congruence subgroups `Γ₀(N)` (`N > 0`) and all
Dirichlet nebentypus characters `χ`: every non-zero weight-0 Maass cusp form has real hyperbolic
Laplacian eigenvalue `μ ≥ 1/4`. -/
def Target03_ClassicalSelbergOneQuarter : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ),
    Target03_WeightZeroMaassCuspForm N χ μ f → f ≠ 0 → μ.im = 0 ∧ (1 / 4 : ℝ) ≤ μ.re

/-! ## Theorem #4: Classical Riemann Hypothesis (Both Standard & Critical-Strip Forms) -/

/-- Authoritative classical Riemann Hypothesis: every zero of `riemannZeta` other than the trivial
zeros `s = -2(n+1)` and `s = 1` lies on `Re(s) = 1/2`. -/
def Target04_ClassicalRiemannHypothesis : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2

/-- Critical-strip formulation of the classical Riemann Hypothesis: every zero of `riemannZeta` in
the open strip `0 < Re(s) < 1` lies on `Re(s) = 1/2`. -/
def Target04_CriticalStripRiemannHypothesis : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2

theorem target04_classical_implies_criticalStrip :
    Target04_ClassicalRiemannHypothesis → Target04_CriticalStripRiemannHypothesis := by
  intro hRH s hpos hlt hzero
  apply hRH s hzero
  · rintro ⟨n, rfl⟩
    have hre : ((-2 * ((n : ℂ) + 1) : ℂ)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · rintro rfl
    simp at hlt

/-! ## Theorem #5: Artin Representation Invariants & Irreducibility -/

/-- Invariant subspace `V^G` of a complex matrix representation `r : G →* GL(n, ℂ)`. -/
def Target05_Invariants {G : Type} [Group G] {n : ℕ} (r : G →* GL (Fin n) ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  ⨅ g, LinearMap.ker ((r g).val - 1).mulVecLin

/-- Irreducibility of a complex Galois representation `r : Gal(F̄/F) →* GL(n, ℂ)`. -/
def Target05_IrreducibleComplexRep {F : Type} [Field F] {n : ℕ}
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin n) ℂ) : Prop :=
  0 < n ∧ ∀ V : Submodule ℂ (Fin n → ℂ),
    (∀ g, ∀ v ∈ V, (r g).val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤

/-- Pure stock-Mathlib Artin Euler factor `det(1 - x · r(σ) | V^{I_P})` at a Frobenius element. -/
noncomputable def Target05_ArtinEulerFactor {F L : Type} [Field F] [NumberField F]
    [Field L] [Algebra F L] {n : ℕ}
    (P : Ideal (𝓞 L)) (σ : MulAction.stabilizer (L ≃ₐ[F] L) P)
    (r : (L ≃ₐ[F] L) →* GL (Fin n) ℂ) (x : ℂ) : ℂ :=
  let rep : Representation ℂ (L ≃ₐ[F] L) (Fin n → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin n) (Fin n) ℂ ≃ₐ[ℂ] _).toMonoidHom.comp
      ((Units.coeHom _).comp r)
  LinearMap.det (1 - x • Representation.toInvariants
    (rep.comp (MulAction.stabilizer (L ≃ₐ[F] L) P).subtype)
    (P.inertia (MulAction.stabilizer (L ≃ₐ[F] L) P)) σ)

/-! ## Theorem #6: Hasse-Weil Continuation, Functional Equation, True Bad-Prime Factors, GRH & Tate Pole Order -/

/-- Inertia-fixed subspace `V^I` of a matrix representation `ρ : G →* GL(r, L)`. -/
def Target06_FixedVectors {G L : Type} [Group G] [Field L] {r : ℕ}
    (ρ : G →* GL (Fin r) L) (I : Subgroup G) : Submodule L (Fin r → L) where
  carrier := {v | ∀ τ ∈ I, (ρ τ).val *ᵥ v = v}
  zero_mem' _ _ := mulVec_zero _
  add_mem' h k τ mem := by rw [mulVec_add, h τ mem, k τ mem]
  smul_mem' c _ h τ mem := by rw [mulVec_smul, h τ mem]

/-- Characteristic polynomial of `M` restricted to an `M`-invariant subspace `U`. -/
def Target06_HasCharpolyOn {L : Type} [Field L] {r : ℕ} (M : Matrix (Fin r) (Fin r) L)
    (U : Submodule L (Fin r → L)) (Q : L[X]) : Prop :=
  ∃ keeps : ∀ v ∈ U, M.mulVecLin v ∈ U, (M.mulVecLin.restrict keeps).charpoly = Q

/-- Full classical Hasse-Weil analytic continuation, functional equation, exact inertia-invariant
local Euler factors at all primes `𝔭 ∤ ℓ`, Generalized Riemann Hypothesis (`ξ s = 0 → s.re = 1/2`),
and Tate pole-order formula for every pure continuous `ℓ`-adic Galois representation over every
number field `F` — stated in 100% pure stock Mathlib `v4.34.1`. -/
def Target06_HasseWeilWithTrueFactors : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (w r : ℕ)
    (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin r) (PadicAlgCl ℓ))
    (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    Continuous ρ →
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F), ρ σ = 1) ∧
      ∀ σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) →
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) →
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2)) →
    ∃ (Q : HeightOneSpectrum (𝓞 F) → (PadicAlgCl ℓ)[X]) (β : Multiset ℂ) (μ : Multiset ℕ)
      (N m : ℕ) (ε : ℂ) (ξ : ℂ → ℂ),
      (∀ (𝔭 : HeightOneSpectrum (𝓞 F)) (𝔓 : Ideal (𝓞 (AlgebraicClosure F)))
        (σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)),
        𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        Target06_HasCharpolyOn (ρ σ⁻¹).val
          (Target06_FixedVectors ρ (𝔓.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)))
          (Q 𝔭)) ∧
      (β.card ≤ r * Module.finrank ℚ F ∧ ∀ α ∈ β, ‖α‖ ≤ 1) ∧
      (μ.card = r * Module.finrank ℚ F ∧ ∀ k ∈ μ, k ≤ w + 2 ∧ k % 2 = w % 2) ∧ 0 < N ∧ ‖ε‖ = 1 ∧
      Differentiable ℂ ξ ∧
      (∀ s : ℂ, 1 < s.re → ∃ L : ℂ, HasProd
        (fun 𝔭 : {𝔭 : HeightOneSpectrum (𝓞 F) // (ℓ : 𝓞 F) ∉ 𝔭.asIdeal} =>
          (((Q 𝔭.1).map ι).roots.map fun α =>
            (1 - α * (Ideal.absNorm 𝔭.1.asIdeal : ℂ) ^ (-((w : ℂ) / 2) - s))⁻¹).prod) L ∧
        ξ s = (s * (s - 1)) ^ m * (N : ℂ) ^ (s / 2) *
          (μ.map fun k : ℕ => Complex.Gammaℝ (s + (k : ℂ) / 2)).prod *
          (β.map fun α => (1 - α * (ℓ : ℂ) ^ (-s))⁻¹).prod * L) ∧
      (∀ s : ℂ, ξ s = ε * conj (ξ (1 - conj s))) ∧
      (∀ s : ℂ, ξ s = 0 → s.re = 1 / 2) ∧
      (Odd w → m = 0) ∧
      ∀ (k n : ℕ) (W : ℕ → Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ)),
        w = 2 * k → W 0 = ⊥ → W n = ⊤ →
        (∀ i < n, Minimal (fun U => W i < U ∧ ∀ σ, ∀ v ∈ U, (ρ σ).val *ᵥ v ∈ U) (W (i + 1))) →
        m = Set.ncard {i | i < n ∧ ∀ σ, ∀ v ∈ W (i + 1), (ρ σ).val *ᵥ v -
          algebraMap ℤ_[ℓ] (PadicAlgCl ℓ)
            (cyclotomicCharacter (AlgebraicClosure F) ℓ σ.toRingEquiv) ^ (-(k : ℤ)) • v ∈ W i}

/-! ## Theorem #7: Classical Maass `λ = 1/4` Hecke Eigenvalue Algebraicity -/

/-- Pure stock-Mathlib definition of a classical bounded Maass cusp form on `Γ₀(N)` with nebentypus
`χ` and hyperbolic Laplacian eigenvalue `1/4`. -/
structure Target07_QuarterMaassForm (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ ∞ (f ∘ ofComplex) {z | 0 < z.im}
  automorphic : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1 : ℤ) * f z
  bounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C
  cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0
  eigenvalue : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = f z / 4

/-- Classical `n`-th Hecke operator `T_n` on Maass forms of level `N` and nebentypus `χ`. -/
noncomputable def Target07_MaassHecke {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ)
    (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
    ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))

/-- Classical Maass `λ = 1/4` Hecke eigenvalue algebraicity conjecture: every simultaneous Hecke
eigenform on `Γ₀(N)` with eigenvalue `1/4` has algebraic Hecke eigenvalues `a_n ∈ ℚ̄`. -/
def Target07_MaassQuarterEigenvaluesAlgebraic : Prop :=
  ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ), 0 < N →
    Target07_QuarterMaassForm N χ f → f ≠ 0 →
    (∀ n, 0 < n → Target07_MaassHecke χ n f = a n • f) →
    ∀ n, 0 < n → IsAlgebraic ℚ (a n)

/-- Pure stock-Mathlib predicate for an irreducible 2-dimensional complex Artin representation. -/
def Target07_IsIrreducible2DArtinRep {F : Type} [Field F]
    (r : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →ₜ* GL (Fin 2) ℂ) : Prop :=
  (Set.range r).Finite ∧
    ∀ V : Submodule ℂ (Fin 2 → ℂ), (∀ g, ∀ x ∈ V, (r g).1.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤

/-! ## Theorem #8–#10: Stock-Mathlib Domain Predicates -/

/-- Pure stock-Mathlib finite-extension unitary Galois representation data. -/
structure Target08_FiniteGaloisUnitaryRep (K : Type) [Field K] [NumberField K] : Type 1 where
  N : Type
  [field : Field N]
  [numberField : NumberField N]
  [algebra : Algebra K N]
  [galois : IsGalois K N]
  d : ℕ
  ρ : (N ≃ₐ[K] N) →* Matrix.unitaryGroup (Fin d) ℂ

/-- Pure stock-Mathlib continuous finitely-ramified `ℓ`-adic Galois representation condition. -/
def Target10_ContinuousFinitelyRamified {F : Type} [Field F] [NumberField F] {ℓ r : ℕ}
    [Fact ℓ.Prime]
    (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop :=
  Continuous ρ ∧
    {𝔭 : Ideal (𝓞 F) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ g ∈ 𝔓.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F), ρ g ≠ 1}.Finite

/-! ## Theorem #11: Serre's Generalized Sato-Tate Conjecture (100% Pure Stock Mathlib) -/

def Target11_Coordinates {n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (t : ℂ) : Option (n × n) → ℂ
  | some (i, j) => M i j
  | none => t

def Target11_IsMaximalCompact {n : Type} [Fintype n] [DecidableEq n]
    (G : Set (GL n ℂ)) (K : Subgroup (GL n ℂ)) : Prop :=
  Maximal (fun C : Subgroup (GL n ℂ) => (C : Set (GL n ℂ)) ⊆ G ∧ IsCompact (C : Set (GL n ℂ))) K

def Target11_IsUnitaryPart {n : Type} [Fintype n] [DecidableEq n]
    (M s : Matrix n n ℂ) : Prop :=
  ∀ (α : ℂ) (k : ℕ) (v : n → ℂ), (M - α • 1) ^ k *ᵥ v = 0 → s *ᵥ v = (α / ‖α‖) • v

def Target11_PrimesUpTo (F : Type) [Field F] [NumberField F] (X : ℕ) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {𝔭 | Ideal.absNorm 𝔭.asIdeal ≤ X}

noncomputable def Target11_HasNaturalMean {F : Type} [Field F] [NumberField F]
    (a : HeightOneSpectrum (𝓞 F) → ℂ) (m : ℂ) : Prop :=
  Tendsto (fun X => (∑ᶠ 𝔭 ∈ Target11_PrimesUpTo F X, a 𝔭) /
    (Target11_PrimesUpTo F X).ncard) atTop (𝓝 m)

def Target11_IsEquidistributed {F : Type} [Field F] [NumberField F]
    {K : Type} [Group K] [TopologicalSpace K] (x : HeightOneSpectrum (𝓞 F) → K) : Prop :=
  letI := borel K
  ∃ μ : Measure K, μ.IsHaarMeasure ∧ IsProbabilityMeasure μ ∧ ∀ f : K → ℂ, Continuous f →
    (∀ g k, f (g * k * g⁻¹) = f k) → Target11_HasNaturalMean (fun 𝔭 => f (x 𝔭)) (∫ k, f k ∂μ)

def Target11_IsFrobenius {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    (𝔭 : HeightOneSpectrum (𝓞 F)) (φ : Ω ≃ₐ[F] Ω) : Prop :=
  ∃ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭.asIdeal ∧
    ∀ x : 𝓞 Ω, φ⁻¹ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓

def Target11_IsUnramified {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {ℓ r : ℕ} [Fact ℓ.Prime]
    (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin r) (PadicAlgCl ℓ)) (𝔭 : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∀ 𝔓 : Ideal (𝓞 Ω), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
    ∀ σ ∈ 𝔓.inertia (Ω ≃ₐ[F] Ω), ρ σ = 1

/-- Zariski closure of the image of `ρ` twisted to determinant/cyclotomic triviality (`G^1`). -/
def Target11_AlgebraicGroup {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ)
    (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin r) (PadicAlgCl ℓ)) : Set (GL (Fin r) ℂ) :=
  {g | ∀ f : MvPolynomial (Option (Fin r × Fin r)) ℂ,
    (∀ σ, f.eval (Target11_Coordinates ((ρ σ).val.map ι)
      (ι (algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) (cyclotomicCharacter Ω ℓ σ.toRingEquiv)))) = 0) →
    f.eval (Target11_Coordinates g.val 1) = 0}

def Target11_Represents {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ)
    (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin r) (PadicAlgCl ℓ))
    (φ : Ω ≃ₐ[F] Ω) (k : GL (Fin r) ℂ) : Prop :=
  ∃ g ∈ Target11_AlgebraicGroup ι ρ, Target11_IsUnitaryPart ((ρ φ).val.map ι) (g * k * g⁻¹).val

def Target11_AreFrobeniusClasses {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ)
    (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin r) (PadicAlgCl ℓ))
    {K : Subgroup (GL (Fin r) ℂ)} (x : HeightOneSpectrum (𝓞 F) → K) : Prop :=
  ∀ 𝔭, (ℓ : 𝓞 F) ∉ 𝔭.asIdeal → Target11_IsUnramified ρ 𝔭 → ∀ φ, Target11_IsFrobenius 𝔭 φ →
    ∀ k : K, Target11_Represents ι ρ φ k ↔ IsConj (x 𝔭) k

/-- Authoritative Serre Generalized Sato-Tate Law for an `ℓ`-adic Galois representation `ρ`
along an embedding `ι : PadicAlgCl ℓ →+* ℂ`, in 100% pure stock Mathlib `v4.34.1`. -/
structure Target11_SatoTateLaw {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {ℓ r : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ →+* ℂ)
    (ρ : (Ω ≃ₐ[F] Ω) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop where
  exists_group : ∃ K, Target11_IsMaximalCompact (Target11_AlgebraicGroup ι ρ) K
  conjugate : ∀ K K', Target11_IsMaximalCompact (Target11_AlgebraicGroup ι ρ) K →
    Target11_IsMaximalCompact (Target11_AlgebraicGroup ι ρ) K' →
    ∃ g ∈ Target11_AlgebraicGroup ι ρ, ∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ K'
  equidistributed : ∀ K, Target11_IsMaximalCompact (Target11_AlgebraicGroup ι ρ) K →
    ∃ x : HeightOneSpectrum (𝓞 F) → K,
      Target11_AreFrobeniusClasses ι ρ x ∧ Target11_IsEquidistributed x

/-! ## Theorem #12 & #13: Conjugacy, Pure Semisimple Arithmetic Hypotheses, & Pure-Mathlib Sato-Tate -/

/-- Pure stock-Mathlib conjugacy equivalence of `ℓ`-adic Galois representations. -/
def Target12_AreConjugate {G L : Type} [Group G] [Field L] {r : ℕ}
    (ρ ρ' : G →* GL (Fin r) L) : Prop :=
  ∃ T : GL (Fin r) L, ∀ g, ρ' g = T * ρ g * T⁻¹

/-- Pure stock-Mathlib hypotheses of `GlobalDeRham.ArithmeticRepresentationsAreDeRham`:
continuous, unramified outside finite `S`, integral Frobenius characteristic polynomials in `E[X]`,
pure of weight `w`, and semisimple. -/
structure Target13_PureSemisimpleArithmeticRep (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime] (j : E →+* PadicAlgCl ℓ) (w r : ℕ)
    (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin r) (PadicAlgCl ℓ)) : Prop where
  continuous : Continuous ρ
  exists_finite_bad : ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (P : HeightOneSpectrum (𝓞 F) → E[X]),
    (∀ 𝔭 ∉ S, ∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure F)), 𝔓.IsMaximal → 𝔓.LiesOver 𝔭.asIdeal →
      (∀ σ ∈ 𝔓.inertia (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F), ρ σ = 1) ∧
      ∀ σ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F),
        (∀ x : 𝓞 (AlgebraicClosure F), σ • x - x ^ Ideal.absNorm 𝔭.asIdeal ∈ 𝔓) →
        (ρ σ⁻¹).val.charpoly = (P 𝔭).map j) ∧
    (∀ 𝔭 ∉ S, ∀ n, IsIntegral ℤ ((P 𝔭).coeff n)) ∧
    (∀ 𝔭 ∉ S, ∀ e : E →+* ℂ, ∀ α ∈ ((P 𝔭).map e).roots,
      ‖α‖ = (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ ((w : ℝ) / 2))
  semisimple : ∀ W : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
    (∀ σ, ∀ v ∈ W, (ρ σ).val *ᵥ v ∈ W) →
    ∃ W' : Submodule (PadicAlgCl ℓ) (Fin r → PadicAlgCl ℓ),
      (∀ σ, ∀ v ∈ W', (ρ σ).val *ᵥ v ∈ W') ∧ IsCompl W W'

/-- 100% pure stock-Mathlib Generalized Sato-Tate theorem for all pure semisimple integral-Frobenius
`ℓ`-adic Galois representations (deduced jointly from Theorems `#1 + #11 + #13` with ZERO custom
definitions in either hypotheses or conclusion!). -/
def Target11_13_PureArithmeticSatoTate : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] (ℓ : ℕ) [Fact ℓ.Prime]
    (j : E →+* PadicAlgCl ℓ) (ι : PadicAlgCl ℓ →+* ℂ) (w r : ℕ)
    (ρ : (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) →* GL (Fin r) (PadicAlgCl ℓ)),
    Target13_PureSemisimpleArithmeticRep F E ℓ j w r ρ →
    Target11_SatoTateLaw ι ρ

/-! ## Theorem #14: Smooth Proper Morphisms & Deligne Weight-Monodromy Filtration -/

/-- Pure stock-Mathlib smooth proper morphism of relative dimension `d` in `Scheme.{0}`. -/
def Target14_SmoothProperMorphism (d : ℕ) {X S : Scheme.{0}} (f : X ⟶ S) : Prop :=
  SmoothOfRelativeDimension d f ∧ IsProper f

/-- Pure stock-Mathlib weight-`k` generalized eigenspace of Frobenius `Φ` for residue norm `q`. -/
noncomputable def Target14_WeightSpace {L : Type} [Field L] [CharZero L] {r : ℕ}
    (Φ : Matrix (Fin r) (Fin r) L) (q : ℕ) (k : ℤ) : Submodule L (Fin r → L) :=
  ⨆ (α : L) (_ : IsIntegral ℤ α ∧ ∀ z ∈ (minpoly ℚ α).aroots ℂ, ‖z‖ = (q : ℝ) ^ ((k : ℝ) / 2)),
    Module.End.maxGenEigenspace Φ.mulVecLin α

/-- Pure stock-Mathlib Deligne weight-monodromy Hard Lefschetz condition on `(Φ, N, q)` of weight `w`. -/
def Target14_MonodromyPurity {L : Type} [Field L] [CharZero L] {r : ℕ}
    (Φ N : Matrix (Fin r) (Fin r) L) (q : ℕ) (w : ℤ) : Prop :=
  let V (i : ℤ) := Target14_WeightSpace Φ q (w + i)
  ⨆ i, V i = ⊤ ∧ ∀ i : ℕ, Set.BijOn (N ^ i).mulVec (V i) (V (-i))

/-! ## Theorem #15: Classical Fontaine-Mazur Weight-Zero Finiteness Conjecture (100% Pure Stock Mathlib) -/

/-- Authoritative Fontaine-Mazur Weight-Zero (Potentially Unramified) Finiteness Conjecture:
every continuous `ℓ`-adic Galois representation of a number field `K` that is unramified outside
finitely many primes and has finite inertia image at all primes above `ℓ` has finite global image.
Stated in 100% pure stock Mathlib `v4.34.1`. -/
def Target15_FontaineMazurWeightZeroFiniteImage : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K), ρ σ ≠ 1}.Finite →
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal →
      (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
      (ρ '' 𝔓.inertia (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)).Finite) →
    (Set.range ρ).Finite

end BridgesA.IndependentTargets
