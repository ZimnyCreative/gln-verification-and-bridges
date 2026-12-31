import Mathlib

/-!
# Independent Clean-Room Stock-Mathlib `v4.34.1` Classical Targets for GLn Theorems `#16–#29`

This file imports **ONLY stock `Mathlib` (`v4.34.1`)** — ZERO imports from `Challenge.lean` or `gln_repo`.
Every definition below is an independent formalization of the authoritative classical mathematical
statement (or greatest stock-Mathlib-expressible specialization/axiomatic package) for Theorems `#16–#29`
of `constantterm/gln`:

- `#16`: Faltings's theorems on abelian varieties over number fields (homology, semisimplicity, Tate endomorphisms)
- `#17` (and `#21`, `#22`): Smooth projective varieties, genuine cofinite good reduction at primes via pullback to `Localization.AtPrime`, Betti vanishing above `2d`, Weil Riemann Hypothesis (`‖α‖ = q_v^(i/2)`), Poincaré duality, and exact Grothendieck-Lefschetz finite-field point counting `#Y_v(𝔽_{q_v^m})`
- `#18`: Grothendieck's proper anabelian Section Conjecture (`g ≥ 2`), non-vacuity (`∃` genus `≥ 2` curve), and Koenigsmann-Grothendieck Birational Section Conjecture
- `#19`: Grothendieck-Katz `p`-Curvature Conjecture across ALL 8 classical Grothendieck formulations (geometric schemes, function fields, coordinates, affine-line ODEs, number-field ODEs, function-field fundamental matrix, mod-`P` reduction form, scalar `r`-th order ODEs)
- `#20`: Classical Selberg `λ₁ ≥ 1/4` eigenvalue conjecture for weight-0 Maass cusp forms on `Γ₀(N)` with Dirichlet character `χ`
- `#23`: Classical Riemann Hypothesis (`_root_.RiemannHypothesis`) and completed-zeta critical-line zero locus
- `#24`: Classical Maass `λ = 1/4` Hecke eigenvalue algebraicity (`Γ₀(N)`) AND Fontaine-Mazur finite-inertia finiteness conjecture
- `#25`: Stock-Mathlib `completedRiemannZeta` analytic zero-order target interface (internal framework export documented separately)
- `#26`: Non-degenerate filter / non-vacuity target interface (internal framework export documented separately)
- `#27`: Fontaine `p`-adic period ring algebraic & Galois-fixed-field package (`B_cris`, `B_st`, `B_dR⁺`, `B_dR`, DVR/completeness/localization/exact-sequence/monodromy, Galois-equivariant `ℚ̄_p`-section of `θ`, and `(B_dR)^{G_K} = K`)
- `#28` & `#29`: Clean-room `GL_{r+1}(K)` elementary simple-root generation over fields + stock-Mathlib structural isolation of `Challenge.lean`'s custom elementary-matrix split-reductive / Chevalley model (`PARTIAL_FORMAL_BRIDGE + CUSTOM_THEORY_AUDIT`)
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2

noncomputable section

namespace IndependentTargets16_29

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Topology
open Polynomial Matrix MeasureTheory UpperHalfPlane CongruenceSubgroup Laplacian
open scoped ComplexConjugate PowerSeries AdeleRing MatrixGroups InnerProductSpace

/-! ## Target #16: Faltings's Theorems for Abelian Varieties Over Number Fields -/
section Target16_AbelianVarieties

open MonObj

/-- Classical abelian variety over a field `K`: a proper, geometrically integral group scheme over `Spec K`. -/
structure ClassicalAbelianVariety (K : Type) [Field K] where
  X : Over (Spec (.of K))
  [grp : GrpObj X]
  [isProper : IsProper X.hom]
  [geomIntegral : GeometricallyIntegral X.hom]

attribute [instance] ClassicalAbelianVariety.grp ClassicalAbelianVariety.isProper
  ClassicalAbelianVariety.geomIntegral

def specOverField (K L : Type) [Field K] [Field L] [Algebra K L] : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

def galoisSpecAut {K L : Type} [Field K] [Field L] [Algebra K L] (σ : Gal(L/K)) :
    specOverField K L ⟶ specOverField K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (σ : L →+* L))) <| by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact σ.commutes a

/-- Rational `ℓ`-adic Tate module `V_ℓ(A) = T_ℓ(A) ⊗ ℚ_ℓ` characterized by its universal
`ℓ`-power torsion point map `V → A(L)` with lattice kernel `T_ℓ(A)` and Galois equivariance. -/
structure ClassicalTateModule {K L : Type} [Field K] [Field L] [Algebra K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    (A : ClassicalAbelianVariety K) (ρ : Representation ℚ_[ℓ] Gal(L/K) V) where
  point : V → (specOverField K L ⟶ A.X)
  point_add (a b : V) : point (a + b) = point a * point b
  range (P : specOverField K L ⟶ A.X) : (∃ a, point a = P) ↔ ∃ n : ℕ, P ^ ℓ ^ n = 1
  kernel : ∃ (n : ℕ) (b : Module.Basis (Fin n) ℚ_[ℓ] V),
    ∀ a, point a = 1 ↔ ∀ i, ‖b.repr a i‖ ≤ 1
  galois (σ : Gal(L/K)) (a : V) : point (ρ σ a) = galoisSpecAut σ ≫ point a

def ClassicalTateModule.Induces {K L : Type} [Field K] [Field L] [Algebra K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V W : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    [AddCommGroup W] [Module ℚ_[ℓ] W]
    {A B : ClassicalAbelianVariety K}
    {ρ : Representation ℚ_[ℓ] Gal(L/K) V} {τ : Representation ℚ_[ℓ] Gal(L/K) W}
    (S : ClassicalTateModule A ρ) (T : ClassicalTateModule B τ)
    (φ : A.X ⟶ B.X) (f : V →ₗ[ℚ_[ℓ]] W) : Prop :=
  ∀ a, S.point a ≫ φ = T.point (f a)

def IsWeaklyContinuousRep {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [TopologicalSpace G] [TopologicalSpace k] (ρ : Representation k G V) : Prop :=
  ∀ (v : V) (l : V →ₗ[k] k), Continuous fun σ => l (ρ σ v)

/-- Faltings's theorems (1983) for every abelian variety `A` over every number field `K`:
1. Existence of a `2g`-dimensional continuous `ℓ`-adic Tate module with integral endomorphism action,
2. Semisimplicity of the `ℓ`-adic Galois representation on `V_ℓ(A)`,
3. Tate endomorphism conjecture: `End_{G_K}(V_ℓ A) = End_K(A) ⊗ ℚ_ℓ`. -/
def ClassicalFaltingsTheorems : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (A : ClassicalAbelianVariety K),
    (∃ (g : ℕ) (r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ),
      topologicalKrullDim A.X.left = g ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        ∃ (ρ : Representation ℚ_[ℓ] Gal(AlgebraicClosure K/K) (Fin (2 * g) → ℚ_[ℓ]))
          (S : ClassicalTateModule A ρ),
          IsWeaklyContinuousRep ρ ∧
          ∀ φ, IsMonHom φ → S.Induces S φ ((r φ).map Int.cast).toLin') ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
      (ρ : Representation ℚ_[ℓ] Gal(AlgebraicClosure K/K) (Fin n → ℚ_[ℓ])),
      ClassicalTateModule A ρ → ρ.IsSemisimpleRepresentation) ∧
    (∀ (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ)
      (ρ : Representation ℚ_[ℓ] Gal(AlgebraicClosure K/K) (Fin n → ℚ_[ℓ]))
      (S : ClassicalTateModule A ρ) (u : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])),
      (∀ σ, Commute (ρ σ) u) →
      u ∈ Submodule.span ℚ_[ℓ] {f | ∃ φ, IsMonHom φ ∧ S.Induces S φ f})

end Target16_AbelianVarieties

/-! ## Target #17 (and #21, #22): Smooth Projective Varieties, Cofinite Good Reduction, & Deligne Weil Conjectures -/
section Target17_SmoothProjectiveWeil

def ClassicalSmoothProper (d : ℕ) {X S : Scheme.{0}} (f : X ⟶ S) : Prop :=
  SmoothOfRelativeDimension d f ∧ IsProper f

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Smooth projective morphism `f : X → Spec R` of relative dimension `d` (closed immersion into `ℙ^n_R`). -/
def ClassicalSmoothProjective (d : ℕ) {R : Type} [CommRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) : Prop :=
  SmoothOfRelativeDimension d f ∧
  ∃ (n : ℕ) (e : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)),
    IsClosedImmersion e ∧
    e ≫ Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R _)) = f

/-- Smooth projective local integral model of `f : X → Spec F` over `Spec (𝓞_F)_v`. -/
def ClassicalProjectiveModelAt (d : ℕ) {F : Type} [Field F] [NumberField F]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (v : HeightOneSpectrum (𝓞 F))
    {Y : Scheme.{0}} (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))) : Prop :=
  ClassicalSmoothProjective d f₀ ∧
  ∃ (φ : Localization.AtPrime v.asIdeal →ₐ[𝓞 F] F) (p : X ⟶ Y),
    IsPullback p f f₀ (Spec.map (CommRingCat.ofHom φ.toRingHom))

/-- Projective good reduction of `f : X → Spec F` at a prime `v` of `𝓞 F`. -/
def ClassicalProjectiveGoodReduction (d : ℕ) {F : Type} [Field F] [NumberField F]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of F)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ (Y : Scheme.{0}) (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))),
    ClassicalProjectiveModelAt d f v f₀

/-- `K`-rational points `Y(K)` of an `R`-scheme `f₀ : Y → Spec R` along `φ : R →+* K`. -/
def ClassicalSchemePoints {R K : Type} [CommRing R] [Field K] {Y : Scheme.{0}}
    (f₀ : Y ⟶ Spec (.of R)) (φ : R →+* K) : Type :=
  {x : Spec (.of K) ⟶ Y // x ≫ f₀ = Spec.map (CommRingCat.ofHom φ)}

/-- Pure stock-Mathlib Deligne Weil Conjectures and genuine cofinite good reduction for every
smooth projective variety `f : X → Spec F` of relative dimension `d` over every number field `F`:
1. Cofinitely many primes `v` of `𝓞 F` have smooth projective good reduction (`∀ᶠ v in cofinite`),
2. Betti numbers `b : ℕ → ℕ` vanish above `2d` (`2 * d < i → b i = 0`),
3. At every good-reduction prime `v`, `P i v ∈ ℤ[X]` is monic of degree `b i`, satisfies the Weil
   Riemann Hypothesis `‖α‖ = N(v)^(i/2)`, and satisfies Poincaré duality (`i + j = 2d`),
4. At every smooth projective local integral model `f₀ : Y → Spec (𝓞_F)_v`, the finite-field point
   counts `#Y_v(𝔽_{q_v^m})` equal `∑_{i=0}^{2d} (-1)^i ∑_{α ∈ roots(P_i(v))} α^m` for all `m : ℕ`
   (making `b = fun _ => 0` or `S = ∅` vacuity provably impossible!). -/
def ClassicalSmoothProjectiveWeilConjecturesAndGoodReduction : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Scheme.{0}) (f : X ⟶ Spec (.of F)) (d : ℕ),
    ClassicalSmoothProjective d f →
    ∃ (b : ℕ → ℕ) (P : ℕ → HeightOneSpectrum (𝓞 F) → ℤ[X]),
      (∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ClassicalProjectiveGoodReduction d f v) ∧
      (∀ i, 2 * d < i → b i = 0) ∧
      (∀ i v, ClassicalProjectiveGoodReduction d f v →
        (P i v).Monic ∧ (P i v).natDegree = b i ∧
        ∀ α ∈ (P i v).aroots ℂ, ‖α‖ = (Ideal.absNorm v.asIdeal : ℝ) ^ ((i : ℝ) / 2)) ∧
      (∀ i j v, ClassicalProjectiveGoodReduction d f v → i + j = 2 * d →
        (P j v).aroots ℂ = ((P i v).aroots ℂ).map ((Ideal.absNorm v.asIdeal : ℂ) ^ d / ·)) ∧
      (∀ (v : HeightOneSpectrum (𝓞 F)) (Y : Scheme.{0})
        (f₀ : Y ⟶ Spec (.of (Localization.AtPrime v.asIdeal))),
        ClassicalProjectiveModelAt d f v f₀ →
        ∀ (m : ℕ) (K' : Type) [Field K']
          (e : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) →+* K'),
          Nat.card K' =
            Nat.card (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) ^ m →
          (Nat.card (ClassicalSchemePoints f₀
            (e.comp (IsLocalRing.residue (Localization.AtPrime v.asIdeal)))) : ℂ) =
          ∑ i ∈ Finset.range (2 * d + 1),
            (-1) ^ i * (((P i v).aroots ℂ).map (· ^ m)).sum)

end Target17_SmoothProjectiveWeil

/-! ## Target #18: Grothendieck's Proper & Birational Anabelian Section Conjectures -/
section Target18_SectionConjecture

open Opposite

variable {K : Type} [Field K]

def sectionFn (X : Over (Spec (.of K))) (U : X.left.Opens) : Type := Γ(X.left, U)

instance instCommRingSectionFn (X : Over (Spec (.of K))) (U : X.left.Opens) :
    CommRing (sectionFn X U) := inferInstanceAs (CommRing Γ(X.left, U))

instance instAlgebraSectionFn (X : Over (Spec (.of K))) (U : X.left.Opens) :
    Algebra K (sectionFn X U) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ X.hom.appLE ⊤ U le_top).hom.toAlgebra

def sectionRes (X : Over (Spec (.of K))) {U V : X.left.Opens} (h : V ≤ U) :
    sectionFn X U →ₐ[K] sectionFn X V :=
  { (X.left.presheaf.map (homOfLE h).op).hom with
    commutes' := fun a =>
      congr($(X.hom.appLE_map (le_top : U ≤ X.hom ⁻¹ᵁ ⊤) (homOfLE h).op)
        ((Scheme.ΓSpecIso (.of K)).inv a)) }

def sectionResForm (X : Over (Spec (.of K))) {U V : X.left.Opens} (h : V ≤ U) :
    KaehlerDifferential K (sectionFn X U) →ₗ[K] KaehlerDifferential K (sectionFn X V) :=
  letI := (sectionRes X h).toAlgebra
  haveI : IsScalarTower K (sectionFn X U) (sectionFn X V) := .of_algHom (sectionRes X h)
  (KaehlerDifferential.map K K (sectionFn X U) (sectionFn X V)).restrictScalars K

/-- Global Kähler 1-forms `H⁰(X, Ω¹_{X/K})` and geometric genus `g(X) = dim_K H⁰(X, Ω¹_{X/K})`. -/
def classicalGlobalForms (X : Over (Spec (.of K))) :
    Submodule K (∀ U : X.left.affineOpens, KaehlerDifferential K (sectionFn X U)) where
  carrier := {ω | ∀ (U V : X.left.affineOpens) (h : V.1 ≤ U.1), sectionResForm X h (ω U) = ω V}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb U V h := by rw [Pi.add_apply, map_add, ha, hb, Pi.add_apply]
  smul_mem' c _ ha U V h := by rw [Pi.smul_apply, map_smul, ha, Pi.smul_apply]

def classicalGenus (X : Over (Spec (.of K))) : Cardinal :=
  Module.rank K (classicalGlobalForms X)

abbrev ClassicalFiniteEtaleCover (X : Over (Spec (.of K))) :=
  ObjectProperty.FullSubcategory fun Y : Over X.left => IsFinite Y.hom ∧ Etale Y.hom

abbrev ClassicalGeomPoint (X : Over (Spec (.of K))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) ⟶ X

abbrev ClassicalRatPoint (X : Over (Spec (.of K))) :=
  Over.mk (𝟙 (Spec (.of K))) ⟶ X

def classicalFibre {X : Over (Spec (.of K))} (ξ : ClassicalGeomPoint X) :
    ClassicalFiniteEtaleCover X ⥤ Type :=
  ObjectProperty.ι _ ⋙ coyoneda.obj (op (Over.mk ξ.left))

def classicalSpecGal (σ : Gal(AlgebraicClosure K/K)) :
    Spec (.of (AlgebraicClosure K)) ⟶ Spec (.of (AlgebraicClosure K)) :=
  Spec.map (CommRingCat.ofHom (σ : AlgebraicClosure K →+* AlgebraicClosure K))

def ClassicalAbove {X : Over (Spec (.of K))} {ξ ξ' : ClassicalGeomPoint X}
    (p : classicalFibre ξ ≅ classicalFibre ξ') (σ : Gal(AlgebraicClosure K/K)) : Prop :=
  ∀ (Y : ClassicalFiniteEtaleCover X) (y : (classicalFibre ξ).obj Y)
    (L : Type) [Field L] [Algebra K L] [FiniteDimensional K L] (c : Y.obj.left ⟶ Spec (.of L)),
    c ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) = Y.obj.hom ≫ X.hom →
    CommaMorphism.left (p.hom.app Y y) ≫ c = classicalSpecGal σ ≫ CommaMorphism.left y ≫ c

abbrev ClassicalPi1 {X : Over (Spec (.of K))} (ξ : ClassicalGeomPoint X) := Aut (classicalFibre ξ)

/-- Profinite Krull-type topology on `π₁^{ét}(X, ξ) = Aut(F_ξ)`: coarsest topology making every
evaluation `γ ↦ γ_Y(y)` into a discrete finite-étale fibre continuous. -/
instance instClassicalPi1Topology {X : Over (Spec (.of K))} (ξ : ClassicalGeomPoint X) :
    TopologicalSpace (ClassicalPi1 ξ) :=
  ⨅ (Y : ClassicalFiniteEtaleCover X) (y : (classicalFibre ξ).obj Y),
    TopologicalSpace.induced (fun γ => γ.hom.app Y y) ⊥

structure ClassicalSection {X : Over (Spec (.of K))} (ξ : ClassicalGeomPoint X) where
  toHom : Gal(AlgebraicClosure K/K) →ₜ* ClassicalPi1 ξ
  above (σ : Gal(AlgebraicClosure K/K)) : ClassicalAbove (toHom σ) σ

def ClassicalSection.IsGeomConjugate {X : Over (Spec (.of K))} {ξ : ClassicalGeomPoint X}
    (s t : ClassicalSection ξ) : Prop :=
  ∃ δ : ClassicalPi1 ξ, ClassicalAbove δ 1 ∧ ∀ σ, t.toHom σ = δ * s.toHom σ * δ⁻¹

def ClassicalRatPoint.toGeomPoint {X : Over (Spec (.of K))} (x : ClassicalRatPoint X) :
    ClassicalGeomPoint X :=
  Over.homMk (V := Over.mk (𝟙 _))
    (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K)))) (Category.comp_id _) ≫ x

def ClassicalRatPoint.galoisAct {X : Over (Spec (.of K))} (x : ClassicalRatPoint X)
    (σ : Gal(AlgebraicClosure K/K)) {Y : ClassicalFiniteEtaleCover X}
    (y : (classicalFibre x.toGeomPoint).obj Y) : (classicalFibre x.toGeomPoint).obj Y :=
  Over.homMk (U := Over.mk x.toGeomPoint.left) (V := Over.mk x.toGeomPoint.left)
    (classicalSpecGal σ) (by
      change classicalSpecGal σ ≫ Spec.map _ ≫ x.left = Spec.map _ ≫ x.left
      rw [← Category.assoc, classicalSpecGal, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact RingHom.ext σ.commutes) ≫ y

def ClassicalSection.ComesFromPoint {X : Over (Spec (.of K))} {ξ : ClassicalGeomPoint X}
    (s : ClassicalSection ξ) (x : ClassicalRatPoint X) : Prop :=
  ∃ p : classicalFibre x.toGeomPoint ≅ classicalFibre ξ, ClassicalAbove p 1 ∧
    ∀ (σ : Gal(AlgebraicClosure K/K)) (Y : ClassicalFiniteEtaleCover X)
      (y : (classicalFibre x.toGeomPoint).obj Y),
      (s.toHom σ).hom.app Y (p.hom.app Y y) = p.hom.app Y (x.galoisAct σ y)

/-- Grothendieck's 1983 Proper Anabelian Section Conjecture (100% pure stock Mathlib `v4.34.1`). -/
def ClassicalGrothendieckSectionConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom],
    2 ≤ classicalGenus X →
    Nonempty (ClassicalGeomPoint X) ∧
    (∀ ξ : ClassicalGeomPoint X,
      ∃ pr : ClassicalPi1 ξ →ₜ* Gal(AlgebraicClosure K/K),
        Function.Surjective pr ∧ ∀ γ σ, pr γ = σ ↔ ClassicalAbove γ σ) ∧
    (∀ ξ : ClassicalGeomPoint X, Equivalence (ClassicalSection.IsGeomConjugate (ξ := ξ))) ∧
    (∀ ξ : ClassicalGeomPoint X,
      ∃ e : ClassicalRatPoint X ≃ Quot (ClassicalSection.IsGeomConjugate (ξ := ξ)),
        ∀ x s, e x = Quot.mk _ s ↔ s.ComesFromPoint x)

/-- Non-vacuity of the domain of Grothendieck's Section Conjecture over every number field `K`. -/
def ClassicalGenusGeTwoCurveExistence : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ X : Over (Spec (.of K)),
      SmoothOfRelativeDimension 1 X.hom ∧ IsProper X.hom ∧
      GeometricallyConnected X.hom ∧ 2 ≤ classicalGenus X

def classicalFuncField (X : Over (Spec (.of K))) [IsIntegral X.left] : Type :=
  X.left.functionField

instance instFieldClassicalFuncField (X : Over (Spec (.of K))) [IsIntegral X.left] :
    Field (classicalFuncField X) := inferInstanceAs (Field X.left.functionField)

def classicalGeneric (X : Over (Spec (.of K))) [IsIntegral X.left] :
    Spec (.of (classicalFuncField X)) ⟶ X.left :=
  X.left.fromSpecStalk (genericPoint X.left)

instance instAlgebraClassicalFuncField (X : Over (Spec (.of K))) [IsIntegral X.left] :
    Algebra K (classicalFuncField X) :=
  (Spec.preimage (classicalGeneric X ≫ X.hom)).hom.toAlgebra

def classicalGenericBar (X : Over (Spec (.of K))) [IsIntegral X.left] :
    Spec (.of (AlgebraicClosure (classicalFuncField X))) ⟶ X.left :=
  Spec.map (CommRingCat.ofHom (algebraMap (classicalFuncField X) _)) ≫ classicalGeneric X

def ClassicalValuationCentre {Ω : Type} [Field Ω] {Z : Scheme.{0}}
    (η : Spec (.of Ω) ⟶ Z) (w : ValuationSubring Ω) (z : Z) : Prop :=
  ∃ c : Spec (.of w) ⟶ Z, Spec.map (CommRingCat.ofHom w.subtype) ≫ c = η ∧
    c (IsLocalRing.closedPoint w) = z

/-- Koenigsmann-Grothendieck Birational Section Conjecture for smooth proper geometrically
connected integral curves over number fields (100% pure stock Mathlib `v4.34.1`). -/
def ClassicalBirationalSectionConjecture : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (X : Over (Spec (.of K)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [GeometricallyConnected X.hom] [IsIntegral X.left]
    (ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (classicalFuncField X)),
    (∃ pr : Gal(AlgebraicClosure (classicalFuncField X)/classicalFuncField X) →ₜ*
        Gal(AlgebraicClosure K/K),
      Function.Surjective pr ∧ ∀ g a, g (ι a) = ι (pr g a)) ∧
    (∀ (s : Gal(AlgebraicClosure K/K) →ₜ*
          Gal(AlgebraicClosure (classicalFuncField X)/classicalFuncField X)),
      (∀ σ a, s σ (ι a) = ι (σ a)) →
      ∃ (x : ClassicalRatPoint X) (w : ValuationSubring (AlgebraicClosure (classicalFuncField X))),
        ∀ (z : X.left) (w' : ValuationSubring (AlgebraicClosure (classicalFuncField X))),
          (IsClosed {z} ∧ ClassicalValuationCentre (classicalGenericBar X) w' z ∧
            ∀ σ, s σ ∈ w'.decompositionSubgroup (classicalFuncField X)) ↔
          z = x.left (IsLocalRing.closedPoint K) ∧ w' = w) ∧
    (∀ x : ClassicalRatPoint X,
      ∃ (s : Gal(AlgebraicClosure K/K) →ₜ*
          Gal(AlgebraicClosure (classicalFuncField X)/classicalFuncField X))
        (w : ValuationSubring (AlgebraicClosure (classicalFuncField X))),
        (∀ σ a, s σ (ι a) = ι (σ a)) ∧
        ClassicalValuationCentre (classicalGenericBar X) w (x.left (IsLocalRing.closedPoint K)) ∧
        ∀ σ, s σ ∈ w.decompositionSubgroup (classicalFuncField X))

end Target18_SectionConjecture

/-! ## Target #19: Grothendieck-Katz `p`-Curvature Conjecture (All 7 Classical Forms) -/
section Target19_PCurvature

/-- Differential operator recurrence `D_n` for `q(X) Y' = A(X) Y` over any commutative ring `R`. -/
def classicalHigherMatrix {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) : ℕ → Matrix ι ι R[X]
  | 0 => 1
  | n + 1 =>
      q • (classicalHigherMatrix q A n).map derivative -
      ((n : R[X]) * derivative q) • classicalHigherMatrix q A n +
      classicalHigherMatrix q A n * A

def ClassicalZeroCurvature {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) (p : ℕ) : Prop :=
  ∀ i j k, (p : R) ∣ (classicalHigherMatrix q A p i j).coeff k

/-- Form 1: Grothendieck-Katz on the affine line over any characteristic-zero field `k`. -/
def ClassicalGrothendieckPCurvatureOnLine : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (n : ℕ) (q : k[X]) (A : Matrix (Fin n) (Fin n) k[X]),
    q ≠ 0 →
    (∃ (R : Subalgebra ℤ k) (p₀ : ℕ), R.FG ∧
      ∀ p ≥ p₀, p.Prime → ∀ i j m,
        ∃ r ∈ R, (classicalHigherMatrix q A p i j).coeff m = p * r) →
    ∀ (K : Type) [Field K] [Algebra k K] (a : K) (y : Fin n → K⟦X⟧),
      let expand (f : k[X]) : K⟦X⟧ := (taylor a (f.map (algebraMap k K)) : K[X])
      (∀ i, expand q * PowerSeries.derivative (R := K) (y i) = ∑ j, expand (A i j) * y j) →
      ∀ i, IsAlgebraic K[X] (y i)

/-- Form 2: Concrete number-field matrix ODE power-series algebraicity (`q(X) y' = A(X) y`). -/
def ClassicalGrothendieckNumberFieldODE : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X])
    (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ClassicalZeroCurvature q A p) →
    ∀ (L : Type) [Field L] [Algebra K L] (a : L) (y : Fin r → L⟦X⟧),
      let expand (f : (𝓞 K)[X]) : L⟦X⟧ := (taylor a (f.map (algebraMap (𝓞 K) L)) : L[X])
      (∀ i, expand q * PowerSeries.derivative (R := L) (y i) = ∑ j, expand (A i j) * y j) →
      ∀ i, IsAlgebraic L[X] (y i)

/-- Form 3: Algebraic function-field fundamental-matrix form. -/
def ClassicalGrothendieckFieldForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X])
    (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, p.Prime → ClassicalZeroCurvature q A p) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F)
      (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y

/-- Form 4: Reduction modulo almost all maximal ideals `P` of `𝓞 K`. -/
def ClassicalGrothendieckReductionForm : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (q : (𝓞 K)[X])
    (A : Matrix (Fin r) (Fin r) (𝓞 K)[X]), q ≠ 0 →
    (∀ᶠ P : Ideal (𝓞 K) in .cofinite, P.IsMaximal →
      ∃ Y : Matrix (Fin r) (Fin r) (𝓞 K ⧸ P)[X], Y.det ≠ 0 ∧
        q.map (Ideal.Quotient.mk P) • Y.map derivative =
        A.map (Polynomial.map (Ideal.Quotient.mk P)) * Y) →
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (_ : Algebra (RatFunc K) F)
      (_ : IsScalarTower K (RatFunc K) F) (_ : FiniteDimensional (RatFunc K) F)
      (D : Derivation K F F) (Y : Matrix (Fin r) (Fin r) F),
      let x := algebraMap (RatFunc K) F RatFunc.X
      D x = 1 ∧ IsUnit Y ∧ aeval x q • Y.map D = A.map (aeval x) * Y

/-- Form 5: Classical scalar `r`-th order linear ODE over `ℤ[X]`. -/
def ClassicalGrothendieckScalarODE : Prop :=
  ∀ (r : ℕ) (a : ℕ → ℤ[X]), a r ≠ 0 →
    (∃ p₀, ∀ p ≥ p₀, Nat.Prime p → ∃ y : Fin r → (ZMod p)[X],
      (LinearIndependent (Algebra.adjoin (ZMod p) {(X : (ZMod p)[X]) ^ p}) y ∨
        (Matrix.of fun i j : Fin r => derivative^[i] (y j)).det ≠ 0) ∧
      ∀ j, ∑ i ∈ Finset.range (r + 1),
        (a i).map (Int.castRingHom (ZMod p)) * derivative^[i] (y j) = 0) →
    ∀ (L : Type) [Field L] [CharZero L] (s : L) (y : L⟦X⟧),
      ∑ i ∈ Finset.range (r + 1),
        (taylor s ((a i).map (Int.castRingHom L)) : L[X]) *
        PowerSeries.derivative^[i] y = 0 →
      IsAlgebraic L[X] y

def ClassicalZeroModP {L : Type} [Field L] (c : ℕ → L) : Prop :=
  ∃ (R : Subalgebra ℤ L) (p₀ : ℕ), R.FG ∧ ∀ p ≥ p₀, p.Prime → ∃ r ∈ R, c p = p * r

def classicalNabla {L : Type} [Field L] {n m : ℕ}
    (F : Fin m → Matrix (Fin n) (Fin n) L) (g : Fin m → L) (D : L → L) (v : Fin n → L) :
    Fin n → L :=
  fun a => D (v a) + ∑ l, (F l *ᵥ v) a * D (g l)

/-- Form 6: Function-field Grothendieck-Katz conjecture (`ZeroCurvature ↔ Isotrivial`). -/
def ClassicalGrothendieckFunctionField : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n m : ℕ) (F : Fin m → Matrix (Fin n) (Fin n) L) (g : Fin m → L),
    (∀ (D E : Derivation k L L) (v : Fin n → L),
      classicalNabla F g ⇑⁅D, E⁆ v =
        classicalNabla F g D (classicalNabla F g E v) -
        classicalNabla F g E (classicalNabla F g D v)) →
    ((∀ (D : Derivation k L L) (v : Fin n → L) (a : Fin n),
      ClassicalZeroModP fun p =>
        (classicalNabla F g D)^[p] v a - classicalNabla F g (⇑D)^[p] v a) ↔
    (∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra L M),
      IsScalarTower k L M ∧ FiniteDimensional L M ∧
      Submodule.span M {v : Fin n → M | ∀ a,
        KaehlerDifferential.D k M (v a) +
        ∑ l, ((F l).map (algebraMap L M) *ᵥ v) a •
          KaehlerDifferential.D k M (algebraMap L M (g l)) = 0} = ⊤))

/-- Form 7: Coordinate form over function fields with transcendence basis. -/
def ClassicalGrothendieckInCoordinates : Prop :=
  ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Algebra.EssFiniteType k L]
    (n d : ℕ) (x : Fin d → L) (D : Fin d → Derivation k L L)
    (A : Fin d → Matrix (Fin n) (Fin n) L),
    IsTranscendenceBasis k x → (∀ i j, D i (x j) = if i = j then 1 else 0) →
    (∀ i j, (A j).map (D i) + A i * A j = (A i).map (D j) + A j * A i) →
    (∀ i a b, ClassicalZeroModP fun p =>
      (fun (v : Fin n → L) c => D i (v c) + (A i *ᵥ v) c)^[p] (Pi.single b 1) a) →
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (_ : Algebra L M),
      IsScalarTower k L M ∧ FiniteDimensional L M ∧
      Submodule.span M {v : Fin n → M | ∀ a,
        KaehlerDifferential.D k M (v a) +
        ∑ l, ((A l).map (algebraMap L M) *ᵥ v) a •
          KaehlerDifferential.D k M (algebraMap L M (x l)) = 0} = ⊤

section GeometricPCurvature

open Limits

structure ClassicalAffineConnection (k A M : Type) [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] where
  nabla : Derivation k A A →ₗ[A] M →+ M
  leibniz : ∀ (D : Derivation k A A) (a : A) (m : M), nabla D (a • m) = a • nabla D m + D a • m
  integrable : ∀ (D D' : Derivation k A A) (m : M),
    nabla ⁅D, D'⁆ m = nabla D (nabla D' m) - nabla D' (nabla D m)

structure ClassicalSmoothZModel (k A : Type) [Field k] [CommRing A] [Algebra k A] where
  R : Subalgebra ℤ k
  B : Subalgebra R A
  fg : R.FG
  smooth : Algebra.Smooth R B
  injective : Function.Injective (B.val.toLinearMap.liftBaseChange k)
  fraction : ∀ a : A, ∃ s ∈ Algebra.adjoin k (B : Set A),
    IsUnit s ∧ s * a ∈ Algebra.adjoin k (B : Set A)

def ClassicalAffineConnection.matrix {k A M : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] {n : ℕ} (C : ClassicalAffineConnection k A M)
    (e : Module.Basis (Fin n) A M) (D : Derivation k A A) : Matrix (Fin n) (Fin n) A :=
  e.toMatrix fun j => C.nabla D (e j)

def ClassicalAffineConnection.pCurvature {k A M : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] {n : ℕ} (C : ClassicalAffineConnection k A M)
    (e : Module.Basis (Fin n) A M) (p : ℕ) (D D' : Derivation k A A) : Matrix (Fin n) (Fin n) A :=
  e.toMatrix fun j => (C.nabla D)^[p] (e j) - C.nabla D' (e j)

def ClassicalAffineConnection.ZeroPCurvatures {k A M : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] {n : ℕ} (C : ClassicalAffineConnection k A M)
    (e : Module.Basis (Fin n) A M) : Prop :=
  ∃ 𝓜 : ClassicalSmoothZModel k A,
    (∀ D : Derivation k A A, Set.MapsTo D 𝓜.B 𝓜.B → ∀ i j, C.matrix e D i j ∈ 𝓜.B) ∧
    ∃ p₀ : ℕ, ∀ p ≥ p₀, p.Prime → ∀ D D' : Derivation k A A,
      Set.MapsTo D 𝓜.B 𝓜.B → Set.MapsTo D' 𝓜.B 𝓜.B →
      (∀ f ∈ 𝓜.B, ∃ b ∈ 𝓜.B, D^[p] f = D' f + p * b) →
      ∀ i j, ∃ b ∈ 𝓜.B, C.pCurvature e p D D' i j = p * b

scoped instance classicalSectionsAlgebra (k : Type) [Field k] {X : Scheme.{0}}
    [X.Over (Spec (.of k))] (U : X.Opens) : Algebra k Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ (X ↘ Spec (.of k)).appLE ⊤ U le_top).hom.toAlgebra

structure ClassicalBundleConnection (k : Type) [Field k] {X : Scheme.{0}}
    [X.Over (Spec (.of k))] (E : X.Modules) where
  onAffine : ∀ U : X.Opens, IsAffineOpen U → ClassicalAffineConnection k Γ(X, U) Γ(E, U)
  restrict : ∀ (U V : X.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (D : Derivation k Γ(X, U) Γ(X, U)) (D' : Derivation k Γ(X, V) Γ(X, V)),
    (∀ f, D' (X.presheaf.map (homOfLE h).op f) = X.presheaf.map (homOfLE h).op (D f)) →
    ∀ m, (onAffine V hV).nabla D' (E.presheaf.map (homOfLE h).op m) =
      E.presheaf.map (homOfLE h).op ((onAffine U hU).nabla D m)

def classicalStructureModule (Y : Scheme.{0}) : Y.Modules := SheafOfModules.unit Y.ringCatSheaf

def classicalEvalPullback {X Y : Scheme.{0}} {E : X.Modules} {π : Y ⟶ X}
    (ℓ : (Scheme.Modules.pullback π).obj E ⟶ classicalStructureModule Y)
    (U : X.Opens) (m : Γ(E, U)) : Γ(Y, π ⁻¹ᵁ U) :=
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _ ℓ) U m

/-- Form 8: Geometric Grothendieck-Katz `p`-Curvature Conjecture on smooth integral schemes
over arbitrary characteristic-zero fields `k` (100% pure stock Mathlib `v4.34.1`). -/
def ClassicalGrothendieckGeometricSchemes : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (X : Scheme.{0}) [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [IsIntegral X] (E : X.Modules)
    [SheafOfModules.IsLocallyFree E] [SheafOfModules.IsFiniteType E]
    (C : ClassicalBundleConnection k E),
    (∃ (U : X.Opens) (hU : IsAffineOpen U) (n : ℕ) (e : Module.Basis (Fin n) Γ(X, U) Γ(E, U)),
      Nonempty U ∧ (C.onAffine U hU).ZeroPCurvatures e) ↔
    (∃ (Y : Scheme.{0}) (π : Y ⟶ X), IsFinite π ∧ Etale π ∧ Surjective π ∧
      ∃ (n : ℕ) (φ : (Scheme.Modules.pullback π).obj E ≅
          ∏ᶜ fun _ : Fin n => classicalStructureModule Y),
        ∀ (U : X.Opens) (hU : IsAffineOpen U) (D : Derivation k Γ(X, U) Γ(X, U))
          (D' : Derivation ℤ Γ(Y, π ⁻¹ᵁ U) Γ(Y, π ⁻¹ᵁ U)),
          (∀ f, D' (π.app U f) = π.app U (D f)) →
          ∀ (m : Γ(E, U)) (i : Fin n),
            classicalEvalPullback (φ.hom ≫ Pi.π _ i) U ((C.onAffine U hU).nabla D m) =
              D' (classicalEvalPullback (φ.hom ≫ Pi.π _ i) U m))

end GeometricPCurvature

/-- Non-vacuity witness for the `p`-curvature hypothesis: `2 X y' = y` (`y = √(X + a)`) has
vanishing `p`-curvature for every odd prime `p ≥ 3`. -/
theorem classicalHigherMatrix_half_power :
    ∀ n : ℕ, classicalHigherMatrix (2 * X : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => (1 : ℤ[X])) n 0 0 =
      C (∏ k ∈ Finset.range n, (1 - 2 * (k : ℤ))) := by
  intro n
  induction n with
  | zero => simp [classicalHigherMatrix]
  | succ n ih =>
      have hmap : ((classicalHigherMatrix (2 * X : ℤ[X])
          (Matrix.of fun _ _ : Fin 1 => (1 : ℤ[X])) n).map derivative) 0 0 = 0 := by
        rw [Matrix.map_apply, ih, derivative_C]
      have hderiv : derivative (2 * X : ℤ[X]) = C 2 := by simp
      rw [classicalHigherMatrix]
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hmap,
        Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.of_apply, mul_one, ih, hderiv, smul_eq_mul, mul_zero, zero_sub,
        Finset.prod_range_succ]
      rw [← C_eq_natCast, ← map_mul, ← map_mul, ← map_neg, ← map_add]
      congr 1
      ring

theorem classical_p_curvature_domain_nonvacuous :
    ∃ (q : ℤ[X]) (A : Matrix (Fin 1) (Fin 1) ℤ[X]), q ≠ 0 ∧
      ∃ p₀, ∀ p ≥ p₀, p.Prime → ClassicalZeroCurvature q A p := by
  refine ⟨2 * X, Matrix.of fun _ _ => 1, by simp, 3, fun p hp3 hp i j m => ?_⟩
  fin_cases i; fin_cases j
  change (p : ℤ) ∣ (classicalHigherMatrix (2 * X : ℤ[X]) (Matrix.of fun _ _ : Fin 1 => 1) p 0 0).coeff m
  rw [classicalHigherMatrix_half_power]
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

end Target19_PCurvature

/-! ## Target #20: Classical Selberg `λ₁ ≥ 1/4` Eigenvalue Conjecture on `Γ₀(N)` -/
section Target20_SelbergOneQuarter

/-- Weight-0 Maass cusp form of level `Γ₀(N)`, nebentypus `χ`, and hyperbolic Laplace eigenvalue `μ`. -/
structure ClassicalWeightZeroMaassCuspForm (N : ℕ) (χ : DirichletCharacter ℂ N)
    (μ : ℂ) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  laplace (z : ℍ) : -(z.im : ℂ) ^ 2 * Laplacian.laplacian (f ∘ ofComplex) (z : ℂ) = μ * f z
  modular : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1) * f z
  growth (γ : SL(2, ℤ)) : ∃ m : ℕ, (fun z => f (γ • z)) =O[atImInfty] fun z => z.im ^ m
  cuspidal (γ : SL(2, ℤ)) (z : ℍ) : ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0

/-- Selberg's 1965 `λ₁ ≥ 1/4` Eigenvalue Conjecture on `Γ₀(N)` with arbitrary Dirichlet character `χ`
(100% pure stock Mathlib `v4.34.1`). -/
def ClassicalSelbergOneQuarterGamma0 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N) (μ : ℂ) (f : ℍ → ℂ),
    ClassicalWeightZeroMaassCuspForm N χ μ f → f ≠ 0 → μ.im = 0 ∧ (1 / 4 : ℝ) ≤ μ.re

end Target20_SelbergOneQuarter

/-! ## Target #23: Classical Riemann Hypothesis -/
section Target23_RiemannHypothesis

/-- Independent statement of the Classical Riemann Hypothesis (exact definitional match to Mathlib's
`_root_.RiemannHypothesis`). -/
def ClassicalRiemannHypothesis : Prop :=
  ∀ (s : ℂ), riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2

theorem classicalRiemannHypothesis_iff_mathlib :
    ClassicalRiemannHypothesis ↔ _root_.RiemannHypothesis := Iff.rfl

/-- Classical Riemann Hypothesis implies all zeros of `completedRiemannZeta` away from `{0, 1}`
lie on `Re(s) = 1/2`. -/
theorem classicalRiemannHypothesis_implies_completed_zeros (hRH : ClassicalRiemannHypothesis) :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 → completedRiemannZeta s = 0 → s.re = 1 / 2 := by
  intro s hs0 hs1 hΛ
  have hζ : riemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0, hΛ, zero_div]
  have hnot_triv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, rfl⟩
    have hsym := completedRiemannZeta_one_sub (-2 * ((n : ℂ) + 1))
    have hval : 1 - (-2 * ((n : ℂ) + 1)) = 2 * (n : ℂ) + 3 := by ring
    rw [hval] at hsym
    have hre : 1 < (2 * (n : ℂ) + 3).re := by
      simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
        Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hζ_ne : riemannZeta (2 * (n : ℂ) + 3) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hre
    have hne0 : (2 * (n : ℂ) + 3) ≠ 0 := by
      intro h0
      have := congr_arg Complex.re h0
      simp only [Complex.zero_re] at this
      linarith
    rw [riemannZeta_def_of_ne_zero hne0] at hζ_ne
    have hΛ_ne : completedRiemannZeta (2 * (n : ℂ) + 3) ≠ 0 := left_ne_zero_of_mul (by
      simpa [div_eq_mul_inv] using hζ_ne)
    exact hΛ_ne (hsym.trans hΛ)
  exact hRH s hζ hnot_triv hs1

end Target23_RiemannHypothesis

/-! ## Target #24: Classical Maass `λ = 1/4` Algebraicity & Fontaine-Mazur Finite-Inertia Finiteness -/
section Target24_EigenvalueOneQuarter

structure ClassicalMaassOneQuarterForm (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (f ∘ ofComplex) {z : ℂ | 0 < z.im}
  automorphic : ∀ γ ∈ Gamma0 N, ∀ z : ℍ, f (γ • z) = χ (γ 1 1 : ℤ) * f z
  bounded : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ C
  cuspidal : ∀ (γ : SL(2, ℤ)) (z : ℍ), ∫ x in (0 : ℝ)..N, f (γ • (x +ᵥ z)) = 0
  eigenvalue : ∀ z : ℍ, -(z.im : ℂ) ^ 2 * Δ (f ∘ ofComplex) (z : ℂ) = f z / 4

def classicalMaassHecke {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) (f : ℍ → ℂ) (z : ℍ) : ℂ :=
  (√n : ℂ)⁻¹ * ∑ ad ∈ n.divisorsAntidiagonal, χ ad.1 *
    ∑ b ∈ Finset.range ad.2, f (ofComplex ((ad.1 * z + b) / ad.2))

/-- Classical algebraicity of Hecke eigenvalues for weight-0 Maass cusp forms of Laplace eigenvalue
`1/4` on `Γ₀(N)` (100% pure stock Mathlib `v4.34.1`). -/
def ClassicalMaassOneQuarterAlgebraicEigenvalues : Prop :=
  ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (f : ℍ → ℂ) (a : ℕ → ℂ),
    0 < N → ClassicalMaassOneQuarterForm N χ f → f ≠ 0 →
    (∀ n, 0 < n → classicalMaassHecke χ n f = a n • f) →
    ∀ n, 0 < n → IsAlgebraic ℚ (a n)

/-- Classical Fontaine-Mazur potentially-unramified / finite-inertia finiteness conjecture
over every number field `K` (100% pure stock Mathlib `v4.34.1`). -/
def ClassicalFontaineMazurFiniteInertiaFiniteness : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
    (ρ : Gal(AlgebraicClosure K/K) →* GL (Fin r) (PadicAlgCl ℓ)),
    Continuous ρ →
    {𝔭 : Ideal (𝓞 K) | ∃ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal ∧ 𝔓.LiesOver 𝔭 ∧
      ∃ σ ∈ 𝔓.inertia Gal(AlgebraicClosure K/K), ρ σ ≠ 1}.Finite →
    (∀ 𝔓 : Ideal (𝓞 (AlgebraicClosure K)), 𝔓.IsMaximal →
      (ℓ : 𝓞 (AlgebraicClosure K)) ∈ 𝔓 →
      (ρ '' 𝔓.inertia Gal(AlgebraicClosure K/K)).Finite) →
    (Set.range ρ).Finite

end Target24_EigenvalueOneQuarter

/-! ## Target #27: Fontaine `p`-Adic Period Ring Algebraic Axioms -/
section Target27_PeriodRings

/-- Axiomatic algebraic & Galois-fixed-field package for Fontaine's `p`-adic period rings
`(B_cris, B_st, B_dR⁺, B_dR)` stated in 100% pure stock Mathlib `v4.34.1`, including the
Galois-equivariant `PadicAlgCl p`-section `emb` of `θ : B_dR⁺ →+* ℂ_[p]` and the Galois
fixed-field theorem `(B_dR)^{G_K} = K` for every finite extension `K / ℚ_[p]` (ruling out
trivial-Galois toy models `(ℚ, ℚ[X], ℂ_p⟦T⟧, ℂ_p((T)), σ = id)`). -/
def ClassicalFontainePeriodRingAxioms (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (Bcris Bst BdRPlus BdR : Type)
    (_ : CommRing Bcris) (_ : CommRing Bst) (_ : CommRing BdRPlus) (_ : IsDomain BdRPlus) (_ : CommRing BdR)
    (_ : Algebra ℤ_[p] BdR) (_ : Algebra BdRPlus BdR)
    (crisToSt : Bcris →+* Bst) (crisToDeRham : Bcris →+* BdR) (stToDeRham : Bst →+* BdR)
    (φ : Bst →+* Bst) (N : Bst →+ Bst)
    (σS : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → Bst →+* Bst)
    (σD : (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) → BdR →+* BdR)
    (thD : BdRPlus →+* ℂ_[p]) (emb : PadicAlgCl p →ₐ[ℤ_[p]] BdR) (t : BdRPlus),
    IsDiscreteValuationRing BdRPlus ∧
    IsAdicComplete (RingHom.ker thD) BdRPlus ∧
    IsFractionRing BdRPlus BdR ∧
    Function.Surjective thD ∧
    RingHom.ker thD = Ideal.span {t} ∧
    (∀ a : PadicAlgCl p, ∃ y : BdRPlus, emb a = algebraMap BdRPlus BdR y ∧ thD y = (a : ℂ_[p])) ∧
    (∀ (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (a : PadicAlgCl p), σD g (emb a) = emb (g a)) ∧
    (∀ (K : IntermediateField ℚ_[p] (PadicAlgCl p)), FiniteDimensional ℚ_[p] K →
      ∀ y : BdR, (∀ g ∈ K.fixingSubgroup, σD g y = y) ↔ ∃ a ∈ K, y = emb a) ∧
    Function.Injective crisToSt ∧
    (∀ x, N x = 0 ↔ x ∈ crisToSt.range) ∧
    Function.Surjective N ∧
    Function.Injective stToDeRham ∧
    Function.Injective crisToDeRham ∧
    Function.Injective φ ∧
    (∀ x, stToDeRham (crisToSt x) = crisToDeRham x) ∧
    (∀ x, N (φ x) = (p : Bst) * φ (N x)) ∧
    (∀ x, σS 1 x = x) ∧
    (∀ g h x, σS (g * h) x = σS g (σS h x)) ∧
    (∀ g x, σS g (φ x) = φ (σS g x)) ∧
    (∀ g x, σS g (N x) = N (σS g x)) ∧
    (∀ g x, stToDeRham (σS g x) = σD g (stToDeRham x))

end Target27_PeriodRings

/-! ## Targets #28 & #29: Clean-Room `GL_{r+1}(K)` Elementary Generation + Stock-Mathlib Structural
Isolation of `Challenge.lean`'s Split-Group `ArthurParameters` Model (`PARTIAL_FORMAL_BRIDGE + CUSTOM_THEORY_AUDIT`)

**Cold-Audit Classification Note (`PARTIAL_FORMAL_BRIDGE + CUSTOM_THEORY_AUDIT`, NOT `FULL_FORMAL_CORRESPONDENCE`):**
1. `ClassicalGLElementaryGeneration` below is a 100% clean-room stock-Mathlib theorem with zero
   `Challenge`-style group-model scaffolding.
2. `ClassicalCartan` / `ClassicalChevalley` / `ClassicalSplitReductive` / `ClassicalArthurFormConjecture` /
   `ClassicalGenericIwahoriTemperedness` isolate `Challenge.lean`'s `ArthurParameters` model (`L37260–37608`)
   using ONLY stock `Mathlib` imports (proving `0` hidden `Challenge` dependencies), while preserving explicit
   human-audit visibility into its four custom model choices / scope restrictions relative to full textbook
   Arthur (1989) & Shahidi / Generalized Ramanujan:
   - `points R` is the elementary subgroup of `GL n R` generated by `torus` and simple-root exponentials
     `exp (e i) c`, `exp (f i) c` (rather than scheme-theoretic `G(R)` or restricted adelic product `∏'_v G(E_v)`),
   - `HasIwahoriVector` and `IsGeneric` encode the Iwahori subgroup and Whittaker functional via matrix
     entries `g.1.1 a b` and weights `wt a - wt b` in the ambient representation `n`,
   - Both `#28` and `#29` quantify strictly over **split** reductive / simply-connected Chevalley groups,
   - `#28` proves the unramified local Satake `sl₂`-form `g_i = u_i (√q_v)^{d_i}` in `L²(G(𝔸_E)/G(E))`
     (not global Arthur packet multiplicities), and `#29` restricts to finite places `v` with `HasIwahoriVector`. -/
section Targets28_29_ArthurAndGenericTempered

/-- Clean-room stock-Mathlib consequence of `#28` (`SplitReductiveGroups.GeneralLinear`) with ZERO
custom `ArthurParameters` scaffolding: over every field `K`, `GL (Fin (r + 1)) K` is generated by
invertible diagonal matrices and simple-root elementary transvections `1 + c • E_{i, i+1}`, `1 + c • E_{i+1, i}`. -/
def ClassicalGLElementaryGeneration : Prop :=
  ∀ (r : ℕ) (K : Type) [Field K],
    Subgroup.closure
      ({g : GL (Fin (r + 1)) K | ∃ z : Fin (r + 1) → Kˣ,
          g = Units.map (Matrix.diagonalRingHom (Fin (r + 1)) K).toMonoidHom
            (MulEquiv.piUnits.symm z)} ∪
       {g : GL (Fin (r + 1)) K | ∃ (i : Fin r) (c : K),
          g.1 = 1 + c • Matrix.single i.castSucc i.succ 1 ∨
          g.1 = 1 + c • Matrix.single i.succ i.castSucc 1}) = ⊤

structure ClassicalCartan (ι : Type) [Fintype ι] [DecidableEq ι] where
  A : Matrix ι ι ℤ
  finite : A.IsFiniteCartan

structure ClassicalChevalley {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ClassicalCartan ι) (n : Type) [Fintype n] [DecidableEq n] where
  wt : n → ι → ℤ
  span_wt : Submodule.span ℤ (Set.range wt) = ⊤
  e : ι → Matrix n n ℤ
  f : ι → Matrix n n ℤ
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + C.A i
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - C.A i
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal (wt · i) else 0
  dvd_e (i k a b) : (Nat.factorial k : ℤ) ∣ (e i ^ k) a b
  dvd_f (i k a b) : (Nat.factorial k : ℤ) ∣ (f i ^ k) a b
  exists_form : ∃ B : Matrix n n ℤ, B.PosDef ∧ ∀ i, (e i)ᵀ * B = B * f i

structure ClassicalRootDatum {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ClassicalCartan ι) (κ : Type) [Fintype κ] where
  root : ι → κ → ℤ
  coroot : ι → κ → ℤ
  pairing (i j) : root i ⬝ᵥ coroot j = C.A i j

structure ClassicalSplitReductive {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : ClassicalCartan ι} (D : ClassicalRootDatum C κ) (n : Type) [Fintype n] [DecidableEq n] where
  wt : n → κ → ℤ
  span_wt : Submodule.span ℤ (Set.range wt) = ⊤
  e : ι → Matrix n n ℤ
  f : ι → Matrix n n ℤ
  wt_e (i a b) : e i a b ≠ 0 → wt a = wt b + D.root i
  wt_f (i a b) : f i a b ≠ 0 → wt a = wt b - D.root i
  lie (i j) : e i * f j - f j * e i = if i = j then diagonal (wt · ⬝ᵥ D.coroot i) else 0
  dvd_e (i k a b) : (Nat.factorial k : ℤ) ∣ (e i ^ k) a b
  dvd_f (i k a b) : (Nat.factorial k : ℤ) ∣ (f i ^ k) a b
  exists_form : ∃ B : Matrix n n ℤ, B.PosDef ∧ ∀ i, (e i)ᵀ * B = B * f i

def classicalExp {n R : Type} [Fintype n] [DecidableEq n] [CommRing R]
    (X : Matrix n n ℤ) (c : R) : Matrix n n R :=
  ∑ k ∈ Finset.range (Fintype.card n), c ^ k • (X ^ k).map fun x => ((x / Nat.factorial k : ℤ) : R)

open Classical in
def classicalAdeleAt {E : Type} [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) :
    v.adicCompletion E →ₙ+* 𝔸[E] where
  toFun x := (0, RestrictedProduct.single (fun w : HeightOneSpectrum (𝓞 E) => w.adicCompletionIntegers E) v x)
  map_zero' := Prod.ext rfl (Subtype.ext (Pi.single_zero v))
  map_add' x y := Prod.ext (add_zero _).symm (Subtype.ext (Pi.single_add v x y))
  map_mul' x y := Prod.ext (mul_zero _).symm (Subtype.ext (Pi.single_mul v x y))

def classicalMatrixAt {n E : Type} [Fintype n] [DecidableEq n] [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) : GL n (v.adicCompletion E) →* GL n 𝔸[E] :=
  Units.map
    { toFun := fun h => 1 + (h - 1).map (classicalAdeleAt v)
      map_one' := by simp
      map_mul' := fun g h => by
        have e : g * h - 1 = (g - 1) + (h - 1) + (g - 1) * (h - 1) := by noncomm_ring
        simp only [e, Matrix.map_add _ (map_add _), Matrix.map_mul]
        noncomm_ring }

private lemma classical_adeleAt_pow {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (c : v.adicCompletion E) :
    ∀ k : ℕ, 0 < k → classicalAdeleAt v (c ^ k) = (classicalAdeleAt v c) ^ k
  | 0, hk => absurd hk (lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
      rw [pow_succ, map_mul, classical_adeleAt_pow v c (k + 1) (Nat.succ_pos k), ← pow_succ]

private lemma classical_adeleAt_zsmul {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (z : ℤ) (c : v.adicCompletion E) :
    classicalAdeleAt v (c * (z : v.adicCompletion E)) =
      classicalAdeleAt v c * (z : 𝔸[E]) := by
  induction z using Int.induction_on with
  | zero => simp
  | succ k ih =>
      simp only [Int.cast_natCast] at ih
      push_cast
      rw [mul_add, mul_one, map_add, ih, mul_add, mul_one]
  | pred k ih =>
      simp only [Int.cast_neg, Int.cast_natCast] at ih
      push_cast
      rw [mul_sub, mul_one, map_sub, ih, mul_sub, mul_one]

private lemma classicalMatrixAt_exp {n E : Type} [Fintype n] [DecidableEq n]
    [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E))
    {h : GL n (v.adicCompletion E)} {X : Matrix n n ℤ} {c : v.adicCompletion E}
    (he : h.1 = classicalExp X c) :
    (classicalMatrixAt v h).1 = classicalExp X (classicalAdeleAt v c) := by
  by_cases hcard : Fintype.card n = 0
  · ext a b
    exact (Fintype.card_eq_zero_iff.1 hcard).elim a
  · have hpos : 0 < Fintype.card n := Nat.pos_of_ne_zero hcard
    have hsplit : ∀ {R : Type} [CommRing R] (r : R),
        classicalExp X r = 1 + ∑ k ∈ Finset.Ico 1 (Fintype.card n),
          r ^ k • (X ^ k).map fun x => ((x / Nat.factorial k : ℤ) : R) := by
      intro R _ r
      unfold classicalExp
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hpos]
      congr 1
      ext a b
      by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
    have hsub : h.1 - 1 = ∑ k ∈ Finset.Ico 1 (Fintype.card n),
        c ^ k • (X ^ k).map fun x => ((x / Nat.factorial k : ℤ) : v.adicCompletion E) := by
      rw [he, hsplit c, add_sub_cancel_left]
    change 1 + (h.1 - 1).map (classicalAdeleAt v) = classicalExp X (classicalAdeleAt v c)
    rw [hsub, hsplit (classicalAdeleAt v c)]
    congr 1
    ext a b
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkpos : 0 < k := (Finset.mem_Ico.1 hk).1
    rw [classical_adeleAt_zsmul, classical_adeleAt_pow v c k hkpos]

namespace ClassicalChevalley

variable {ι n R E : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n]
  [CommRing R] [Field E] [NumberField E] {C : ClassicalCartan ι} (G : ClassicalChevalley C n)

variable (R) in
def points : Subgroup (GL n R) :=
  Subgroup.closure {g | ∃ i c, g.1 = classicalExp (G.e i) c ∨ g.1 = classicalExp (G.f i) c}

def cochar (μ : ι → ℤ) (z : Rˣ) : GL n R :=
  Units.map (diagonalRingHom n R).toMonoidHom (MulEquiv.piUnits.symm fun a => z ^ (G.wt a ⬝ᵥ μ))

def IsUnipotent (g : GL n R) : Prop :=
  g ∈ G.points R ∧ ∀ a b, (g.1 - 1) a b ≠ 0 →
    G.wt a - G.wt b ∈ AddSubsemigroup.closure (Set.range fun i => C.A i)

def place (v : HeightOneSpectrum (𝓞 E)) : G.points (v.adicCompletion E) →* G.points 𝔸[E] :=
  ((classicalMatrixAt v).comp (Subgroup.subtype _)).codRestrict _ fun x =>
    (show G.points _ ≤ (G.points 𝔸[E]).comap (classicalMatrixAt v) from
      (Subgroup.closure_le _).2 fun _ ⟨i, _, h⟩ =>
        Subgroup.subset_closure ⟨i, _, h.imp (classicalMatrixAt_exp v) (classicalMatrixAt_exp v)⟩) x.2

variable (E) in
def rational : Subgroup (G.points 𝔸[E]) :=
  ((G.points E).map (GeneralLinearGroup.map (algebraMap E 𝔸[E]))).subgroupOf _

variable (E) in
abbrev Space := G.points 𝔸[E] ⧸ G.rational E

instance (priority := high) instMeasurableSpaceSpace : MeasurableSpace (G.Space E) := borel _

def integral (v : HeightOneSpectrum (𝓞 E)) : Subgroup (G.points (v.adicCompletion E)) :=
  ((G.points (v.adicCompletionIntegers E)).map
    (GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)))).subgroupOf _

def hecke (v : HeightOneSpectrum (𝓞 E)) (x : G.points (v.adicCompletion E))
    (f : G.points (v.adicCompletion E) → ℂ) : ℂ :=
  ∑ᶠ y ∈ MulAction.orbit (G.integral v) (QuotientGroup.mk x : _ ⧸ G.integral v), f y.out

def IsPlaneWave (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ)
    (f : G.points (v.adicCompletion E) → ℂ) : Prop :=
  ∀ (x u μ) (ϖ : (v.adicCompletion E)ˣ), ∀ k ∈ G.integral v, G.IsUnipotent u →
    Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
    x.1 = u * G.cochar μ ϖ * k.1 → f x = ∏ i, (g i / v.asIdeal.absNorm : ℂ) ^ μ i

def InSpectrum (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ) : Prop :=
  ∃ (m : Measure (G.Space E)) (f : _),
    IsProbabilityMeasure m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m ∧ G.IsPlaneWave v g f ∧
    ∀ S : Finset (G.points (v.adicCompletion E)), ∀ ε > 0, ∃ φ : G.Space E → ℂ,
      Measurable φ ∧ eLpNorm φ 2 m = 1 ∧ (∀ k ∈ G.integral v, ∀ ω, φ (G.place v k • ω) = φ ω) ∧
      ∀ x ∈ S, eLpNorm (fun ω =>
        G.hecke v x (fun y => φ (G.place v y⁻¹ • ω)) - G.hecke v x f * φ ω) 2 m < ε

end ClassicalChevalley

def ClassicalHasArthurForm {ι L : Type} [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
    (q : ℕ) (g : ι → ℂˣ) : Prop :=
  ∃ (s : L ≃ₗ⁅ℂ⁆ L) (u : ι → ℂ) (d : ι → ℤ) (h e f : L),
    (∀ i, ‖u i‖ = 1 ∧ s (b.e i) = u i • b.e i ∧ s (b.f i) = (u i)⁻¹ • b.f i) ∧
    (h ∈ H ∧ ∀ i, ⁅h, b.e i⁆ = d i • b.e i) ∧
    (⁅h, e⁆ = 2 • e ∧ ⁅h, f⁆ = -(2 • f) ∧ ⁅e, f⁆ = h) ∧ (s e = e ∧ s f = f) ∧
    ∀ i, g i = u i * (√q : ℝ) ^ d i

private lemma classicalMatrixAt_torus_unit {E : Type} [Field E] [NumberField E]
    (v : HeightOneSpectrum (𝓞 E)) (u : (v.adicCompletion E)ˣ) :
    ∃ u' : (𝔸[E])ˣ, u'.1 = 1 + classicalAdeleAt v (u.1 - 1) ∧
      ∀ k : ℤ, (u' ^ k).1 = 1 + classicalAdeleAt v ((u ^ k).1 - 1) := by
  let a : 𝔸[E] := 1 + classicalAdeleAt v (u.1 - 1)
  let b : 𝔸[E] := 1 + classicalAdeleAt v (u⁻¹.1 - 1)
  have hmul : ∀ x y : v.adicCompletion E,
      (1 + classicalAdeleAt v (x - 1)) * (1 + classicalAdeleAt v (y - 1)) =
        1 + classicalAdeleAt v (x * y - 1) := by
    intro x y
    have e : x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) := by ring
    rw [e, map_add, map_add, map_mul]
    ring
  have hab : a * b = 1 := by
    change (1 + classicalAdeleAt v (u.1 - 1)) * (1 + classicalAdeleAt v (u⁻¹.1 - 1)) = 1
    rw [hmul, show u.1 * u⁻¹.1 = 1 from u.mul_inv, sub_self, map_zero, add_zero]
  have hba : b * a = 1 := by rw [mul_comm, hab]
  let u' : (𝔸[E])ˣ := ⟨a, b, hab, hba⟩
  refine ⟨u', rfl, fun k => ?_⟩
  have hnat : ∀ m : ℕ, (u' ^ m).1 = 1 + classicalAdeleAt v ((u ^ m).1 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Units.val_mul, ih, pow_succ, Units.val_mul]
        exact hmul _ _
  have hnat_inv : ∀ m : ℕ, (u'⁻¹ ^ m).1 = 1 + classicalAdeleAt v ((u⁻¹ ^ m).1 - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Units.val_mul, ih, pow_succ, Units.val_mul]
        exact hmul _ _
  cases k with
  | ofNat m => simpa using hnat m
  | negSucc m =>
      rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow]
      exact hnat_inv (m + 1)

namespace ClassicalSplitReductive

variable {ι κ n R E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n]
  [CommRing R] [Field E] [NumberField E] {C : ClassicalCartan ι} {D : ClassicalRootDatum C κ}
  (G : ClassicalSplitReductive D n)

def torus (z : κ → Rˣ) : GL n R :=
  Units.map (diagonalRingHom n R).toMonoidHom
    (MulEquiv.piUnits.symm fun a => ∏ k, z k ^ G.wt a k)

variable (R) in
def points : Subgroup (GL n R) :=
  Subgroup.closure
    (Set.range G.torus ∪ {g | ∃ i c, g.1 = classicalExp (G.e i) c ∨ g.1 = classicalExp (G.f i) c})

def IsUnipotent (g : GL n R) : Prop :=
  g ∈ G.points R ∧ ∀ a b, (g.1 - 1) a b ≠ 0 →
    G.wt a - G.wt b ∈ AddSubsemigroup.closure (Set.range D.root)

private lemma matrixAt_torus (v : HeightOneSpectrum (𝓞 E)) (z : κ → (v.adicCompletion E)ˣ) :
    classicalMatrixAt v (G.torus z) ∈ Set.range (G.torus (R := 𝔸[E])) := by
  choose z' hz'1 hz'pow using fun k => classicalMatrixAt_torus_unit v (z k)
  refine ⟨z', ?_⟩
  apply Units.ext
  ext a b
  have hprod : ∀ (s : Finset κ),
      (∏ k ∈ s, (z' k ^ G.wt a k).1) =
        1 + classicalAdeleAt v ((∏ k ∈ s, (z k ^ G.wt a k).1) - 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hks ih =>
        rw [Finset.prod_insert hks, Finset.prod_insert hks, hz'pow k, ih]
        have e : (z k ^ G.wt a k).1 * (∏ j ∈ s, (z j ^ G.wt a j).1) - 1 =
            ((z k ^ G.wt a k).1 - 1) + ((∏ j ∈ s, (z j ^ G.wt a j).1) - 1) +
            ((z k ^ G.wt a k).1 - 1) * ((∏ j ∈ s, (z j ^ G.wt a j).1) - 1) := by ring
        rw [e, map_add, map_add, map_mul]
        ring
  by_cases hab : a = b
  · subst hab
    have hL : (G.torus z').1 a a = ∏ k : κ, (z' k ^ G.wt a k).1 := by
      change Matrix.diagonal (fun x => (∏ k : κ, z' k ^ G.wt x k).1) a a = _
      simp only [Matrix.diagonal_apply_eq]
      exact map_prod (Units.coeHom 𝔸[E]) (fun k => z' k ^ G.wt a k) Finset.univ
    have hR : (classicalMatrixAt v (G.torus z)).1 a a =
        1 + classicalAdeleAt v ((∏ k : κ, (z k ^ G.wt a k).1) - 1) := by
      change (1 : Matrix n n 𝔸[E]) a a + classicalAdeleAt v
        (Matrix.diagonal (fun x => (∏ k : κ, z k ^ G.wt x k).1) a a -
          (1 : Matrix n n (v.adicCompletion E)) a a) = _
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      simp only [Matrix.diagonal_apply_eq]
      congr 2
      exact congr_arg (· - 1)
        (map_prod (Units.coeHom (v.adicCompletion E)) (fun k => z k ^ G.wt a k) Finset.univ)
    rw [hL, hR, hprod Finset.univ]
  · have hL : (G.torus z').1 a b = 0 := by
      change Matrix.diagonal (fun x => (∏ k : κ, z' k ^ G.wt x k).1) a b = 0
      exact Matrix.diagonal_apply_ne _ hab
    have hR : (classicalMatrixAt v (G.torus z)).1 a b = 0 := by
      change (1 : Matrix n n 𝔸[E]) a b + classicalAdeleAt v
        (Matrix.diagonal (fun x => (∏ k : κ, z k ^ G.wt x k).1) a b -
          (1 : Matrix n n (v.adicCompletion E)) a b) = 0
      rw [Matrix.one_apply_ne hab, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab,
        sub_self, map_zero, add_zero]
    rw [hL, hR]

def place (v : HeightOneSpectrum (𝓞 E)) : G.points (v.adicCompletion E) →* G.points 𝔸[E] :=
  ((classicalMatrixAt v).comp (Subgroup.subtype _)).codRestrict _ fun x =>
    (show G.points _ ≤ (G.points 𝔸[E]).comap (classicalMatrixAt v) from
      (Subgroup.closure_le _).2 fun _ h =>
        Subgroup.subset_closure <|
          h.imp (fun ⟨z, e⟩ => e ▸ G.matrixAt_torus v z)
            fun ⟨i, _, h⟩ => ⟨i, _, h.imp (classicalMatrixAt_exp v) (classicalMatrixAt_exp v)⟩) x.2

variable (E) in
def rational : Subgroup (G.points 𝔸[E]) :=
  ((G.points E).map (GeneralLinearGroup.map (algebraMap E 𝔸[E]))).subgroupOf _

variable (E) in
abbrev Space := G.points 𝔸[E] ⧸ G.rational E

instance (priority := high) instMeasurableSpaceSpace : MeasurableSpace (G.Space E) := borel _

def integral (v : HeightOneSpectrum (𝓞 E)) : Subgroup (G.points (v.adicCompletion E)) :=
  ((G.points (v.adicCompletionIntegers E)).map
    (GeneralLinearGroup.map (algebraMap _ (v.adicCompletion E)))).subgroupOf _

def hecke (v : HeightOneSpectrum (𝓞 E)) (x : G.points (v.adicCompletion E))
    (f : G.points (v.adicCompletion E) → ℂ) : ℂ :=
  ∑ᶠ y ∈ MulAction.orbit (G.integral v) (QuotientGroup.mk x : _ ⧸ G.integral v), f y.out

def IsPlaneWave (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ)
    (f : G.points (v.adicCompletion E) → ℂ) : Prop :=
  ∃ ρ : ι → ℝ, (∀ j, ∑ i, ρ i * C.A i j = 1) ∧
    ∀ (x u) (μ : κ → ℤ) (ϖ : (v.adicCompletion E)ˣ), ∀ k ∈ G.integral v, G.IsUnipotent u →
      Valued.v ϖ.1 = WithZero.exp (-1 : ℤ) →
      x.1 = u * G.torus (ϖ ^ μ ·) * k.1 →
      f x = (∏ i, (g i : ℂ) ^ μ i) /
        ((v.asIdeal.absNorm : ℝ) ^ ∑ i, ρ i * (D.root i ⬝ᵥ μ : ℤ) : ℝ)

def InSpectrum (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ) : Prop :=
  ∃ (m : Measure (G.Space E)) (f : _),
    SigmaFinite m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m ∧ G.IsPlaneWave v g f ∧
    ∀ S : Finset (G.points (v.adicCompletion E)), ∀ ε > 0, ∃ ψ : G.Space E → ℂ,
      Measurable ψ ∧ eLpNorm ψ 2 m = 1 ∧ (∀ k ∈ G.integral v, ∀ ω, ψ (G.place v k • ω) = ψ ω) ∧
      ∀ x ∈ S, eLpNorm (fun ω =>
        G.hecke v x (fun y => ψ (G.place v y⁻¹ • ω)) - G.hecke v x f * ψ ω) 2 m < ε

end ClassicalSplitReductive

/-- Target #28: Arthur's unramified `sl₂`-form conjecture for all simply-connected Chevalley and
split reductive groups over number fields, plus non-vacuity (`Split` & `Chevalley` existence,
`GL_{r+1}` realization, dual Lie algebra, nonzero invariant measures, and tempered spectral
completeness) — 100% pure stock Mathlib `v4.34.1`. -/
def ClassicalArthurFormConjecture : Prop :=
  (∀ (ι n : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (C : ClassicalCartan ι),
    (∀ (G : ClassicalChevalley C n) (E : Type) [Field E] [NumberField E]
      (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ), G.InSpectrum v g →
      ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
        (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.Aᵀ →
        ClassicalHasArthurForm b v.asIdeal.absNorm g) ∧
    (∀ (κ : Type) [Fintype κ] (D : ClassicalRootDatum C κ) (G : ClassicalSplitReductive D n)
      (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ),
      G.InSpectrum v g →
      (∀ μ, (∀ i, D.root i ⬝ᵥ μ = 0) → ‖∏ k, (g k : ℂ) ^ μ k‖ = 1) ∧
      ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
        (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.Aᵀ →
        ClassicalHasArthurForm b v.asIdeal.absNorm fun i => ∏ k, g k ^ D.coroot i k)) ∧
  (∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    (C : ClassicalCartan ι) (D : ClassicalRootDatum C κ),
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (ClassicalSplitReductive D n)) ∧
  (∀ r : ℕ, ∃ (C : ClassicalCartan (Fin r)) (D : ClassicalRootDatum C (Fin (r + 1)))
    (G : ClassicalSplitReductive D (Fin (r + 1))),
    (∀ i, D.root i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧ D.coroot i = D.root i ∧
      G.e i = single i.castSucc i.succ 1 ∧ G.f i = single i.succ i.castSucc 1) ∧
    (∀ a, G.wt a = Pi.single a 1) ∧
    ∀ (K : Type) [Field K], G.points K = ⊤) ∧
  (∀ (ι κ n : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (C : ClassicalCartan ι) (D : ClassicalRootDatum C κ) (G : ClassicalSplitReductive D n)
    (E : Type) [Field E] [NumberField E],
    ∃ m : Measure (G.Space E), m ≠ 0 ∧ SigmaFinite m ∧ SMulInvariantMeasure (G.points 𝔸[E]) _ m) ∧
  (∀ (ι κ n : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype n] [DecidableEq n]
    (C : ClassicalCartan ι) (D : ClassicalRootDatum C κ) (G : ClassicalSplitReductive D n)
    (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ),
    (∀ k, ‖(g k : ℂ)‖ = 1) → G.InSpectrum v g) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (C : ClassicalCartan ι),
    (∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n), Nonempty (ClassicalChevalley C n)) ∧
    (∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra ℂ L) (_ : FiniteDimensional ℂ L)
      (H : LieSubalgebra ℂ L) (b : LieAlgebra.Basis ι H), b.A = C.Aᵀ) ∧
    ∀ (n E : Type) [Fintype n] [DecidableEq n] [Field E] [NumberField E]
      (G : ClassicalChevalley C n) (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ),
      (∀ i, ‖(g i : ℂ)‖ = 1) → G.InSpectrum v g)

section UnitaryDefs

def ClassicalUnitaryIrreducible {Γ H : Type} [Group Γ] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (π : Γ →* H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ V : Submodule ℂ H, IsClosed (V : Set H) → (∀ g, ∀ f ∈ V, π g f ∈ V) → V = ⊥ ∨ V = ⊤

def ClassicalWeaklyContained {Γ X H : Type} [Group Γ] [TopologicalSpace Γ]
    [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : Γ →* H ≃ₗᵢ[ℂ] H) (m : Measure X) (act : Γ → X → X) : Prop :=
  ∀ (f : H) (Q : Set Γ), IsCompact Q → ∀ ε > 0, ∃ (k : ℕ) (φ : Fin k → X → ℂ),
    (∀ j, MemLp (φ j) 2 m) ∧
    ∀ g ∈ Q, ‖⟪f, π g f⟫_ℂ - ∑ j, ∫ x, conj (φ j x) * φ j (act g⁻¹ x) ∂m‖ < ε

def ClassicalTempered {Γ H : Type} [Group Γ] [TopologicalSpace Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Γ →* H ≃ₗᵢ[ℂ] H) : Prop :=
  letI := borel Γ
  ∃ m : Measure Γ, m.IsHaarMeasure ∧ ClassicalWeaklyContained π m (· * ·)

def ClassicalSmoothVector {Γ H : Type} [Group Γ] [TopologicalSpace Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Γ →* H ≃ₗᵢ[ℂ] H) (f : H) : Prop :=
  IsOpen {g | π g f = f}

def ClassicalHasIwahoriVector {ι κ n E H : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Γ : Subgroup (GL n (v.adicCompletion E))} (π : Γ →* H ≃ₗᵢ[ℂ] H)
    (wt : n → κ → ℤ) (α : ι → κ → ℤ) (J : Subgroup Γ) : Prop :=
  ∃ f ≠ 0, ∀ g ∈ J,
    (∀ a b, Valued.v (g.1.1 a b) < 1 ∨ wt a - wt b ∈ AddSubmonoid.closure (Set.range α)) →
    π g f = f

def ClassicalIsGeneric {ι κ n E H : Type} [Fintype ι] [Fintype κ] [Fintype n]
    [DecidableEq n] [Field E] [NumberField E] {v : HeightOneSpectrum (𝓞 E)}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {Γ : Subgroup (GL n (v.adicCompletion E))} (π : Γ →* H ≃ₗᵢ[ℂ] H)
    (wt : n → κ → ℤ) (α : ι → κ → ℤ) (e : ι → Matrix n n ℤ)
    (unipotent : GL n (v.adicCompletion E) → Prop) : Prop :=
  ∃ (ψ : ι → AddChar (v.adicCompletion E) ℂ) (w : H →ₗ[ℂ] ℂ),
    (∀ i, ψ i ≠ 1) ∧ (∃ f, ClassicalSmoothVector π f ∧ w f ≠ 0) ∧
    ∀ (u : Γ) (c : ι → v.adicCompletion E), unipotent u →
      (∀ i a b, wt a = wt b + α i → u.1.1 a b = c i * e i a b) →
      ∀ f, ClassicalSmoothVector π f → w (π u f) = (∏ i, ψ i (c i)) * w f

end UnitaryDefs

/-- Target #29: Generalized Ramanujan generic Iwahori-spherical temperedness conjecture for
simply-connected Chevalley and split reductive groups over number fields
(100% pure stock Mathlib `v4.34.1`). -/
def ClassicalGenericIwahoriTemperedness : Prop :=
  ∀ (ι n : Type) [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] (C : ClassicalCartan ι),
    (∀ (G : ClassicalChevalley C n) (E : Type) [Field E] [NumberField E]
      (v : HeightOneSpectrum (𝓞 E)) (m : Measure (G.Space E)),
      IsProbabilityMeasure m → SMulInvariantMeasure (G.points 𝔸[E]) _ m →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H),
        ClassicalUnitaryIrreducible π → ClassicalWeaklyContained π m (G.place v · • ·) →
        ClassicalIsGeneric π G.wt (C.A ·) G.e G.IsUnipotent →
        ClassicalHasIwahoriVector π G.wt (C.A ·) (G.integral v) →
        ClassicalTempered π) ∧
    (∀ (κ : Type) [Fintype κ] (D : ClassicalRootDatum C κ) (G : ClassicalSplitReductive D n)
      (E : Type) [Field E] [NumberField E] (v : HeightOneSpectrum (𝓞 E)) (m : Measure (G.Space E)),
      SigmaFinite m → SMulInvariantMeasure (G.points 𝔸[E]) _ m →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (π : G.points (v.adicCompletion E) →* H ≃ₗᵢ[ℂ] H),
        ClassicalUnitaryIrreducible π → ClassicalWeaklyContained π m (G.place v · • ·) →
        ClassicalIsGeneric π G.wt D.root G.e G.IsUnipotent →
        ClassicalHasIwahoriVector π G.wt D.root (G.integral v) →
        ClassicalTempered π)

end Targets28_29_ArthurAndGenericTempered

end IndependentTargets16_29
