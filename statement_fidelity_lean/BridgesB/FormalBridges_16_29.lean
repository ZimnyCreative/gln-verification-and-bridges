import Challenge
import BridgesB.IndependentTargets_16_29

/-!
# Kernel-Checked Statement-Fidelity Bridges for `constantterm/gln` Theorems `#16–#29`

This file imports BOTH `Challenge` (whose theorem types match `gln_repo/Results/{Main,Definitions,Beyond}.lean`
character-for-character and are enforced by `comparator.json` with `permitted_axioms = [propext, Quot.sound, Classical.choice]`)
and our clean-room stock-Mathlib targets `BridgesB.IndependentTargets_16_29`.

**Axiom Hygiene:** Because `Challenge.lean` proves `Results.*` via `sorry`, every bridge theorem below
takes `(h : type_of% @Results.<thm>)` as an explicit hypothesis (never referencing `Results.<thm>`'s proof body).
Standalone clause-level `↔` bridges (and `bridge_19_all_eight_classical_forms`) depend strictly on a subset of
`{propext, Quot.sound, Classical.choice}` (`0` `sorryAx`) even against `Challenge.olean`, while full-signature
`SolType_*` bridges carry `sorryAx` against `Challenge.olean` SOLELY through `Challenge.lean` helper stub lemmas
referenced inside `SolType_*` hypothesis types (`100%` of which are verified in `comparator.json` and `0`-`sorry`
in `gln_repo`, with `0` `sorryAx` anywhere in `BridgesB`; see `AxiomOriginAudit_All29.lean`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 2
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormalBridges16_29

open IndependentTargets16_29
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Filter Topology
open Polynomial Matrix MeasureTheory UpperHalfPlane CongruenceSubgroup Laplacian

/-! ## Exact Solution-Type Aliases (`type_of% @Results.*`) -/

abbrev SolType_words : Prop := type_of% @Results.words
abbrev SolType_weights_zero_one_iff_abelian_varieties : Prop :=
  type_of% @Results.weights_zero_one_iff_abelian_varieties
abbrev SolType_hasse_weil_smooth_proper : Prop := type_of% @Results.hasse_weil_smooth_proper
abbrev SolType_section_conjecture_theorem : Prop := type_of% @Results.section_conjecture_theorem
abbrev SolType_p_curvature_theorem : Prop := type_of% @Results.p_curvature_theorem
abbrev SolType_ramanujan : Prop := type_of% @Results.ramanujan
abbrev SolType_riemannForMotives : Prop := type_of% @Results.riemannForMotives
abbrev SolType_automorphyOfMotives : Prop := type_of% @Results.automorphyOfMotives
abbrev SolType_grandRiemann : Prop := type_of% @Results.grandRiemann
abbrev SolType_eigenvalueOneQuarter : Prop := type_of% @Results.eigenvalueOneQuarter
abbrev SolType_points_are_zeros_definition : Prop := type_of% @Results.points_are_zeros_definition
abbrev SolType_shtukas_definition : Prop := type_of% @Results.shtukas_definition
abbrev SolType_periodRings : Prop := type_of% @Results.periodRings
abbrev SolType_arthurForm : Prop := type_of% @Results.arthurForm
abbrev SolType_genericTempered : Prop := type_of% @Results.genericTempered

/-! ## Totalization Sealing & Non-Vacuity Discharge (`Results.words`) -/

theorem totalization_sealing_llc_and_words (hw : SolType_words) :
    (∃ a ε rec, LocalCorrespondence.IsLocalLanglandsData a ε rec) ∧
    AutomorphicRepresentationsGL.IsRecs AutomorphicRepresentationsGL.rec' ∧
    (∀ (F : Type) [Field F] [NumberField F],
      ∃ (k : CharactersWithLocalConditions.Fld) (_ : NumberField k), Nonempty (k ≃+* F)) :=
  ⟨hw.2.1.2.2.1, hw.1.1, fun F _ _ => hw.2.2.2.1.1.1 F⟩

/-! ## Theorem #16: `Results.weights_zero_one_iff_abelian_varieties` -/
section Bridge16

open MonObj in
private def avToChallenge {K : Type} [Field K] (A : ClassicalAbelianVariety K) :
    MainClauses.AbelianCuspForms.AbelianVariety K :=
  ⟨A.X⟩

open MonObj in
private def tateToChallenge {K L : Type} [Field K] [Field L] [Algebra K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {A : ClassicalAbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}
    (S : ClassicalTateModule A ρ) :
    MainClauses.AbelianCuspForms.TateModule (avToChallenge A) ρ where
  point := S.point
  point_add := S.point_add
  range := S.range
  kernel := S.kernel
  galois := S.galois

open MonObj in
private def tateFromChallenge {K L : Type} [Field K] [Field L] [Algebra K L]
    {ℓ : ℕ} [Fact ℓ.Prime] {V : Type} [AddCommGroup V] [Module ℚ_[ℓ] V]
    {A : ClassicalAbelianVariety K} {ρ : Representation ℚ_[ℓ] Gal(L/K) V}
    (S : MainClauses.AbelianCuspForms.TateModule (avToChallenge A) ρ) :
    ClassicalTateModule A ρ where
  point := S.point
  point_add := S.point_add
  range := S.range
  kernel := S.kernel
  galois := S.galois

theorem bridge_16_faltings_direct (h : MainClauses.AbelianCuspForms.CitedAbelianVarietyFacts) :
    ClassicalFaltingsTheorems := by
  intro K _ _ A
  have hcited := h K (avToChallenge A)
  refine ⟨?_, ?_, ?_⟩
  · rcases hcited.homology with ⟨g, r, hdim, hℓ⟩
    refine ⟨g, r, hdim, fun ℓ _ => ?_⟩
    rcases hℓ ℓ with ⟨ρ, S, hcont, hind⟩
    exact ⟨ρ, tateFromChallenge S, hcont, hind⟩
  · intro ℓ _ n ρ S
    exact hcited.semisimple (tateToChallenge S)
  · intro ℓ _ n ρ S u hcomm
    exact hcited.tate (tateToChallenge S) u hcomm

theorem bridge_16_faltings_theorems (h : SolType_weights_zero_one_iff_abelian_varieties) :
    ClassicalFaltingsTheorems :=
  bridge_16_faltings_direct h.2.2.2.2.1

theorem bridge_16_nonvacuity_weight_zero_one_example
    (hw : SolType_words) (h : SolType_weights_zero_one_iff_abelian_varieties) :
    ∀ (F : Type) [Field F] [NumberField F],
      ∃ (n : ℕ) (π : AutomorphicRepresentation.Rep F n),
        π.Cuspidal ∧ π.HasCentralExponent₃ (-1 / 2) := by
  rcases hw.2.1.2.2.1 with ⟨a, ε, rec, hllc⟩
  intro F _ _
  rcases (h.2.1 a ε rec hllc F).2.1 with ⟨n, ψ, π, hcusp, _, hexp, _⟩
  exact ⟨n, π, hcusp, hexp⟩

end Bridge16

/-! ## Theorem #17: `Results.hasse_weil_smooth_proper` -/
section Bridge17

theorem bridge_17_smooth_projective_weil_conjectures_and_good_reduction
    (hw : SolType_words) (h : SolType_hasse_weil_smooth_proper) :
    ClassicalSmoothProjectiveWeilConjecturesAndGoodReduction := by
  rcases hw.2.1.2.2.1 with ⟨a, ε, rec, hllc⟩
  intro F _ _ X f d hf
  rcases h.1 a ε rec hllc F X f d hf with ⟨b, P, hweil, _⟩
  refine ⟨b, P, hweil.good, hweil.above, ?_, hweil.dual, ?_⟩
  · intro i v hv
    exact ⟨(hweil.monic i v hv).1, (hweil.monic i v hv).2, hweil.pure i v hv⟩
  · intro v Y f₀ hmod m K' _ e hcard
    exact hweil.count v Y f₀ hmod m K' e hcard

theorem bridge_17_variety_base_change (h : SolType_hasse_weil_smooth_proper) :
    ∀ (k : CharactersWithLocalConditions.Fld) (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (d : ℕ),
      ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d f →
      ReciprocityAllWeights.EtaleCohomologyOfVarieties.IsVariety d
        (CategoryTheory.Limits.pullback.snd f
          (UnitarySimilitudeShimura.spectrumMap₂ (algebraMap k CharactersWithLocalConditions.Qb))) :=
  h.2.2.2.2

end Bridge17

/-! ## Theorem #18: `Results.section_conjecture_theorem` -/
section Bridge18

private def secToChallenge {K : Type} [Field K] {X : Over (Spec (.of K))}
    {ξ : ClassicalGeomPoint X} (s : ClassicalSection ξ) :
    SectionsAndComplements.Section ξ where
  toHom := s.toHom
  above := s.above

private def secFromChallenge {K : Type} [Field K] {X : Over (Spec (.of K))}
    {ξ : ClassicalGeomPoint X} (s : SectionsAndComplements.Section ξ) :
    ClassicalSection ξ where
  toHom := s.toHom
  above := s.above

private def secQuotEquiv {K : Type} [Field K] {X : Over (Spec (.of K))}
    (ξ : ClassicalGeomPoint X) :
    Quot (SectionsAndComplements.Section.IsGeometricallyConjugate (ξ := ξ)) ≃
      Quot (ClassicalSection.IsGeomConjugate (ξ := ξ)) where
  toFun := Quot.lift (fun s => Quot.mk _ (secFromChallenge s)) (fun _ _ h => Quot.sound h)
  invFun := Quot.lift (fun s => Quot.mk _ (secToChallenge s)) (fun _ _ h => Quot.sound h)
  left_inv q := Quot.inductionOn q fun _ => rfl
  right_inv q := Quot.inductionOn q fun _ => rfl

theorem bridge_18_section_conjecture_iff :
    SectionsAndComplements.SectionConjecture ↔ ClassicalGrothendieckSectionConjecture := by
  constructor
  · intro h K _ _ X _ _ _ hg
    have hc := h K X hg
    refine ⟨hc.basePoint, hc.projection, ?_, ?_⟩
    · intro ξ
      have heq := hc.equivalence ξ
      exact ⟨fun s => heq.refl (secToChallenge s),
        fun {s t} hst => heq.symm (x := secToChallenge s) (y := secToChallenge t) hst,
        fun {s t u} hst htu =>
          heq.trans (x := secToChallenge s) (y := secToChallenge t) (z := secToChallenge u) hst htu⟩
    · intro ξ
      rcases hc.bijection ξ with ⟨e, he⟩
      refine ⟨e.trans (secQuotEquiv ξ), fun x s => ?_⟩
      change (secQuotEquiv ξ) (e x) = Quot.mk _ s ↔ s.ComesFromPoint x
      have hiff : (secQuotEquiv ξ) (e x) = Quot.mk _ s ↔
          e x = Quot.mk _ (secToChallenge s) := by
        constructor
        · intro h1
          have h2 := congr_arg (secQuotEquiv ξ).symm h1
          rw [Equiv.symm_apply_apply] at h2
          exact h2
        · intro h1
          rw [h1]
          rfl
      exact hiff.trans (he x (secToChallenge s))
  · intro h K _ _ X _ _ _ hg
    rcases h K X hg with ⟨hbp, hpr, heqv, hbij⟩
    refine ⟨hbp, hpr, ?_, ?_⟩
    · intro ξ
      have heq := heqv ξ
      exact ⟨fun s => heq.refl (secFromChallenge s),
        fun {s t} hst => heq.symm (x := secFromChallenge s) (y := secFromChallenge t) hst,
        fun {s t u} hst htu =>
          heq.trans (x := secFromChallenge s) (y := secFromChallenge t) (z := secFromChallenge u) hst htu⟩
    · intro ξ
      rcases hbij ξ with ⟨e, he⟩
      refine ⟨e.trans (secQuotEquiv ξ).symm, fun x s => ?_⟩
      change (secQuotEquiv ξ).symm (e x) = Quot.mk _ s ↔ s.IsSectionOfPoint x
      have hiff : (secQuotEquiv ξ).symm (e x) = Quot.mk _ s ↔
          e x = Quot.mk _ (secFromChallenge s) := by
        constructor
        · intro h1
          have h2 := congr_arg (secQuotEquiv ξ) h1
          rw [Equiv.apply_symm_apply] at h2
          exact h2
        · intro h1
          rw [h1]
          rfl
      exact hiff.trans (he x (secFromChallenge s))

theorem bridge_18_proper_section_conjecture (h : SolType_section_conjecture_theorem) :
    ClassicalGrothendieckSectionConjecture :=
  bridge_18_section_conjecture_iff.1 h.1.1

theorem bridge_18_nonvacuity_genus_ge_two (h : SolType_section_conjecture_theorem) :
    ClassicalGenusGeTwoCurveExistence :=
  h.1.2

theorem bridge_18_birational_section_conjecture_iff :
    SectionsAndComplements.BirationalConjecture ↔ ClassicalBirationalSectionConjecture := by
  constructor
  · intro h K _ _ X _ _ _ _ ι
    have hc := h K X ι
    refine ⟨hc.projection, fun s hs => hc.decomposition ⟨s, hs⟩, fun x => ?_⟩
    rcases hc.existence x with ⟨s, w, hcen, hdec⟩
    exact ⟨s.toHom, w, s.above, hcen, hdec⟩
  · intro h K _ _ X _ _ _ _ ι
    rcases h K X ι with ⟨hpr, hdec, hex⟩
    refine ⟨hpr, fun s => hdec s.toHom s.above, fun x => ?_⟩
    rcases hex x with ⟨s, w, hab, hcen, hdec'⟩
    exact ⟨⟨s, hab⟩, w, hcen, hdec'⟩

theorem bridge_18_birational_section_conjecture (h : SolType_section_conjecture_theorem) :
    ClassicalBirationalSectionConjecture :=
  bridge_18_birational_section_conjecture_iff.1 h.2.1.2

end Bridge18

/-! ## Theorem #19: `Results.p_curvature_theorem` (All 8 Classical Grothendieck Forms!) -/
section Bridge19

private lemma higherMatrix_eq_classical {k : Type} [Field k] {n : ℕ} (q : k[X])
    (A : Matrix (Fin n) (Fin n) k[X]) :
    ∀ m : ℕ, GrothendieckKatz.higherMatrix q A m = classicalHigherMatrix q A m
  | 0 => rfl
  | m + 1 => by simp [GrothendieckKatz.higherMatrix, classicalHigherMatrix, higherMatrix_eq_classical]

private lemma pcurv_higher_eq_classical {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (q : R[X]) (A : Matrix ι ι R[X]) :
    ∀ m : ℕ, PCurvatureTheory.higher q A m = classicalHigherMatrix q A m
  | 0 => rfl
  | m + 1 => by simp [PCurvatureTheory.higher, classicalHigherMatrix, pcurv_higher_eq_classical]

theorem bridge_19_on_line_iff :
    GrothendieckKatz.GrothendieckOnLine ↔ ClassicalGrothendieckPCurvatureOnLine := by
  simp only [GrothendieckKatz.GrothendieckOnLine, ClassicalGrothendieckPCurvatureOnLine,
    higherMatrix_eq_classical]

theorem bridge_19_number_field_ode_iff :
    PCurvatureTheory.Grothendieck ↔ ClassicalGrothendieckNumberFieldODE := by
  simp only [PCurvatureTheory.Grothendieck, ClassicalGrothendieckNumberFieldODE,
    PCurvatureTheory.ZeroCurvature, ClassicalZeroCurvature, pcurv_higher_eq_classical]

theorem bridge_19_field_form_iff :
    PCurvatureTheory.FieldForm ↔ ClassicalGrothendieckFieldForm := by
  simp only [PCurvatureTheory.FieldForm, ClassicalGrothendieckFieldForm,
    PCurvatureTheory.ZeroCurvature, ClassicalZeroCurvature, pcurv_higher_eq_classical]

theorem bridge_19_reduction_form_iff :
    PCurvatureTheory.ReductionForm ↔ ClassicalGrothendieckReductionForm := Iff.rfl

theorem bridge_19_scalar_ode_iff :
    PCurvatureTheory.ScalarForm ↔ ClassicalGrothendieckScalarODE := Iff.rfl

theorem bridge_19_function_field_iff :
    GrothendieckKatz.FunctionField ↔ ClassicalGrothendieckFunctionField := Iff.rfl

theorem bridge_19_in_coordinates_iff :
    GrothendieckKatz.InCoordinates ↔ ClassicalGrothendieckInCoordinates := Iff.rfl

private def affConnToChallenge {k A M : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] (C : ClassicalAffineConnection k A M) :
    GrothendieckKatz.Connection k A M where
  nabla := C.nabla
  leibniz := C.leibniz
  integrable := C.integrable

private def affConnFromChallenge {k A M : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] (C : GrothendieckKatz.Connection k A M) :
    ClassicalAffineConnection k A M where
  nabla := C.nabla
  leibniz := C.leibniz
  integrable := C.integrable

private def modelToChallenge {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (𝓜 : ClassicalSmoothZModel k A) : GrothendieckKatz.Model k A where
  R := 𝓜.R
  B := 𝓜.B
  fg := 𝓜.fg
  smooth := 𝓜.smooth
  injective := 𝓜.injective
  fraction := 𝓜.fraction

private def modelFromChallenge {k A : Type} [Field k] [CommRing A] [Algebra k A]
    (𝓜 : GrothendieckKatz.Model k A) : ClassicalSmoothZModel k A where
  R := 𝓜.R
  B := 𝓜.B
  fg := 𝓜.fg
  smooth := 𝓜.smooth
  injective := 𝓜.injective
  fraction := 𝓜.fraction

private lemma zeroPCurv_iff {k A M : Type} [Field k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module A M] {n : ℕ} (C : ClassicalAffineConnection k A M)
    (e : Module.Basis (Fin n) A M) :
    (affConnToChallenge C).PCurvaturesIn e {0} ↔ C.ZeroPCurvatures e := by
  constructor
  · rintro ⟨𝓜, hmat, p₀, hp⟩
    refine ⟨modelFromChallenge 𝓜, hmat, p₀, fun p hp0 hprime D D' hD hD' hmod => ?_⟩
    rcases hp p hp0 hprime D D' hD hD' hmod with ⟨N, hN, hcurv⟩
    have hN0 : N = 0 := Set.mem_singleton_iff.1 hN
    subst hN0
    intro i j
    rcases hcurv i j with ⟨b, hb, heq⟩
    change C.pCurvature e p D D' i j = (0 : Matrix (Fin n) (Fin n) A) i j + (p : A) * b at heq
    exact ⟨b, hb, by simpa using heq⟩
  · rintro ⟨𝓜, hmat, p₀, hp⟩
    refine ⟨modelToChallenge 𝓜, hmat, p₀, fun p hp0 hprime D D' hD hD' hmod => ?_⟩
    refine ⟨0, Set.mem_singleton 0, fun i j => ?_⟩
    rcases hp p hp0 hprime D D' hD hD' hmod i j with ⟨b, hb, heq⟩
    change (affConnToChallenge C).pCurvature e p D D' i j = (p : A) * b at heq
    exact ⟨b, hb, by simpa using heq⟩

private def bundleConnToChallenge {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
    {E : X.Modules} (C : ClassicalBundleConnection k E) :
    GrothendieckKatz.BundleConnection k E where
  onAffine U hU := affConnToChallenge (C.onAffine U hU)
  restrict := C.restrict

private def bundleConnFromChallenge {k : Type} [Field k] {X : Scheme.{0}} [X.Over (Spec (.of k))]
    {E : X.Modules} (C : GrothendieckKatz.BundleConnection k E) :
    ClassicalBundleConnection k E where
  onAffine U hU := affConnFromChallenge (C.onAffine U hU)
  restrict := C.restrict

theorem bridge_19_geometric_schemes_iff :
    GrothendieckKatz.GrothendieckConjecture ↔ ClassicalGrothendieckGeometricSchemes := by
  constructor
  · intro h k _ _ X _ _ _ E _ _ C
    have hc := h k X E (bundleConnToChallenge C)
    constructor
    · rintro ⟨U, hU, n, e, hne, hzc⟩
      exact hc.1 ⟨U, hU, n, e, hne, (zeroPCurv_iff (C.onAffine U hU) e).2 hzc⟩
    · intro htriv
      rcases hc.2 htriv with ⟨U, hU, n, e, hne, hzc⟩
      exact ⟨U, hU, n, e, hne, (zeroPCurv_iff (C.onAffine U hU) e).1 hzc⟩
  · intro h k _ _ X _ _ _ E _ _ C
    have hc := h k X E (bundleConnFromChallenge C)
    constructor
    · rintro ⟨U, hU, n, e, hne, hzc⟩
      exact hc.1 ⟨U, hU, n, e, hne, (zeroPCurv_iff (affConnFromChallenge (C.onAffine U hU)) e).1 hzc⟩
    · intro htriv
      rcases hc.2 htriv with ⟨U, hU, n, e, hne, hzc⟩
      exact ⟨U, hU, n, e, hne, (zeroPCurv_iff (affConnFromChallenge (C.onAffine U hU)) e).2 hzc⟩

theorem bridge_19_all_eight_classical_forms (h : SolType_p_curvature_theorem) :
    ClassicalGrothendieckGeometricSchemes ∧
    ClassicalGrothendieckFunctionField ∧
    ClassicalGrothendieckInCoordinates ∧
    ClassicalGrothendieckPCurvatureOnLine ∧
    ClassicalGrothendieckNumberFieldODE ∧
    ClassicalGrothendieckFieldForm ∧
    ClassicalGrothendieckReductionForm ∧
    ClassicalGrothendieckScalarODE :=
  ⟨bridge_19_geometric_schemes_iff.1 h.1,
   bridge_19_function_field_iff.1 h.2.2.1.1,
   bridge_19_in_coordinates_iff.1 h.2.2.1.2,
   bridge_19_on_line_iff.1 h.2.2.2.1,
   bridge_19_number_field_ode_iff.1 h.2.2.2.2.1.1,
   bridge_19_field_form_iff.1 h.2.2.2.2.1.2.1,
   bridge_19_reduction_form_iff.1 h.2.2.2.2.1.2.2.1,
   bridge_19_scalar_ode_iff.1 h.2.2.2.2.1.2.2.2⟩

end Bridge19

/-! ## Theorem #20: `Results.ramanujan` (Alias of `#3` + Classical Selberg `λ₁ ≥ 1/4` on `Γ₀(N)`) -/
section Bridge20

theorem bridge_20_eq_ramanujan_selberg :
    SolType_ramanujan ↔ type_of% @Results.ramanujan_selberg := Iff.rfl

theorem bridge_20_classical_selberg_one_quarter_gamma0 (h : SolType_ramanujan) :
    ClassicalSelbergOneQuarterGamma0 := by
  intro N hN χ μ f hf hfne
  have hsel := h.2.2.2.2.2
  have hhyp := (hsel.1 ℚ).2.1
  have hrat := hsel.2 N hN
  have hmaass_ch : MainClauses.ArithmeticGeometry.Congruence.IsMaassForm 0 χ μ f :=
    { smooth := hf.smooth
      laplace := fun z => by
        simpa using hf.laplace z
      modular := fun γ hγ z => by
        simpa using hf.modular γ hγ z
      growth := hf.growth
      cuspidal := fun γ z => by
        simpa using hf.cuspidal γ z }
  have hform := (hrat.forms 0 χ μ f).1.1 hmaass_ch
  have hmaass1 := hform.maass 1
  have hne1 : MainClauses.ArithmeticGeometry.Congruence.family f 1 ≠ 0 := by
    have hfz : ∃ z : ℍ, f z ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hfne (funext hall)
    rcases hfz with ⟨z, hz⟩
    let p : MainClauses.ArithmeticGeometry.Congruence.Pt ℚ :=
      ((fun _ => z.re, fun _ => 0), fun _ => z.im)
    have hp_up : p ∈ MainClauses.ArithmeticGeometry.Congruence.upper := fun _ => z.im_pos
    intro hzero
    have hval := congr_fun hzero p
    simp only [Pi.zero_apply, MainClauses.ArithmeticGeometry.Congruence.family, hp_up, ↓reduceIte] at hval
    have hnorm1 : FractionalIdeal.absNorm
        ((1 : MainClauses.ArithmeticGeometry.Congruence.Ideals ℚ).val) = 1 :=
      FractionalIdeal.absNorm_one
    rw [hnorm1] at hval
    have harg : ((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (1 : ℕ) = (z : ℂ) := by
      rw [Nat.cast_one, div_one]
      exact Complex.re_add_im (z : ℂ)
    have hof : UpperHalfPlane.ofComplex (z : ℂ) = z :=
      UpperHalfPlane.ofComplex.right_inv (Set.mem_univ z)
    change f (UpperHalfPlane.ofComplex (((z.re : ℂ) + (z.im : ℂ) * Complex.I) / (1 : ℕ))) = 0 at hval
    rw [harg, hof] at hval
    exact hz hval
  have hreal := (hhyp.real (fun _ => 0) (fun _ => μ)
    (MainClauses.ArithmeticGeometry.Congruence.family f 1)
    ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩ hmaass1).1 hne1
  rcases hreal with hge | ⟨l, hl2, hl0, _, _⟩
  · exact hge
  · simp only [abs_zero] at hl0
    omega

theorem bridge_20_nonvacuity_eigenform_exists (h : SolType_ramanujan) :
    ∀ (F : Type) [Field F] [NumberField F]
      (k : MainClauses.ArithmeticGeometry.FlathDecomposition.RealPlace F → ℤ),
      ∃ (𝔫 : Ideal (𝓞 F)) (χ : Ideal (𝓞 F) →* ℂ) (μ : InfinitePlace F → ℂ)
        (f : MainClauses.ArithmeticGeometry.Congruence.Ideals F →
          MainClauses.ArithmeticGeometry.Congruence.Pt F → ℂ)
        (b : RamanujanSelberg.Pl F → ℂ),
        MainClauses.ArithmeticGeometry.Congruence.IsEigenform 𝔫 χ k μ f b :=
  fun F _ _ k => (h.2.2.2.2.2.1 F).2.2.2 k

end Bridge20

/-! ## Theorems #21 & #22: `Results.riemannForMotives` & `Results.automorphyOfMotives` -/
section Bridges21_22

theorem bridge_21_exact_rollup :
    SolType_riemannForMotives ↔
      (type_of% @Results.purity_and_riemann_hypothesis) ∧
      (type_of% @Results.galois_to_automorphic) ∧
      (type_of% @Results.hasse_weil_smooth_proper) := Iff.rfl

theorem bridge_21_smooth_projective_weil_and_good_reduction
    (hw : SolType_words) (h : SolType_riemannForMotives) :
    ClassicalSmoothProjectiveWeilConjecturesAndGoodReduction :=
  bridge_17_smooth_projective_weil_conjectures_and_good_reduction hw h.2.2

theorem bridge_21_hasse_weil_true_factors (h : SolType_riemannForMotives) :
    FontaineMazurTheory.HasseWeilWithTrueFactors :=
  h.1.2.1

theorem bridge_22_exact_rollup :
    SolType_automorphyOfMotives ↔
      (type_of% @Results.galois_to_automorphic) ∧
      (type_of% @Results.hasse_weil_smooth_proper) := Iff.rfl

theorem bridge_22_smooth_projective_weil_and_good_reduction
    (hw : SolType_words) (h : SolType_automorphyOfMotives) :
    ClassicalSmoothProjectiveWeilConjecturesAndGoodReduction :=
  bridge_17_smooth_projective_weil_conjectures_and_good_reduction hw h.2

end Bridges21_22

/-! ## Theorem #23: `Results.grandRiemann` -/
section Bridge23

theorem bridge_23_exact_rollup :
    SolType_grandRiemann ↔
      (type_of% @Results.riemann_hypothesis_standard_and_pairs) ∧
      (type_of% @Results.riemann_hypothesis_automorphic_and_sato_tate) := Iff.rfl

theorem bridge_23_riemann_hypothesis_direct :
    _root_.RiemannHypothesis ↔ ClassicalRiemannHypothesis := Iff.rfl

theorem bridge_23_classical_riemann_hypothesis (h : SolType_grandRiemann) :
    ClassicalRiemannHypothesis :=
  h.1.2.2.2.2

theorem bridge_23_completed_zeta_rh (h : SolType_grandRiemann) :
    ∀ s : ℂ, s ≠ 0 → s ≠ 1 → completedRiemannZeta s = 0 → s.re = 1 / 2 :=
  classicalRiemannHypothesis_implies_completed_zeros (bridge_23_classical_riemann_hypothesis h)

theorem bridge_23_nonvacuity_llc_discharged (hw : SolType_words) (h : SolType_grandRiemann) :
    ∃ (ε : LocalCorrespondence.EpsilonFactorFunction) (rec : LocalCorrespondence.Rec),
      ∀ (F : Type) [Field F] [NumberField F],
        MainClauses.ArithmeticGeometry.Model.GrandRiemann ε rec F := by
  rcases hw.2.1.2.2.1 with ⟨a, ε, rec, hllc⟩
  exact ⟨ε, rec, fun F _ _ => (h.1.1 a ε rec hllc F).1⟩

end Bridge23

/-! ## Theorem #24: `Results.eigenvalueOneQuarter` -/
section Bridge24

theorem bridge_24_exact_rollup :
    SolType_eigenvalueOneQuarter ↔
      (type_of% @Results.eigenvalue_one_quarter_implies_artin) ∧
      (type_of% @Results.artin_type_implies_artin) := Iff.rfl

theorem bridge_24_maass_one_quarter_iff :
    Quarter.EigenvaluesAreAlgebraic ↔ ClassicalMaassOneQuarterAlgebraicEigenvalues := by
  constructor
  · intro h N χ f a hN hf hfne hecke n hn
    exact h N χ f a hN ⟨hf.smooth, hf.automorphic, hf.bounded, hf.cuspidal, hf.eigenvalue⟩
      hfne hecke n hn
  · intro h N χ f a hN hf hfne hecke n hn
    exact h N χ f a hN ⟨hf.smooth, hf.automorphic, hf.bounded, hf.cuspidal, hf.eigenvalue⟩
      hfne hecke n hn

theorem bridge_24_maass_one_quarter_algebraic (h : SolType_eigenvalueOneQuarter) :
    ClassicalMaassOneQuarterAlgebraicEigenvalues :=
  bridge_24_maass_one_quarter_iff.1 h.1.1

theorem bridge_24_fontaine_mazur_finite_inertia_iff :
    FontaineMazurTheory.WeightZeroImpliesFiniteImage ↔
      ClassicalFontaineMazurFiniteInertiaFiniteness := Iff.rfl

theorem bridge_24_fontaine_mazur_finite_inertia (h : SolType_eigenvalueOneQuarter) :
    ClassicalFontaineMazurFiniteInertiaFiniteness :=
  bridge_24_fontaine_mazur_finite_inertia_iff.1 h.2.2.2.2

end Bridge24

/-! ## Theorems #25 & #26: Internal Framework Exports (Non-Vacuity & Stock-Mathlib Projections) -/
section Bridges25_26

theorem bridge_25_hard_example_nonvacuity (h : SolType_points_are_zeros_definition) :
    GaussianFoundations.Points.HardExampleExists :=
  h.2.2.1

theorem bridge_25_completed_zeta_order_link (h : SolType_points_are_zeros_definition) :
    ∀ (k : Type) [Field k] [GaussianFoundations.Points.Ground k] [CharZero k]
      (L : GaussianFoundations.Lin) [GaussianFoundations.World L]
      [GaussianFoundations.Sheaves L] [GaussianFoundations.Places L]
      [GaussianFoundations.Integers.Large L] [Module k L.M]
      [GaussianFoundations.Points.Scalars k L] (Θ : GaussianFoundations.Integers.Theta L)
      (Z : GaussianFoundations.Flow) (N : GaussianFoundations.Integers.Cover Θ Z),
      Z.Lie → GaussianFoundations.Points.Hard L →
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (h1 : GaussianFoundations.Points.H1 k N H) (s : ℂ),
        h1.eigen s = analyticOrderNatAt completedRiemannZeta s :=
  fun k _ _ _ L _ _ _ _ _ _ Θ Z N hLie hHard H _ _ h1 s =>
    (h.2.1 k L Θ Z N hLie hHard H h1).zeta s

theorem bridge_26_shtukas_nonvacuity_and_filter_nebot (h : SolType_shtukas_definition) :
    (∃ B : AbelianMotives.Base, B.R.curve.square.thin.NeBot) ∧
    (∀ B : AbelianMotives.Base, B.R.curve.square.thin.NeBot) := by
  rcases h.1 with ⟨_, B, _, _, _, _, _, _, _⟩
  exact ⟨⟨B, (h.2 B).2⟩, fun B' => (h.2 B').2⟩

end Bridges25_26

/-! ## Theorem #27: `Results.periodRings` -/
section Bridge27

theorem bridge_27_fontaine_period_ring_axioms (h : SolType_periodRings) :
    ∀ (p : ℕ) [Fact p.Prime], ClassicalFontainePeriodRingAxioms p := by
  intro p _
  rcases h.1 p with ⟨_, _, hLaws, hCris, hConst, hReg⟩
  refine ⟨PadicHodge.Bcris p, PadicHodge.Bst p, PadicHodge.BdRPlus p, PadicHodge.BdR p,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    (MainClauses.ArithmeticGeometry.Ring.crisToSt p).toRingHom,
    (MainClauses.ArithmeticGeometry.Ring.crisToDeRham p).toRingHom,
    (MainClauses.ArithmeticGeometry.Ring.semistableRingToDeRhamRing p).toRingHom,
    (PadicHodge.φS (p := p)).toRingHom, (PadicHodge.BstMonodromy (p := p)).toAddMonoidHom,
    fun g => (PadicHodge.σS (p := p) g).toRingHom,
    fun g => (PadicHodge.σD (p := p) g).toRingHom,
    PadicHodge.thD p, PadicHodge.W.fZ p,
    MainClauses.ArithmeticGeometry.Ring.crisPlus p (PadicHodge.tC p),
    hLaws.deRham.1, hLaws.deRham.2.1, hLaws.deRham.2.2.1, hLaws.deRham.2.2.2.1,
    hLaws.deRham.2.2.2.2.1, (hLaws.section_ (PadicHodge.W.fZ p)).2 rfl,
    hLaws.action_deRham.2.2, hConst.deRham,
    hLaws.mono_exact.1, hLaws.mono_exact.2.1, hLaws.mono_exact.2.2,
    hReg.1, hCris.injective.2, hCris.phi_injective, hLaws.toDeRham_cris.2,
    hLaws.mono_phi, hLaws.act_one, hLaws.act_mul, hLaws.act_phi, hLaws.act_mono,
    hLaws.toDeRham_act⟩

theorem bridge_27_functors_projection (h : SolType_periodRings) :
    MainClauses.ArithmeticGeometry.Ring.Functors :=
  h.2

end Bridge27

/-! ## Theorems #28 & #29: `Results.arthurForm` & `Results.genericTempered` (EXACT `↔`!) -/
section Bridges28_29

open scoped AdeleRing

private def cartanToChallenge {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ClassicalCartan ι) : ArthurParameters.Cartan ι :=
  ⟨C.A, C.finite⟩

private def cartanFromChallenge {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ArthurParameters.Cartan ι) : ClassicalCartan ι :=
  ⟨C.A, C.finite⟩

private def chevalleyToChallenge {ι n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {C : ClassicalCartan ι} (G : ClassicalChevalley C n) :
    ArthurParameters.Chevalley (cartanToChallenge C) n where
  wt := G.wt
  span_wt := G.span_wt
  e := G.e
  f := G.f
  wt_e := G.wt_e
  wt_f := G.wt_f
  lie := G.lie
  dvd_e := G.dvd_e
  dvd_f := G.dvd_f
  exists_form := G.exists_form

private def chevalleyFromChallenge {ι n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] {C : ArthurParameters.Cartan ι}
    (G : ArthurParameters.Chevalley C n) :
    ClassicalChevalley (cartanFromChallenge C) n where
  wt := G.wt
  span_wt := G.span_wt
  e := G.e
  f := G.f
  wt_e := G.wt_e
  wt_f := G.wt_f
  lie := G.lie
  dvd_e := G.dvd_e
  dvd_f := G.dvd_f
  exists_form := G.exists_form

private def datumToChallenge {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : ClassicalCartan ι} (D : ClassicalRootDatum C κ) :
    ArthurParameters.Datum (cartanToChallenge C) κ where
  root := D.root
  coroot := D.coroot
  pairing := D.pairing

private def datumFromChallenge {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {C : ArthurParameters.Cartan ι} (D : ArthurParameters.Datum C κ) :
    ClassicalRootDatum (cartanFromChallenge C) κ where
  root := D.root
  coroot := D.coroot
  pairing := D.pairing

private def splitToChallenge {ι κ n : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype n] [DecidableEq n] {C : ClassicalCartan ι} {D : ClassicalRootDatum C κ}
    (G : ClassicalSplitReductive D n) :
    ArthurParameters.Split (datumToChallenge D) n where
  wt := G.wt
  span_wt := G.span_wt
  e := G.e
  f := G.f
  wt_e := G.wt_e
  wt_f := G.wt_f
  lie := G.lie
  dvd_e := G.dvd_e
  dvd_f := G.dvd_f
  exists_form := G.exists_form

private def splitFromChallenge {ι κ n : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype n] [DecidableEq n] {C : ArthurParameters.Cartan ι} {D : ArthurParameters.Datum C κ}
    (G : ArthurParameters.Split D n) :
    ClassicalSplitReductive (datumFromChallenge D) n where
  wt := G.wt
  span_wt := G.span_wt
  e := G.e
  f := G.f
  wt_e := G.wt_e
  wt_f := G.wt_f
  lie := G.lie
  dvd_e := G.dvd_e
  dvd_f := G.dvd_f
  exists_form := G.exists_form

private lemma chevalley_points_eq {ι n R : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [CommRing R] {C : ClassicalCartan ι}
    (G : ClassicalChevalley C n) :
    G.points R = (chevalleyToChallenge G).points R := rfl

private lemma split_points_eq {ι κ n R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype n] [DecidableEq n] [CommRing R] {C : ClassicalCartan ι}
    {D : ClassicalRootDatum C κ} (G : ClassicalSplitReductive D n) :
    G.points R = (splitToChallenge G).points R := rfl

private lemma chevalley_place_eq {ι n E : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : ClassicalCartan ι}
    (G : ClassicalChevalley C n) (v : HeightOneSpectrum (𝓞 E)) :
    G.place v = (chevalleyToChallenge G).place v := by
  ext x
  rfl

private lemma split_place_eq {ι κ n E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : ClassicalCartan ι}
    {D : ClassicalRootDatum C κ} (G : ClassicalSplitReductive D n)
    (v : HeightOneSpectrum (𝓞 E)) :
    G.place v = (splitToChallenge G).place v := by
  ext x
  rfl

private lemma chevalley_inSpectrum_iff {ι n E : Type} [Fintype ι] [DecidableEq ι]
    [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : ClassicalCartan ι}
    (G : ClassicalChevalley C n) (v : HeightOneSpectrum (𝓞 E)) (g : ι → ℂˣ) :
    G.InSpectrum v g ↔ (chevalleyToChallenge G).InSpectrum v g := by
  simp only [ClassicalChevalley.InSpectrum, ArthurParameters.Chevalley.InSpectrum,
    chevalley_place_eq]
  rfl

private lemma split_inSpectrum_iff {ι κ n E : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Fintype n] [DecidableEq n] [Field E] [NumberField E] {C : ClassicalCartan ι}
    {D : ClassicalRootDatum C κ} (G : ClassicalSplitReductive D n)
    (v : HeightOneSpectrum (𝓞 E)) (g : κ → ℂˣ) :
    G.InSpectrum v g ↔ (splitToChallenge G).InSpectrum v g := by
  simp only [ClassicalSplitReductive.InSpectrum, ArthurParameters.Split.InSpectrum,
    split_place_eq]
  rfl

theorem bridge_28_arthur_form_iff :
    SolType_arthurForm ↔ ClassicalArthurFormConjecture := by
  constructor
  · rintro ⟨hAR, ⟨hGrp, hGL, hMeas, hSpec⟩, hChev⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro ι n _ _ _ _ C
      have hC := hAR ι n (cartanToChallenge C)
      refine ⟨fun G E _ _ v g hg => hC.1 (chevalleyToChallenge G) E v g
          ((chevalley_inSpectrum_iff G v g).1 hg),
        fun κ _ D G E _ _ v g hg => hC.2 κ (datumToChallenge D) (splitToChallenge G) E v g
          ((split_inSpectrum_iff G v g).1 hg)⟩
    · intro ι κ _ _ _ C D
      rcases hGrp ι κ (cartanToChallenge C) (datumToChallenge D) with ⟨n, hn1, hn2, ⟨G⟩⟩
      exact ⟨n, hn1, hn2, ⟨splitFromChallenge G⟩⟩
    · intro r
      rcases hGL r with ⟨C, D, G, h1, h2, h3⟩
      exact ⟨cartanFromChallenge C, datumFromChallenge D, splitFromChallenge G, h1, h2, h3⟩
    · intro ι κ n _ _ _ _ _ C D G E _ _
      exact hMeas ι κ n (cartanToChallenge C) (datumToChallenge D) (splitToChallenge G) E
    · intro ι κ n _ _ _ _ _ C D G E _ _ v g hg
      exact (split_inSpectrum_iff G v g).2
        (hSpec ι κ n (cartanToChallenge C) (datumToChallenge D) (splitToChallenge G) E v g hg)
    · intro ι _ _ C
      rcases hChev ι (cartanToChallenge C) with ⟨⟨n, hn1, hn2, ⟨G⟩⟩, hdual, hspec⟩
      exact ⟨⟨n, hn1, hn2, ⟨chevalleyFromChallenge G⟩⟩, hdual,
        fun n E _ _ _ _ G v g hg => (chevalley_inSpectrum_iff G v g).2
          (hspec n E (chevalleyToChallenge G) v g hg)⟩
  · rintro ⟨hAR, hGrp, hGL, hMeas, hSpec, hChev⟩
    refine ⟨?_, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · intro ι n _ _ _ _ C
      have hC := hAR ι n (cartanFromChallenge C)
      refine ⟨fun G E _ _ v g hg => hC.1 (chevalleyFromChallenge G) E v g
          ((chevalley_inSpectrum_iff (chevalleyFromChallenge G) v g).2 hg),
        fun κ _ D G E _ _ v g hg => hC.2 κ (datumFromChallenge D) (splitFromChallenge G) E v g
          ((split_inSpectrum_iff (splitFromChallenge G) v g).2 hg)⟩
    · intro ι κ _ _ _ C D
      rcases hGrp ι κ (cartanFromChallenge C) (datumFromChallenge D) with ⟨n, hn1, hn2, ⟨G⟩⟩
      exact ⟨n, hn1, hn2, ⟨splitToChallenge G⟩⟩
    · intro r
      rcases hGL r with ⟨C, D, G, h1, h2, h3⟩
      exact ⟨cartanToChallenge C, datumToChallenge D, splitToChallenge G, h1, h2, h3⟩
    · intro ι κ n _ _ _ _ _ C D G E _ _
      exact hMeas ι κ n (cartanFromChallenge C) (datumFromChallenge D) (splitFromChallenge G) E
    · intro ι κ n _ _ _ _ _ C D G E _ _ v g hg
      exact (split_inSpectrum_iff (splitFromChallenge G) v g).1
        (hSpec ι κ n (cartanFromChallenge C) (datumFromChallenge D) (splitFromChallenge G) E v g hg)
    · intro ι _ _ C
      rcases hChev ι (cartanFromChallenge C) with ⟨⟨n, hn1, hn2, ⟨G⟩⟩, hdual, hspec⟩
      exact ⟨⟨n, hn1, hn2, ⟨chevalleyToChallenge G⟩⟩, hdual,
        fun n E _ _ _ _ G v g hg => (chevalley_inSpectrum_iff (chevalleyFromChallenge G) v g).1
          (hspec n E (chevalleyFromChallenge G) v g hg)⟩

theorem bridge_29_generic_tempered_iff :
    SolType_genericTempered ↔ ClassicalGenericIwahoriTemperedness := by
  constructor
  · intro h ι n _ _ _ _ C
    have hC := h ι n (cartanToChallenge C)
    refine ⟨fun G E _ _ v m hm hinv H _ _ _ π hirr hwk hgen hiw => ?_,
      fun κ _ D G E _ _ v m hm hinv H _ _ _ π hirr hwk hgen hiw => ?_⟩
    · rw [chevalley_place_eq] at hwk
      exact hC.1 (chevalleyToChallenge G) E v m hm hinv H π hirr hwk hgen hiw
    · rw [split_place_eq] at hwk
      exact hC.2 κ (datumToChallenge D) (splitToChallenge G) E v m hm hinv H π hirr hwk hgen hiw
  · intro h ι n _ _ _ _ C
    have hC := h ι n (cartanFromChallenge C)
    refine ⟨fun G E _ _ v m hm hinv H _ _ _ π hirr hwk hgen hiw => ?_,
      fun κ _ D G E _ _ v m hm hinv H _ _ _ π hirr hwk hgen hiw => ?_⟩
    · have hpl : (chevalleyFromChallenge G).place v = G.place v := by ext x; rfl
      have hwk' : ClassicalWeaklyContained (X := (chevalleyFromChallenge G).Space E) π m
          (fun g x => (chevalleyFromChallenge G).place v g • x) := by
        rw [hpl]
        exact hwk
      exact hC.1 (chevalleyFromChallenge G) E v m hm hinv H π hirr hwk' hgen hiw
    · have hpl : (splitFromChallenge G).place v = G.place v := by ext x; rfl
      have hwk' : ClassicalWeaklyContained (X := (splitFromChallenge G).Space E) π m
          (fun g x => (splitFromChallenge G).place v g • x) := by
        rw [hpl]
        exact hwk
      exact hC.2 κ (datumFromChallenge D) (splitFromChallenge G) E v m hm hinv H π hirr hwk' hgen hiw

private lemma single_pow_eq_zero {m : ℕ} (a b : Fin m) (hne : a ≠ b) :
    ∀ k : ℕ, 2 ≤ k → (Matrix.single a b (1 : ℤ)) ^ k = 0
  | 2, _ => by
      rw [sq]
      ext i j
      simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkb : b = k
      · subst hkb
        simp
        exact fun hab _ _ => hne hab
      · simp
        exact fun _ _ _ => hkb
  | k + 3, _ => by
      rw [pow_succ, single_pow_eq_zero a b hne (k + 2) (by omega), zero_mul]

private lemma exp_single_off_diag {r : ℕ} {K : Type} [Field K] (a b : Fin (r + 1)) (hne : a ≠ b)
    (c : K) :
    ArthurParameters.Chevalley.exp (Matrix.single a b (1 : ℤ)) c =
      1 + c • Matrix.single a b (1 : K) := by
  have hr : 2 ≤ Fintype.card (Fin (r + 1)) := by
    rcases r with _ | r'
    · exact False.elim (hne (Fin.ext (by omega)))
    · simp only [Fintype.card_fin]; omega
  unfold ArthurParameters.Chevalley.exp
  have hsplit : Finset.range (Fintype.card (Fin (r + 1))) =
      insert 0 (insert 1 (Finset.Ico 2 (Fintype.card (Fin (r + 1))))) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have htail : ∑ k ∈ Finset.Ico 2 (Fintype.card (Fin (r + 1))),
      c ^ k • ((Matrix.single a b (1 : ℤ)) ^ k).map
        (fun x => ((x / (Nat.factorial k : ℤ) : ℤ) : K)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [single_pow_eq_zero a b hne k (Finset.mem_Ico.1 hk).1]
    ext u v
    simp
  rw [htail, add_zero, pow_zero, one_smul, pow_one, pow_zero, pow_one, Nat.factorial_zero,
    Nat.factorial_one]
  congr 1
  · ext u v; by_cases huv : u = v <;> simp [huv, Matrix.one_apply]
  · congr 1
    ext u v
    by_cases hu : u = a
    · subst hu
      by_cases hv : v = b
      · subst hv; simp
      · simp [Matrix.single_apply]
    · simp [Matrix.single_apply]

/-- Clean-room stock-Mathlib specialization of `#28` (`SplitReductiveGroups.GeneralLinear`)
with ZERO custom `ArthurParameters` scaffolding in the target type. -/
theorem bridge_28_cleanroom_gl_elementary_generation (h : SolType_arthurForm) :
    ClassicalGLElementaryGeneration := by
  intro r K _
  rcases h.2.1.2.1 r with ⟨C, D, G, hgen, hwt, htop⟩
  have hpts := htop K
  rw [eq_top_iff, ← hpts]
  refine Subgroup.closure_mono ?_
  rintro g (⟨z, rfl⟩ | ⟨i, c, hgi⟩)
  · refine Or.inl ⟨z, ?_⟩
    unfold ArthurParameters.Split.torus
    congr 1
    apply MulEquiv.piUnits.injective
    simp only [MulEquiv.apply_symm_apply]
    funext a
    rw [hwt a, Finset.prod_eq_single a]
    · simp
    · intro b _ hba; rw [Pi.single_eq_of_ne hba, zpow_zero]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  · refine Or.inr ⟨i, c, ?_⟩
    rcases hgi with h1 | h2
    · left
      rw [h1, (hgen i).2.2.1]
      exact exp_single_off_diag i.castSucc i.succ (Fin.castSucc_lt_succ.ne) c
    · right
      rw [h2, (hgen i).2.2.2]
      exact exp_single_off_diag i.succ i.castSucc (Fin.castSucc_lt_succ.ne.symm) c

end Bridges28_29

end FormalBridges16_29

/-! ## Axiom Audit Across Every Bridge Theorem (`0` direct `sorryAx` in `BridgesB`; `Challenge.olean` stub provenance verified in `AxiomOriginAudit_All29.lean`) -/
#print axioms FormalBridges16_29.totalization_sealing_llc_and_words
#print axioms FormalBridges16_29.bridge_16_faltings_direct
#print axioms FormalBridges16_29.bridge_16_faltings_theorems
#print axioms FormalBridges16_29.bridge_16_nonvacuity_weight_zero_one_example
#print axioms FormalBridges16_29.bridge_17_smooth_projective_weil_conjectures_and_good_reduction
#print axioms FormalBridges16_29.bridge_17_variety_base_change
#print axioms FormalBridges16_29.bridge_18_section_conjecture_iff
#print axioms FormalBridges16_29.bridge_18_proper_section_conjecture
#print axioms FormalBridges16_29.bridge_18_nonvacuity_genus_ge_two
#print axioms FormalBridges16_29.bridge_18_birational_section_conjecture_iff
#print axioms FormalBridges16_29.bridge_18_birational_section_conjecture
#print axioms FormalBridges16_29.bridge_19_on_line_iff
#print axioms FormalBridges16_29.bridge_19_number_field_ode_iff
#print axioms FormalBridges16_29.bridge_19_field_form_iff
#print axioms FormalBridges16_29.bridge_19_reduction_form_iff
#print axioms FormalBridges16_29.bridge_19_scalar_ode_iff
#print axioms FormalBridges16_29.bridge_19_function_field_iff
#print axioms FormalBridges16_29.bridge_19_in_coordinates_iff
#print axioms FormalBridges16_29.bridge_19_geometric_schemes_iff
#print axioms FormalBridges16_29.bridge_19_all_eight_classical_forms
#print axioms FormalBridges16_29.bridge_20_eq_ramanujan_selberg
#print axioms FormalBridges16_29.bridge_20_classical_selberg_one_quarter_gamma0
#print axioms FormalBridges16_29.bridge_20_nonvacuity_eigenform_exists
#print axioms FormalBridges16_29.bridge_21_exact_rollup
#print axioms FormalBridges16_29.bridge_21_smooth_projective_weil_and_good_reduction
#print axioms FormalBridges16_29.bridge_21_hasse_weil_true_factors
#print axioms FormalBridges16_29.bridge_22_exact_rollup
#print axioms FormalBridges16_29.bridge_22_smooth_projective_weil_and_good_reduction
#print axioms FormalBridges16_29.bridge_23_exact_rollup
#print axioms FormalBridges16_29.bridge_23_riemann_hypothesis_direct
#print axioms FormalBridges16_29.bridge_23_classical_riemann_hypothesis
#print axioms FormalBridges16_29.bridge_23_completed_zeta_rh
#print axioms FormalBridges16_29.bridge_23_nonvacuity_llc_discharged
#print axioms FormalBridges16_29.bridge_24_exact_rollup
#print axioms FormalBridges16_29.bridge_24_maass_one_quarter_iff
#print axioms FormalBridges16_29.bridge_24_maass_one_quarter_algebraic
#print axioms FormalBridges16_29.bridge_24_fontaine_mazur_finite_inertia_iff
#print axioms FormalBridges16_29.bridge_24_fontaine_mazur_finite_inertia
#print axioms FormalBridges16_29.bridge_25_hard_example_nonvacuity
#print axioms FormalBridges16_29.bridge_25_completed_zeta_order_link
#print axioms FormalBridges16_29.bridge_26_shtukas_nonvacuity_and_filter_nebot
#print axioms FormalBridges16_29.bridge_27_fontaine_period_ring_axioms
#print axioms FormalBridges16_29.bridge_27_functors_projection
#print axioms FormalBridges16_29.bridge_28_arthur_form_iff
#print axioms FormalBridges16_29.bridge_28_cleanroom_gl_elementary_generation
#print axioms FormalBridges16_29.bridge_29_generic_tempered_iff
