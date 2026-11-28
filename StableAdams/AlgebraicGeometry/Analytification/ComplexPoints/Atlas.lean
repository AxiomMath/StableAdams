module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Order.CompletePartialOrder
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of a scheme over `ℂ` and their affine charts
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Opposite

namespace StableAdams.AlgebraicPermutativeCategories

/-- `Spec ℂ`. -/
noncomputable abbrev SpecC : Scheme.{0} := Spec (.of ℂ)

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- The complex points
`P(X) = {x : Spec ℂ ⟶ X | s_X ∘ x = 1}`. -/
abbrev Pt : Type := {x : SpecC ⟶ X // x ≫ s = 𝟙 _}

/-- A morphism over `ℂ` acts on points by composition. -/
noncomputable def Pt.map {Y : Scheme.{0}} {t : Y ⟶ SpecC} (f : X ⟶ Y) (hf : f ≫ t = s) : Pt s → Pt t :=
  fun x => ⟨x.1 ≫ f, by rw [Category.assoc, hf, x.2]⟩

/-- The coefficient map `ℂ → Γ(X, U)`. -/
noncomputable def coef (U : X.Opens) : CommRingCat.of ℂ ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of ℂ)).inv ≫ s.appLE ⊤ U le_top

/-- The induced `ℂ`-algebra structure on sections. -/
noncomputable abbrev secAlg (U : X.Opens) : Algebra ℂ Γ(X, U) := (coef s U).hom.toAlgebra

/-- The algebra points of an affine chart ring. -/
abbrev ChartPt (U : X.Opens) := @AffPt Γ(X, U) _ (secAlg s U)

noncomputable instance (U : X.Opens) : TopologicalSpace (ChartPt s U) :=
  @AffPt.instTopologicalSpace _ _ (secAlg s U)

lemma SpecMap_coef {U : X.Opens} (hU : IsAffineOpen U) :
    Spec.map (coef s U) = hU.fromSpec ≫ s := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec s (isAffineOpen_top _) hU le_top,
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  rfl

/-- The underlying ring map of a chart point. -/
abbrev ChartPt.toRingHom {U : X.Opens} (φ : ChartPt s U) : Γ(X, U) →+* ℂ :=
  @AlgHom.toRingHom ℂ Γ(X, U) ℂ _ _ _ (secAlg s U) _ φ

lemma comp_coef {U : X.Opens} (φ : ChartPt s U) :
    coef s U ≫ CommRingCat.ofHom (ChartPt.toRingHom s φ) = 𝟙 _ := by
  ext c
  exact @AlgHom.commutes ℂ Γ(X, U) ℂ _ _ _ (secAlg s U) _ φ c

/-- The affine chart map `P_U ⟶ P(X)`, `φ ↦ Spec φ ⋙ (U ⊆ X)`. -/
noncomputable def chart {U : X.Opens} (hU : IsAffineOpen U) (φ : ChartPt s U) : Pt s :=
  ⟨Spec.map (CommRingCat.ofHom (ChartPt.toRingHom s φ)) ≫ hU.fromSpec, by
    rw [Category.assoc, ← SpecMap_coef, ← Spec.map_comp, comp_coef, Spec.map_id]⟩

lemma chart_injective {U : X.Opens} (hU : IsAffineOpen U) : Function.Injective (chart s hU) := by
  intro φ ψ h
  have := (cancel_mono hU.fromSpec).mp (congrArg Subtype.val h)
  have := congrArg CommRingCat.Hom.hom (Spec.map_injective this)
  exact @AlgHom.coe_ringHom_injective ℂ Γ(X, U) ℂ _ _ _ (secAlg s U) _ _ _ this

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- A ring map `Γ(X,U) → ℂ` compatible with the coefficients is a chart point. -/
def ChartPt.ofRingHom {U : X.Opens} (φ : Γ(X, U) →+* ℂ) (hφ : φ.comp (coef s U).hom = RingHom.id ℂ) :
    ChartPt s U :=
  @AlgHom.mk ℂ Γ(X, U) ℂ _ _ _ (secAlg s U) _ φ (fun c => RingHom.congr_fun hφ c)

@[simp] lemma ChartPt.toRingHom_ofRingHom {U : X.Opens} (φ : Γ(X, U) →+* ℂ)
    (hφ : φ.comp (coef s U).hom = RingHom.id ℂ) :
    ChartPt.toRingHom s (ChartPt.ofRingHom s φ hφ) = φ := rfl

lemma chart_apply_mem {U : X.Opens} (hU : IsAffineOpen U) (φ : ChartPt s U) :
    (chart s hU φ).1 default ∈ U := by
  have : hU.fromSpec (Spec.map (CommRingCat.ofHom (ChartPt.toRingHom s φ)) default) ∈
      Set.range hU.fromSpec := ⟨_, rfl⟩
  rw [hU.range_fromSpec] at this
  exact this

lemma mem_range_chart {U : X.Opens} (hU : IsAffineOpen U) (x : Pt s) :
    x ∈ Set.range (chart s hU) ↔ x.1 default ∈ U := by
  refine ⟨fun ⟨φ, hφ⟩ => hφ ▸ chart_apply_mem s hU φ, fun hx => ?_⟩
  have hr : Set.range x.1 ⊆ Set.range hU.fromSpec := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p default, hU.range_fromSpec]; exact hx
  have : IsOpenImmersion hU.fromSpec := hU.isOpenImmersion_fromSpec
  let y := IsOpenImmersion.lift hU.fromSpec x.1 hr
  have hy : y ≫ hU.fromSpec = x.1 := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective y
  have hcomp : coef s U ≫ ψ = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hψ, SpecMap_coef s hU, ← Category.assoc, hy, x.2, Spec.map_id]
  refine ⟨ChartPt.ofRingHom s ψ.hom (congrArg CommRingCat.Hom.hom hcomp), Subtype.ext ?_⟩
  change Spec.map (CommRingCat.ofHom ψ.hom) ≫ hU.fromSpec = x.1
  rw [CommRingCat.ofHom_hom, hψ, hy]

/-- Restriction of sections is a map of coefficient algebras. -/
lemma coef_comp_res {U W : X.Opens} (h : W ≤ U) :
    coef s U ≫ X.presheaf.map (homOfLE h).op = coef s W := by
  rw [coef, Category.assoc]
  erw [Scheme.Hom.appLE_map]
  rfl

/-- Pullback of chart points along a restriction of sections. -/
noncomputable def ChartPt.res {U W : X.Opens} (h : W ≤ U) (φ : ChartPt s W) : ChartPt s U :=
  ChartPt.ofRingHom s ((ChartPt.toRingHom s φ).comp (X.presheaf.map (homOfLE h).op).hom) (by
    have := congrArg CommRingCat.Hom.hom ((coef_comp_res s h).symm ▸ comp_coef s φ)
    exact this)

lemma continuous_res {U W : X.Opens} (h : W ≤ U) : Continuous (ChartPt.res s h) := by
  rw [@AffPt.continuous_iff _ _ (secAlg s U)]
  intro a
  exact @AffPt.continuous_apply _ _ (secAlg s W) (X.presheaf.map (homOfLE h).op a)

/-- Charts are compatible with restriction to a smaller affine open. -/
lemma chart_res {U W : X.Opens} (hU : IsAffineOpen U) (hW : IsAffineOpen W) (h : W ≤ U)
    (φ : ChartPt s W) : chart s hU (ChartPt.res s h φ) = chart s hW φ := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom ((ChartPt.toRingHom s φ).comp
    (X.presheaf.map (homOfLE h).op).hom)) ≫ hU.fromSpec = Spec.map _ ≫ hW.fromSpec
  rw [← hU.map_fromSpec hW (homOfLE h).op, ← Category.assoc, ← Spec.map_comp]
  rfl

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

lemma toRingHom_res {U W : X.Opens} (h : W ≤ U) (φ : ChartPt s W) (a : Γ(X, U)) :
    ChartPt.toRingHom s (ChartPt.res s h φ) a =
      ChartPt.toRingHom s φ (X.presheaf.map (homOfLE h).op a) := rfl

lemma continuous_toRingHom_apply {U : X.Opens} (a : Γ(X, U)) :
    Continuous fun φ : ChartPt s U => ChartPt.toRingHom s φ a :=
  @AffPt.continuous_apply _ _ (secAlg s U) a

/-- For an affine open `U`
and `f ∈ Γ(X,U)`, restriction from the principal open `D(f)` is an open embedding of point
spaces with image `{x | x(f) ≠ 0}`. -/
theorem isOpenEmbedding_res_basicOpen {U : X.Opens} (hU : IsAffineOpen U) (f : Γ(X, U)) :
    IsOpenEmbedding (ChartPt.res s (X.basicOpen_le f)) ∧
      Set.range (ChartPt.res s (X.basicOpen_le f)) =
        {φ | ChartPt.toRingHom s φ f ≠ 0} := by
  have hloc : IsLocalization.Away f Γ(X, X.basicOpen f) := hU.isLocalization_basicOpen f
  let ρ := X.presheaf.map (homOfLE (X.basicOpen_le f)).op
  have hρ : algebraMap Γ(X, U) Γ(X, X.basicOpen f) = ρ.hom := rfl
  have hunit : IsUnit (ρ.hom f) := by
    rw [← hρ]; exact IsLocalization.Away.algebraMap_isUnit f
  have hne : ∀ ψ : ChartPt s (X.basicOpen f),
      ChartPt.toRingHom s (ChartPt.res s (X.basicOpen_le f) ψ) f ≠ 0 :=
    fun ψ => (hunit.map (ChartPt.toRingHom s ψ)).ne_zero
  have hinj : Function.Injective (ChartPt.res s (X.basicOpen_le f)) := by
    intro ψ ψ' h
    have : ChartPt.toRingHom s ψ = ChartPt.toRingHom s ψ' := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext a
      exact congrArg (fun φ => ChartPt.toRingHom s φ a) h
    exact @AlgHom.coe_ringHom_injective ℂ _ ℂ _ _ _ (secAlg s _) _ _ _ this
  have hrange : Set.range (ChartPt.res s (X.basicOpen_le f)) =
      {φ | ChartPt.toRingHom s φ f ≠ 0} := by
    ext φ
    refine ⟨fun ⟨ψ, hψ⟩ => hψ ▸ hne ψ, fun hφ => ?_⟩
    let ψ : Γ(X, X.basicOpen f) →+* ℂ := IsLocalization.Away.lift f (isUnit_iff_ne_zero.mpr hφ)
    have hψρ : ψ.comp ρ.hom = ChartPt.toRingHom s φ := by
      rw [← hρ]; exact IsLocalization.Away.lift_comp f _
    refine ⟨ChartPt.ofRingHom s ψ ?_, ?_⟩
    · rw [← coef_comp_res s (X.basicOpen_le f)]
      change (ψ.comp ρ.hom).comp (coef s U).hom = _
      rw [hψρ]
      exact congrArg CommRingCat.Hom.hom (comp_coef s φ)
    · apply @AlgHom.coe_ringHom_injective ℂ _ ℂ _ _ _ (secAlg s U) _ _ _
      exact hψρ
  refine ⟨?_, hrange⟩
  -- inducing, via the continuous inverse on the nonvanishing locus
  let r : ChartPt s (X.basicOpen f) → {φ : ChartPt s U // ChartPt.toRingHom s φ f ≠ 0} :=
    fun ψ => ⟨ChartPt.res s _ ψ, hne ψ⟩
  choose n a ha using fun b : Γ(X, X.basicOpen f) => IsLocalization.Away.surj f b
  let g : {φ : ChartPt s U // ChartPt.toRingHom s φ f ≠ 0} → (Γ(X, X.basicOpen f) → ℂ) :=
    fun φ b => ChartPt.toRingHom s φ.1 (a b) * ((ChartPt.toRingHom s φ.1 f) ^ n b)⁻¹
  have hg : Continuous g := by
    refine continuous_pi fun b => ?_
    have h1 : Continuous fun φ : {φ : ChartPt s U // ChartPt.toRingHom s φ f ≠ 0} =>
        ChartPt.toRingHom s φ.1 (a b) :=
      (continuous_toRingHom_apply s (a b)).comp continuous_subtype_val
    have h2 : Continuous fun φ : {φ : ChartPt s U // ChartPt.toRingHom s φ f ≠ 0} =>
        ChartPt.toRingHom s φ.1 f ^ n b :=
      ((continuous_toRingHom_apply s f).comp continuous_subtype_val).pow _
    exact h1.mul (h2.inv₀ fun φ => pow_ne_zero _ φ.2)
  have hgr : g ∘ r = fun ψ b => ChartPt.toRingHom s ψ b := by
    funext ψ b
    simp only [Function.comp, g, r, toRingHom_res]
    have := congrArg (ChartPt.toRingHom s ψ) (ha b)
    rw [map_mul, map_pow, hρ] at this
    have hne' : ChartPt.toRingHom s ψ (ρ.hom f) ^ n b ≠ 0 :=
      pow_ne_zero _ (hunit.map (ChartPt.toRingHom s ψ)).ne_zero
    rw [← this, mul_assoc, mul_inv_cancel₀ hne', mul_one]
  have hr : Continuous r := (continuous_res s _).subtype_mk _
  have hind : IsInducing r := by
    refine IsInducing.of_comp hr hg ?_
    rw [hgr]
    exact (@AffPt.isEmbedding_eval _ _ (secAlg s _)).isInducing
  refine ⟨⟨IsEmbedding.subtypeVal.isInducing.comp hind, hinj⟩, ?_⟩
  rw [hrange]
  exact isOpen_ne_fun (continuous_toRingHom_apply s f) continuous_const

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- The final topology on `P(X)` for the affine-open
chart maps. -/
noncomputable instance Pt.instTopologicalSpace : TopologicalSpace (Pt s) :=
  ⨆ U : X.affineOpens, TopologicalSpace.coinduced (chart s U.2) inferInstance

lemma continuous_chart {U : X.Opens} (hU : IsAffineOpen U) : Continuous (chart s hU) :=
  continuous_iSup_rng (i := ⟨U, hU⟩) continuous_coinduced_rng

lemma isOpen_Pt_iff (O : Set (Pt s)) :
    IsOpen O ↔ ∀ U : X.affineOpens, IsOpen (chart s U.2 ⁻¹' O) := by
  rw [isOpen_iSup_iff]
  rfl

/-- The common principal-open refinement of two charts at a point of their overlap. -/
lemma exists_common_chart {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Pt s) (hxU : x.1 default ∈ U) (hxV : x.1 default ∈ V) :
    ∃ (g : Γ(X, V)) (hWU : X.basicOpen g ≤ U), x.1 default ∈ X.basicOpen g := by
  obtain ⟨f, g, hfg, hx⟩ := exists_basicOpen_le_affine_inter hU hV _ ⟨hxU, hxV⟩
  exact ⟨g, hfg ▸ X.basicOpen_le f, hfg ▸ hx⟩

/-- Every affine chart is an open embedding into `P(X)`. -/
theorem isOpenEmbedding_chart {U : X.Opens} (hU : IsAffineOpen U) :
    IsOpenEmbedding (chart s hU) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_chart s hU)
    (chart_injective s hU) fun O hO => ?_
  rw [isOpen_Pt_iff]
  rintro ⟨V, hV⟩
  rw [isOpen_iff_forall_mem_open]
  rintro φ ⟨ψ, hψO, hψ⟩
  obtain ⟨g, hWU, hxW⟩ := exists_common_chart s hU hV (chart s hV φ)
    (hψ ▸ chart_apply_mem s hU ψ) (chart_apply_mem s hV φ)
  have hW : IsAffineOpen (X.basicOpen g) := hV.basicOpen g
  have hWV : X.basicOpen g ≤ V := X.basicOpen_le g
  obtain ⟨ξ, hξ⟩ := (mem_range_chart s hW _).mpr hxW
  have hξV : ChartPt.res s hWV ξ = φ :=
    chart_injective s hV (by rw [chart_res s hV hW, hξ])
  have hξU : ChartPt.res s hWU ξ = ψ :=
    chart_injective s hU (by rw [chart_res s hU hW, hξ, hψ])
  refine ⟨ChartPt.res s hWV '' (ChartPt.res s hWU ⁻¹' O), ?_, ?_, ⟨ξ, ?_, hξV⟩⟩
  · rintro _ ⟨ξ', hξ'O, rfl⟩
    exact ⟨_, hξ'O, by rw [chart_res s hU hW, ← chart_res s hV hW]⟩
  · exact (isOpenEmbedding_res_basicOpen s hV g).1.isOpenMap _
      (hO.preimage (continuous_res s hWU))
  · simpa [hξU] using hψO

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X Y : Scheme.{0}} (s : X ⟶ SpecC) (t : Y ⟶ SpecC) (f : X ⟶ Y) (hf : f ≫ t = s)

include hf in
lemma coef_comp_appLE {V : Y.Opens} {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V) :
    coef t V ≫ f.appLE V W e = coef s W := by
  subst hf
  have := Scheme.Hom.appLE_comp_appLE f t ⊤ V W (by simp) e
  rw [coef, coef, Category.assoc, this]

/-- Pullback of chart points along the section map of a morphism over `ℂ`. -/
noncomputable def ChartPt.comapApp {V : Y.Opens} {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V)
    (ξ : ChartPt s W) : ChartPt t V :=
  ChartPt.ofRingHom t ((ChartPt.toRingHom s ξ).comp (f.appLE V W e).hom) (by
    have := congrArg CommRingCat.Hom.hom ((coef_comp_appLE s t f hf e).symm ▸ comp_coef s ξ)
    exact this)

lemma continuous_comapApp {V : Y.Opens} {W : X.Opens} (e : W ≤ f ⁻¹ᵁ V) :
    Continuous (ChartPt.comapApp s t f hf e) := by
  rw [@AffPt.continuous_iff _ _ (secAlg t V)]
  intro a
  exact @AffPt.continuous_apply _ _ (secAlg s W) (f.appLE V W e a)

lemma map_chart {V : Y.Opens} {W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (e : W ≤ f ⁻¹ᵁ V) (ξ : ChartPt s W) :
    Pt.map s f hf (chart s hW ξ) = chart t hV (ChartPt.comapApp s t f hf e ξ) := by
  apply Subtype.ext
  change (Spec.map (CommRingCat.ofHom (ChartPt.toRingHom s ξ)) ≫ hW.fromSpec) ≫ f =
    Spec.map (CommRingCat.ofHom ((ChartPt.toRingHom s ξ).comp (f.appLE V W e).hom)) ≫ hV.fromSpec
  rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec f hV hW e, ← Category.assoc,
    ← Spec.map_comp]
  rfl

/-- Every point lies in some affine chart. -/
lemma exists_chart (x : Pt s) : ∃ (U : X.Opens) (hU : IsAffineOpen U) (φ : ChartPt s U),
    chart s hU φ = x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (x.1 default)) isOpen_univ
  obtain ⟨φ, hφ⟩ := (mem_range_chart s hU x).mpr hx
  exact ⟨U, hU, φ, hφ⟩

/-- Every complex-linear morphism induces a continuous
map of point spaces. -/
theorem continuous_Pt_map : Continuous (Pt.map s f hf) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨U, hU, φ, rfl⟩ := exists_chart s x
  rw [← (isOpenEmbedding_chart s hU).continuousAt_iff]
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (f ((chart s hU φ).1 default))) isOpen_univ
  have hmem : (chart s hU φ).1 default ∈ U ⊓ f ⁻¹ᵁ V := ⟨chart_apply_mem s hU φ, hxV⟩
  obtain ⟨g, hgle, hgx⟩ := hU.exists_basicOpen_le ⟨_, hmem⟩ (chart_apply_mem s hU φ)
  have hW : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hWU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hWV : X.basicOpen g ≤ f ⁻¹ᵁ V := hgle.trans inf_le_right
  obtain ⟨ξ, hξ⟩ := (mem_range_chart s hW _).mpr hgx
  have hφ : ChartPt.res s hWU ξ = φ := chart_injective s hU (by rw [chart_res s hU hW, hξ])
  rw [← hφ, ← (isOpenEmbedding_res_basicOpen s hU g).1.continuousAt_iff]
  have : (Pt.map s f hf ∘ chart s hU) ∘ ChartPt.res s hWU =
      chart t hV ∘ ChartPt.comapApp s t f hf hWV := by
    funext ξ'
    simp only [Function.comp, chart_res s hU hW, map_chart s t f hf hV hW hWV]
  rw [this]
  exact ((continuous_chart t hV).comp (continuous_comapApp s t f hf hWV)).continuousAt

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- Points landing in an open subscheme form an open subspace. -/
theorem isOpen_setOf_mem (O : X.Opens) : IsOpen {x : Pt s | x.1 default ∈ O} := by
  rw [isOpen_Pt_iff]
  rintro ⟨U, hU⟩
  rw [isOpen_iff_forall_mem_open]
  intro φ hφ
  obtain ⟨g, hgle, hgx⟩ := hU.exists_basicOpen_le
    (⟨(chart s hU φ).1 default, ⟨chart_apply_mem s hU φ, hφ⟩⟩ : (U ⊓ O : X.Opens))
    (chart_apply_mem s hU φ)
  have hW : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hWU : X.basicOpen g ≤ U := X.basicOpen_le g
  obtain ⟨ξ, hξ⟩ := (mem_range_chart s hW _).mpr hgx
  refine ⟨Set.range (ChartPt.res s hWU), ?_, (isOpenEmbedding_res_basicOpen s hU g).1.isOpen_range,
    ⟨ξ, chart_injective s hU (by rw [chart_res s hU hW, hξ])⟩⟩
  rintro _ ⟨ξ', rfl⟩
  change (chart s hU (ChartPt.res s hWU ξ')).1 default ∈ O
  rw [chart_res s hU hW]
  exact (hgle.trans inf_le_right) (chart_apply_mem s hW ξ')

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- For a locally finite-type complex scheme, each affine chart ring is a finite-type
`ℂ`-algebra. -/
lemma finiteType_chart [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) :
    (coef s U).hom.FiniteType := by
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType s ‹_› ⟨⊤, isAffineOpen_top _⟩
    ⟨U, hU⟩ le_top
  exact RingHom.FiniteType.comp h (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2)

/-- On a locally finite-type
complex scheme every affine chart of `P(X)` is homeomorphic to the closed zero locus of a
finite polynomial presentation, i.e. carries the analytic coordinate topology. -/
theorem analytic_chart_of_locallyOfFiniteType [LocallyOfFiniteType s] {U : X.Opens}
    (hU : IsAffineOpen U) :
    letI := secAlg s U
    ∃ (n : ℕ) (q : MvPolynomial (Fin n) ℂ →ₐ[ℂ] Γ(X, U)), Function.Surjective q ∧
      IsClosedEmbedding (AffPt.coordMap q) ∧ Set.range (AffPt.coordMap q) = AffPt.zeroLocus q ∧
      Nonempty (Set.range (chart s hU) ≃ₜ AffPt.zeroLocus q) := by
  letI := secAlg s U
  have hft : Algebra.FiniteType ℂ Γ(X, U) := finiteType_chart s hU
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  obtain ⟨hce, hrange, -, -, -⟩ := AffPt.finite_type_affine_point_closed_locus q hq
  refine ⟨n, q, hq, hce, hrange, ⟨?_⟩⟩
  exact ((isOpenEmbedding_chart s hU).isEmbedding.toHomeomorph.symm.trans
    hce.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)

end StableAdams.AlgebraicPermutativeCategories
