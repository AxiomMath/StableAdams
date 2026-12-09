module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of open subschemes
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC) (O : X.Opens)

/-- The point map of the open subscheme inclusion. -/
noncomputable abbrev Pt.incl : Pt (O.ι ≫ s) → Pt s := Pt.map (O.ι ≫ s) O.ι rfl

lemma Pt.incl_injective : Function.Injective (Pt.incl s O) := fun x y h =>
  Subtype.ext ((cancel_mono O.ι).mp (congrArg Subtype.val h))

lemma Pt.range_incl : Set.range (Pt.incl s O) = {x | x.1 default ∈ O} := by
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩
    change O.ι (y.1 default) ∈ O
    exact (y.1 default).2
  · have hr : Set.range x.1 ⊆ Set.range O.ι := by
      rintro _ ⟨p, rfl⟩
      rw [Subsingleton.elim p default, O.range_ι]; exact hx
    let y := IsOpenImmersion.lift O.ι x.1 hr
    have hy : y ≫ O.ι = x.1 := IsOpenImmersion.lift_fac _ _ _
    refine ⟨⟨y, ?_⟩, Subtype.ext hy⟩
    rw [← Category.assoc, hy, x.2]

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

variable {X : Scheme.{0}} (s : X ⟶ SpecC) (O : X.Opens)

lemma le_image_preimage {W : X.Opens} (hWO : W ≤ O) : W ≤ O.ι ''ᵁ (O.ι ⁻¹ᵁ W) := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact le_inf hWO le_rfl

/-- The inverse of the section map of the open inclusion over `W ⊆ O`. -/
noncomputable def openSecInv {W : X.Opens} (hWO : W ≤ O) : Γ(O, O.ι ⁻¹ᵁ W) ⟶ Γ(X, W) :=
  X.presheaf.map (homOfLE (le_image_preimage O hWO)).op

lemma appLE_openSecInv {W : X.Opens} (hWO : W ≤ O) :
    O.ι.appLE W (O.ι ⁻¹ᵁ W) le_rfl ≫ openSecInv O hWO = 𝟙 _ := by
  rw [Scheme.Opens.ι_appLE, openSecInv]
  erw [← X.presheaf.map_comp]
  convert X.presheaf.map_id (op W)

lemma coef_openSecInv {W : X.Opens} (hWO : W ≤ O) :
    coef (O.ι ≫ s) (O.ι ⁻¹ᵁ W) ≫ openSecInv O hWO = coef s W := by
  have h1 := coef_comp_appLE (O.ι ≫ s) s O.ι rfl (V := W) (W := O.ι ⁻¹ᵁ W) le_rfl
  rw [← h1, Category.assoc, appLE_openSecInv, Category.comp_id]

/-- Chart points of `X` over `W ⊆ O` as chart points of the open subscheme. -/
noncomputable def ChartPt.toOpen {W : X.Opens} (hWO : W ≤ O) (ξ : ChartPt s W) :
    ChartPt (O.ι ≫ s) (O.ι ⁻¹ᵁ W) :=
  ChartPt.ofRingHom _ ((ChartPt.toRingHom s ξ).comp (openSecInv O hWO).hom) (by
    have := congrArg CommRingCat.Hom.hom ((coef_openSecInv s O hWO).symm ▸ comp_coef s ξ)
    exact this)

lemma continuous_toOpen {W : X.Opens} (hWO : W ≤ O) : Continuous (ChartPt.toOpen s O hWO) := by
  rw [@AffPt.continuous_iff _ _ (secAlg _ _)]
  intro a
  exact continuous_toRingHom_apply s _

lemma chart_toOpen {W : X.Opens} (hW : IsAffineOpen W) (hWO : W ≤ O) (ξ : ChartPt s W) :
    Pt.incl s O (chart (O.ι ≫ s) (hW.preimage_of_isOpenImmersion O.ι (by simpa using hWO))
      (ChartPt.toOpen s O hWO ξ)) = chart s hW ξ := by
  unfold Pt.incl
  rw [map_chart (O.ι ≫ s) s O.ι rfl hW _ le_rfl]
  congr 1
  apply @AlgHom.coe_ringHom_injective ℂ _ ℂ _ _ _ (secAlg s W) _ _ _
  change ((ChartPt.toRingHom s ξ).comp (openSecInv O hWO).hom).comp
    (O.ι.appLE W (O.ι ⁻¹ᵁ W) le_rfl).hom = ChartPt.toRingHom s ξ
  rw [RingHom.comp_assoc, ← CommRingCat.hom_comp, appLE_openSecInv]
  rfl

/-- Every open subscheme gives
its actual open point subspace. -/
theorem isOpenEmbedding_incl :
    IsOpenEmbedding (Pt.incl s O) ∧ Set.range (Pt.incl s O) = {x | x.1 default ∈ O} := by
  refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_Pt_map (O.ι ≫ s) s O.ι rfl) (Pt.incl_injective s O) fun A hA => ?_,
    Pt.range_incl s O⟩
  rw [isOpen_Pt_iff]
  rintro ⟨U, hU⟩
  rw [isOpen_iff_forall_mem_open]
  rintro φ ⟨y, hyA, hy⟩
  have hzO : (chart s hU φ).1 default ∈ O := by
    rw [← hy]; exact (Pt.range_incl s O ▸ Set.mem_range_self y : _)
  obtain ⟨g, hgle, hgx⟩ := hU.exists_basicOpen_le
    (⟨(chart s hU φ).1 default, ⟨chart_apply_mem s hU φ, hzO⟩⟩ : (U ⊓ O : X.Opens))
    (chart_apply_mem s hU φ)
  have hW : IsAffineOpen (X.basicOpen g) := hU.basicOpen g
  have hWU : X.basicOpen g ≤ U := X.basicOpen_le g
  have hWO : X.basicOpen g ≤ O := hgle.trans inf_le_right
  have hW' := hW.preimage_of_isOpenImmersion O.ι (by simpa using hWO)
  obtain ⟨ξ, hξ⟩ := (mem_range_chart s hW _).mpr hgx
  have hξφ : ChartPt.res s hWU ξ = φ := chart_injective s hU (by rw [chart_res s hU hW, hξ])
  refine ⟨ChartPt.res s hWU '' (ChartPt.toOpen s O hWO ⁻¹' (chart _ hW' ⁻¹' A)), ?_, ?_,
    ⟨ξ, ?_, hξφ⟩⟩
  · rintro _ ⟨ξ', hξ', rfl⟩
    exact ⟨_, hξ', by rw [chart_toOpen s O hW hWO, chart_res s hU hW]⟩
  · exact (isOpenEmbedding_res_basicOpen s hU g).1.isOpenMap _
      (((isOpenEmbedding_chart _ hW').continuous.isOpen_preimage _ hA).preimage
        (continuous_toOpen s O hWO))
  · change chart _ hW' (ChartPt.toOpen s O hWO ξ) ∈ A
    have : Pt.incl s O (chart _ hW' (ChartPt.toOpen s O hWO ξ)) = Pt.incl s O y := by
      rw [chart_toOpen s O hW hWO, hξ, hy]
    rw [Pt.incl_injective s O this]
    exact hyA

end StableAdams.AlgebraicPermutativeCategories
