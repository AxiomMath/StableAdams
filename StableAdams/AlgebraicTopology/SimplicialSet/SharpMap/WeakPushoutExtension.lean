module

public import Mathlib.CategoryTheory.Adhesive.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak pushout extension of sharp maps

For a pushout `V' = V ⊔_U U'`
(`IsPushout t j r s`), a map `U' → A → B` (`g ≫ a`) and `vB : V → B` with `t ≫ vB = j ≫ g ≫ a`,
if `j : U → U'` is weak, `j ≫ g : U → A` and `g : U' → A` are sharp, `vB` is sharp and either `t`
or `j` is mono, then `r : V → V'` is weak and the induced pushout map `V' → B` is sharp
(`simplicial_sharp_weak_pushout_extension`).

Proof: for each `c : T → B`, the pullback of the pushout square along
`V' ×_B T → V'` is a pushout (`SSet` is adhesive, Mathlib `adhesive_functor`, van Kampen for the
mono leg); its `U`-leg is a base change over `A` of the weak map `j` between sharp maps
(`SignedWordHammockDiagram.Sharp.weak_baseChange_of_isSharp`), so the gluing lemma (`SimplicialModelFunctionComplex`) shows
`T ×_B V → T ×_B V'` weak; two-out-of-three gives sharpness.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpPushout

open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp

attribute [local instance] KanQuillen.modelCategory

instance : Adhesive SSet.{u} := inferInstanceAs (Adhesive (SimplexCategoryᵒᵖ ⥤ Type u))

/-- Cobase change of a weak map along a pushout with either leg mono. -/
theorem weak_of_isPushout {U V U' V' : SSet.{u}} {t : U ⟶ V} {j : U ⟶ U'} {r : V ⟶ V'}
    {s : U' ⟶ V'} (h : IsPushout t j r s) (hm : Mono t ∨ Mono j)
    (hj : SSetW.IsWeakEquivalence j) : SSetW.IsWeakEquivalence r := by
  rcases hm with hm | hm
  · exact SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout_of_mono h hj
  · have h' : IsPushout t (𝟙 U) (𝟙 V) t := IsPushout.of_vert_isIso ⟨by simp⟩
    exact SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout' h' h (𝟙 U) (𝟙 V) j r (by simp) (by simp)
      (by simp) (by simp [h.w]) (SSetW.isWeakEquivalence_id _) (SSetW.isWeakEquivalence_id _) hj

section Main

variable {U V U' V' A B : SSet.{u}} {t : U ⟶ V} {j : U ⟶ U'} {r : V ⟶ V'} {s : U' ⟶ V'}
  (h : IsPushout t j r s) (g : U' ⟶ A) (a : A ⟶ B) (vB : V ⟶ B) (hw : t ≫ vB = j ≫ g ≫ a)

/-- The induced pushout map `V' → B`. -/
noncomputable def descB : V' ⟶ B := h.desc vB (g ≫ a) hw

include hw in
lemma r_descB : r ≫ descB h g a vB hw = vB := h.inl_desc _ _ _

include hw in
lemma s_descB : s ≫ descB h g a vB hw = g ≫ a := h.inr_desc _ _ _

variable (hj : SSetW.IsWeakEquivalence j) (hjg : IsSharp (j ≫ g)) (hg : IsSharp g)
  (hm : Mono t ∨ Mono j)

include hj hjg hg hm in
/-- **For every `c : T → B`, the map `T ×_B V → T ×_B V'` is weak.** -/
theorem weak_pullbackMap (T : SSet.{u}) (c : T ⟶ B) :
    SSetW.IsWeakEquivalence (pullback.map vB c (descB h g a vB hw) c r (𝟙 T)
      (𝟙 B) (by simp [r_descB]) (by simp) :
        pullback vB c ⟶ pullback (descB h g a vB hw) c) := by
  set q := descB h g a vB hw
  have hrq : r ≫ q = vB := r_descB h g a vB hw
  have hsq : s ≫ q = g ≫ a := s_descB h g a vB hw
  -- the four pulled-back corners
  let Z' := pullback q c
  let αZ : Z' ⟶ V' := pullback.fst q c
  let sZ : Z' ⟶ T := pullback.snd q c
  have sqZ : IsPullback sZ αZ c q := (IsPullback.of_hasPullback q c).flip
  let X' := pullback αZ r
  let αX : X' ⟶ V := pullback.snd αZ r
  let h' : X' ⟶ Z' := pullback.fst αZ r
  let Y' := pullback αZ s
  let αY : Y' ⟶ U' := pullback.snd αZ s
  let i' : Y' ⟶ Z' := pullback.fst αZ s
  let W' := pullback αX t
  let αW : W' ⟶ U := pullback.snd αX t
  let f' : W' ⟶ X' := pullback.fst αX t
  have sqX : IsPullback h' αX αZ r := IsPullback.of_hasPullback αZ r
  have sqY : IsPullback i' αY αZ s := IsPullback.of_hasPullback αZ s
  have sqW : IsPullback f' αW αX t := IsPullback.of_hasPullback αX t
  have wg : (f' ≫ h') ≫ αZ = (αW ≫ j) ≫ s := by
    rw [Category.assoc, sqX.w, ← Category.assoc, sqW.w, Category.assoc, h.w, Category.assoc]
  let g' : W' ⟶ Y' := pullback.lift (f' ≫ h') (αW ≫ j) wg
  have hg'1 : g' ≫ i' = f' ≫ h' := pullback.lift_fst _ _ _
  have hg'2 : g' ≫ αY = αW ≫ j := pullback.lift_snd _ _ _
  have sqG : IsPullback g' αW αY j := by
    have outer : IsPullback (f' ≫ h') αW αZ (t ≫ r) := sqW.paste_horiz sqX
    rw [← hg'1, h.w] at outer
    exact IsPullback.of_right outer hg'2 sqY
  -- the top face is a pushout
  have hpo : IsPushout f' g' h' i' := by
    have vk : h.IsVanKampen := by
      rcases hm with hm | hm
      · exact Adhesive.van_kampen h
      · exact Adhesive.van_kampen' h
    exact (vk f' g' h' i' αW αX αY αZ sqW sqG ⟨sqX.w⟩ ⟨sqY.w⟩ ⟨hg'1.symm⟩).2 ⟨sqX, sqY⟩
  -- `g'` is weak: a base change over `A` of `j` between sharp maps
  have hg' : SSetW.IsWeakEquivalence g' := by
    let D := pullback a c
    let d : D ⟶ A := pullback.fst a c
    have sqD : IsPullback (pullback.snd a c) d c a := (IsPullback.of_hasPullback a c).flip
    have wW : (αW ≫ j ≫ g) ≫ a = (f' ≫ h' ≫ sZ) ≫ c := by
      calc (αW ≫ j ≫ g) ≫ a = αW ≫ (t ≫ vB) := by rw [hw]; simp only [Category.assoc]
        _ = (αW ≫ t) ≫ r ≫ q := by rw [hrq, Category.assoc]
        _ = (f' ≫ αX) ≫ r ≫ q := by rw [sqW.w]
        _ = f' ≫ (αX ≫ r) ≫ q := by simp only [Category.assoc]
        _ = f' ≫ (h' ≫ αZ) ≫ q := by rw [sqX.w]
        _ = (f' ≫ h') ≫ (αZ ≫ q) := by simp only [Category.assoc]
        _ = (f' ≫ h') ≫ (sZ ≫ c) := by rw [sqZ.w]
        _ = (f' ≫ h' ≫ sZ) ≫ c := by simp only [Category.assoc]
    let dW : W' ⟶ D := pullback.lift (αW ≫ j ≫ g) (f' ≫ h' ≫ sZ) wW
    have wY : (αY ≫ g) ≫ a = (i' ≫ sZ) ≫ c := by
      calc (αY ≫ g) ≫ a = αY ≫ (s ≫ q) := by rw [hsq, Category.assoc]
        _ = (i' ≫ αZ) ≫ q := by rw [← Category.assoc, sqY.w]
        _ = i' ≫ (sZ ≫ c) := by rw [Category.assoc, sqZ.w]
        _ = (i' ≫ sZ) ≫ c := by rw [Category.assoc]
    let dY : Y' ⟶ D := pullback.lift (αY ≫ g) (i' ≫ sZ) wY
    have pW : IsPullback αW dW (j ≫ g) d := by
      have outer : IsPullback (f' ≫ h' ≫ sZ) αW c (t ≫ r ≫ q) :=
        sqW.paste_horiz (sqX.paste_horiz sqZ)
      have e2 : t ≫ r ≫ q = (j ≫ g) ≫ a := by rw [hrq, hw, Category.assoc]
      have e3 : f' ≫ h' ≫ sZ = dW ≫ pullback.snd a c := (pullback.lift_snd _ _ _).symm
      rw [e2, e3] at outer
      exact (IsPullback.of_right outer (pullback.lift_fst _ _ _) sqD).flip
    have pY : IsPullback αY dY g d := by
      have outer : IsPullback (i' ≫ sZ) αY c (s ≫ q) := sqY.paste_horiz sqZ
      have e3 : i' ≫ sZ = dY ≫ pullback.snd a c := (pullback.lift_snd _ _ _).symm
      rw [hsq, e3] at outer
      exact (IsPullback.of_right outer (pullback.lift_fst _ _ _) sqD).flip
    have hdd : g' ≫ dY = dW := by
      apply pullback.hom_ext
      · simp only [Category.assoc, dY, dW, pullback.lift_fst]
        rw [← Category.assoc, hg'2, Category.assoc]
      · simp only [Category.assoc, dY, dW, pullback.lift_snd]
        rw [← Category.assoc, hg'1, Category.assoc]
    have hb := weak_baseChange_of_isSharp (j ≫ g) g j rfl hj hjg hg d
    refine (W_of_iso_arrow pW.isoPullback pY.isoPullback ?_).2 hb
    apply pullback.hom_ext
    · simp only [pullback.map, Category.assoc, IsPullback.isoPullback_hom_fst, pullback.lift_fst,
        IsPullback.isoPullback_hom_fst_assoc]
      exact hg'2
    · simp only [pullback.map, Category.assoc, IsPullback.isoPullback_hom_snd, pullback.lift_snd,
        IsPullback.isoPullback_hom_snd_assoc, Category.comp_id]
      exact hdd
  -- hence `h'` is weak
  have hh' : SSetW.IsWeakEquivalence h' := by
    refine weak_of_isPushout hpo ?_ hg'
    rcases hm with hm | hm
    · left; exact inferInstanceAs (Mono (pullback.fst αX t))
    · right; exact PullbackCone.mono_fst_of_is_pullback_of_mono sqG.isLimit
  -- identify `h'` with the displayed map
  have sqX' : IsPullback αX (h' ≫ sZ) vB c := by
    have outer : IsPullback (h' ≫ sZ) αX c (r ≫ q) := sqX.paste_horiz sqZ
    rw [hrq] at outer
    exact outer.flip
  refine (W_of_iso_arrow sqX'.isoPullback (Iso.refl Z') ?_).1 hh'
  apply pullback.hom_ext
  · rw [Iso.refl_hom, Category.comp_id, Category.assoc]
    erw [pullback.lift_fst]
    rw [IsPullback.isoPullback_hom_fst_assoc]
    exact sqX.w
  · rw [Iso.refl_hom, Category.comp_id, Category.assoc]
    erw [pullback.lift_snd]
    rw [Category.comp_id, IsPullback.isoPullback_hom_snd]

include hj hjg hg hm in
/-- **Weak pushout extension**: `V → V'` is weak and the induced
pushout map `V' → B` is sharp. -/
theorem simplicial_sharp_weak_pushout_extension (hvB : IsSharp vB) :
    weakEquivalences SSet.{u} r ∧ IsSharp (descB h g a vB hw) := by
  refine ⟨weak_of_isPushout h hm hj, ?_⟩
  intro T T' c c' w hw' hW
  have hl : weakEquivalences SSet.{u} _ := weak_pullbackMap h g a vB hw hj hjg hg hm T c
  have hr : weakEquivalences SSet.{u} _ := weak_pullbackMap h g a vB hw hj hjg hg hm T' c'
  have hv := hvB c c' w hw' hW
  have sq : sharpMap vB c c' w hw' ≫ pullback.map vB c' (descB h g a vB hw) c' r (𝟙 T') (𝟙 B)
      (by simp [r_descB]) (by simp) =
      pullback.map vB c (descB h g a vB hw) c r (𝟙 T) (𝟙 B) (by simp [r_descB]) (by simp) ≫
        sharpMap (descB h g a vB hw) c c' w hw' := by
    apply pullback.hom_ext <;>
      simp only [pullback.map, sharpMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id]
  have hc : weakEquivalences SSet.{u} (sharpMap vB c c' w hw' ≫ pullback.map vB c'
      (descB h g a vB hw) c' r (𝟙 T') (𝟙 B) (by simp [r_descB]) (by simp)) :=
    (weakEquivalences SSet.{u}).comp_mem _ _ hv hr
  rw [sq] at hc
  exact (weakEquivalences SSet.{u}).of_precomp _ _ hl hc

end Main

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpPushout
