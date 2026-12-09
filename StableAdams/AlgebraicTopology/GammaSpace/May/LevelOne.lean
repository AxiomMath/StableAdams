module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.FiniteProduct
import Mathlib.Algebra.Order.Algebra
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Coordinates
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv

@[expose] public section

/-!
# `𝒜(𝟏) = 𝒜` for the forward May construction

On `𝟏 = {0, 1}` every pointed subset is `⊥ = {0}` or `{0, 1}` (`rs2_cases`), every disjoint pair contains `⊥`
(`disj2`), and every part has at most one non-basepoint. Hence the restriction `P` and ordered-tensor
section `J` are mutually inverse on `𝒜(𝟏)`: besides `PJ = 1`, here also `JP = 1`
(`sectionObj_restriction_one`, `sectionArr_restriction_one`).

* `epsOne P : 𝒜(𝟏) → 𝒜`, `a ↦ a_{0,1}` (restriction followed by the projection to the unique singleton);
* `sigOne P : 𝒜 → 𝒜(𝟏)` (the constant family followed by the ordered-tensor section);
* **`epsOne_sigOne`, `sigOne_epsOne`**: strictly inverse continuous internal functors, so `𝒜(𝟏) ≅ 𝒜` as an internal
  category; `oneSingIso P : B_sing 𝒜(𝟏) ≅ B_sing 𝒜`; `epsOne` preserves the unit object
  (`epsOne_unit`).
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-- The unique non-basepoint of `𝟏`. -/
def oneS : {s : Fin 2 // s ≠ 0} := ⟨1, by decide⟩

instance : Subsingleton {s : Fin 2 // s ≠ 0} :=
  ⟨fun a b => Subtype.ext (by have := a.2; have := b.2; omega)⟩

theorem rs2_cases (S : RigidSubset (Fin 2) 0) : S = ⊥ ∨ S = single oneS := by
  by_cases h : (1 : Fin 2) ∈ S.carrier
  · refine Or.inr (RigidSubset.ext ?_)
    ext x
    fin_cases x
    · simp [single, oneS, S.base_mem]
    · simp [single, oneS, h]
  · refine Or.inl (RigidSubset.ext ?_)
    ext x
    fin_cases x
    · simp [S.base_mem]
    · simp [h]

theorem disj2 {S T : RigidSubset (Fin 2) 0} (h : Disj S T) : S = ⊥ ∨ T = ⊥ := by
  rcases rs2_cases S with hS | hS
  · exact Or.inl hS
  rcases rs2_cases T with hT | hT
  · exact Or.inr hT
  exfalso
  have h1 : (1 : Fin 2) ∈ S.carrier ∩ T.carrier := by
    rw [hS, hT]; simp [single, oneS]
  rw [h] at h1
  simp at h1

theorem deg2_le (S : RigidSubset (Fin 2) 0) : S.deg ≤ 1 := by
  rcases rs2_cases S with rfl | rfl
  · rw [deg_bot]; omega
  · rw [deg_single]

variable {P : ContPermCat.{u}}

/-- **`JP = 1` on objects of `𝒜(𝟏)`.** -/
theorem sectionObj_restriction_one (a : MayObj P.toPermCat (Fin 2) 0) :
    sectionObj ((restriction P.toPermCat (Fin 2) 0).obj a) = a := by
  have hob : ∀ S, (sectionObj ((restriction P.toPermCat (Fin 2) 0).obj a)).ob S = a.ob S := fun S =>
    sectionObj_restriction_ob_of_deg_le_one a S (deg2_le S)
  refine MayObj.ext_val hob fun S T h => ?_
  rcases disj2 h with rfl | rfl
  · rw [MayObj.cmpVal_bot_left, MayObj.cmpVal_bot_left, hob]
  · rw [MayObj.cmpVal_bot_right, MayObj.cmpVal_bot_right, hob]

theorem cv_bot (f : MayArr P.toPermCat (Fin 2) 0) : f.cv ⊥ = P.ident P.unit := by
  change ((f.hom.app ⊥ : _ ⟶ _) : ArrowCat.Hom _ _ _).val = _
  rw [f.hom.app_bot, ArrowCat.eqToHom_val, f.src.ob_bot]

/-- **`JP = 1` on total arrows of `𝒜(𝟏)`.** -/
theorem sectionArr_restriction_one (f : MayArrTop P (Fin 2) 0) :
    (sectionCont P (Fin 2) 0).morMap ((restrictionCont P (Fin 2) 0).morMap f) = f := by
  have hs : ((sectionCont P (Fin 2) 0).morMap ((restrictionCont P (Fin 2) 0).morMap f) :
      MayArr P.toPermCat (Fin 2) 0).src =
      sectionObj ((restriction P.toPermCat (Fin 2) 0).obj (show MayArr P.toPermCat (Fin 2) 0 from f).src) :=
    congrArg sectionObj (funext fun s => MayArr.src_cv _ _)
  have ht : ((sectionCont P (Fin 2) 0).morMap ((restrictionCont P (Fin 2) 0).morMap f) :
      MayArr P.toPermCat (Fin 2) 0).tgt =
      sectionObj ((restriction P.toPermCat (Fin 2) 0).obj (show MayArr P.toPermCat (Fin 2) 0 from f).tgt) :=
    congrArg sectionObj (funext fun s => MayArr.tgt_cv _ _)
  refine MayArr.ext_cv (hs.trans (sectionObj_restriction_one _)) (ht.trans (sectionObj_restriction_one _))
    fun S => ?_
  rcases rs2_cases S with rfl | rfl
  · change mapVal _ (ordList ⊥) = _
    rw [ordList_bot]
    exact (cv_bot (show MayArr P.toPermCat (Fin 2) 0 from f)).symm
  · exact congrFun (restriction_section_morMap ((restrictionCont P (Fin 2) 0).morMap f)) oneS

variable (P) in
/-- The constant family `𝒜 → 𝒜^{𝟏 ∖ 0}`. -/
def constFam : ContArrowFunctor P.toContArrowCat (prodCat P (Fin 2) 0) where
  obMap x := show {s : Fin 2 // s ≠ 0} → P.Ob from fun _ => x
  morMap f := show {s : Fin 2 // s ≠ 0} → P.Mor from fun _ => f
  continuous_obMap := by
    have := P.cgOb
    exact continuous_toKPi _ fun _ => continuous_id
  continuous_morMap := by
    have := P.cgMor
    exact continuous_toKPi _ fun _ => continuous_id
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable (P) in
/-- **`𝒜(𝟏) → 𝒜`**, `a ↦ a_{0,1}`. -/
def epsOne : ContArrowFunctor (mayContPermCat P (Fin 2) 0).toContArrowCat P.toContArrowCat :=
  (restrictionCont P (Fin 2) 0).comp (piProj P.toContArrowCat {s : Fin 2 // s ≠ 0} oneS)

variable (P) in
/-- **`𝒜 → 𝒜(𝟏)`**, the ordered tensor of the constant family. -/
def sigOne : ContArrowFunctor P.toContArrowCat (mayContPermCat P (Fin 2) 0).toContArrowCat :=
  (constFam P).comp (sectionCont P (Fin 2) 0)

theorem epsOne_sigOne : (sigOne P).comp (epsOne P) = ContArrowFunctor.id _ :=
  ContArrowFunctor.ext' (funext fun x => congrFun (restriction_section_obMap ((constFam P).obMap x)) oneS)
    (funext fun φ => congrFun (restriction_section_morMap ((constFam P).morMap φ)) oneS)

theorem constFam_epsOne_obMap (a : MayTop P (Fin 2) 0) :
    (constFam P).obMap ((epsOne P).obMap a) = (restrictionCont P (Fin 2) 0).obMap a :=
  funext fun s => by rw [Subsingleton.elim s oneS]; rfl

theorem constFam_epsOne_morMap (f : MayArrTop P (Fin 2) 0) :
    (constFam P).morMap ((epsOne P).morMap f) = (restrictionCont P (Fin 2) 0).morMap f :=
  funext fun s => by rw [Subsingleton.elim s oneS]; rfl

theorem sigOne_epsOne : (epsOne P).comp (sigOne P) = ContArrowFunctor.id _ := by
  refine ContArrowFunctor.ext' (funext fun a => ?_) (funext fun f => ?_)
  · change (sectionCont P (Fin 2) 0).obMap ((constFam P).obMap ((epsOne P).obMap a)) = a
    exact (congrArg (sectionCont P (Fin 2) 0).obMap (constFam_epsOne_obMap a)).trans
      (sectionObj_restriction_one (show MayObj P.toPermCat (Fin 2) 0 from a))
  · change (sectionCont P (Fin 2) 0).morMap ((constFam P).morMap ((epsOne P).morMap f)) = f
    exact (congrArg (sectionCont P (Fin 2) 0).morMap (constFam_epsOne_morMap f)).trans
      (sectionArr_restriction_one f)

variable (P) in
/-- **`B_sing 𝒜(𝟏) ≅ B_sing 𝒜`.** -/
def oneSingIso : (mayContPermCat P (Fin 2) 0).toContArrowCat.singNerve ≅ P.toContArrowCat.singNerve where
  hom := (epsOne P).singNerveMap
  inv := (sigOne P).singNerveMap
  hom_inv_id := by rw [← ContArrowFunctor.singNerveMap_comp, sigOne_epsOne, ContArrowFunctor.singNerveMap_id]
  inv_hom_id := by rw [← ContArrowFunctor.singNerveMap_comp, epsOne_sigOne, ContArrowFunctor.singNerveMap_id]

theorem epsOne_unit : (epsOne P).obMap (MayObj.unitObj P.toPermCat (Fin 2) 0) = P.unit := rfl

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
