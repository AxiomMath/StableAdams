module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.FoldAction.MayLeftTensor
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.BGLHomology
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeCone
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.LocalizedModuleConverse
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.HomologyLocalization
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.QuillenTheorem.TelescopeConeUnit
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Γ-fold actions of the line are the line actions of theorem

* `tensR`, `symLR`, `homologyMap_tensL_eq_tensR`: right tensoring, the symmetry homotopy from left tensoring;
* `trU_one_eq`, `trF_line_eq`: the line translations `trU 1` on `𝒰` and
  `trF (1, 0)` on `S⁻¹𝒰` are right tensoring with the line;
* **`eps_actH`** (generic `P`): along `oneSingIso` (`B_sing ε`), the Γ-fold action of the vertex `σ(a)`
  is `H_q` of right tensoring with `a` (left tensoring, `actH_may_tensL`, then the symmetry homotopy `symLR`);
* **`seqData_act_line`**: in every degree `q`, `H_q(unitΓ(𝟏)) : H_q(KGeom(𝟏)) → H_q(sGamma(𝟏))` is the sequential
  colimit along the Γ-fold action of the line vertex `σ(1)` of `KGeom(𝟏)`, with target action that of `σ(1, 0)` in
  `sGamma(𝟏)`. This is the all-degree `sQuillen` (localization of `H_q(B_sing 𝒰) → H_q(B_sing S⁻¹𝒰)` at
  the line), carried through `oneSingIso` and `unitΓ_one_square`, `stageF_zero`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.GammaSpaceHomotopyTheory RectBar StableAdams.ConnectiveComplexKTheory.HomologicalFibre StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-- **Right tensoring with `a`**, `x ↦ x ⊗ a`. -/
def tensR (P : ContPermCat.{0}) (a : P.Ob) : ContArrowFunctor P.toContArrowCat P.toContArrowCat where
  obMap b := P.tensorOb b a
  morMap f := P.tensorMor f (P.ident a)
  continuous_obMap := by
    have := P.cgOb
    exact P.continuous_tensorOb_fam continuous_id continuous_const
  continuous_morMap := by
    have := P.cgMor
    exact P.continuous_tensorMor_fam continuous_id continuous_const
  src_morMap f := by
    change P.src (P.tensorMor f (P.ident a)) = _
    rw [P.src_tensor, P.src_ident]
  tgt_morMap f := by
    change P.tgt (P.tensorMor f (P.ident a)) = _
    rw [P.tgt_tensor, P.tgt_ident]
  morMap_ident b := P.tensor_ident b a
  morMap_comp f g h := by
    have h' : P.toContArrowCat.tgt (P.toContArrowCat.ident a) = P.toContArrowCat.src (P.toContArrowCat.ident a) :=
      (P.toContArrowCat.tgt_ident a).trans (P.toContArrowCat.src_ident a).symm
    have e := P.tensor_comp f g (P.toContArrowCat.ident a) (P.toContArrowCat.ident a) h h'
    have hj : P.toContArrowCat.comp (P.toContArrowCat.ident a) (P.toContArrowCat.ident a) h' =
        P.toContArrowCat.ident a := ArrowCat.comp_ident' _ _ _ _
    rw [hj] at e
    exact e

/-- **The symmetry** `a ⊗ - ⟹ - ⊗ a` as a continuous internal natural transformation. -/
def symLR (P : ContPermCat.{0}) (a : P.Ob) : ContArrowFunctor.ContNatTrans (tensL P a) (tensR P a) where
  app c := P.sym a c
  continuous_app := by
    have := P.cgOb
    exact P.continuous_sym_fam continuous_const continuous_id
  src_app c := P.src_sym a c
  tgt_app c := P.tgt_sym a c
  naturality f := P.sym_natural' (P.ident a) f (P.src_ident a) (P.tgt_ident a) rfl rfl _ _

/-- **Left and right tensoring with `a` agree on integral homology** (simplicial homotopy from `symLR`). -/
theorem homologyMap_tensL_eq_tensR (P : ContPermCat.{0}) (a : P.Ob) (q : ℕ) :
    SSet.homologyMap (tensL P a).singNerveMap Zc q = SSet.homologyMap (tensR P a).singNerveMap Zc q :=
  SSet.Homotopy.congr_homologyMap (symLR P a).singHomotopy Zc q

/-- The standard line of `𝒰`. -/
abbrev uLine : uContPermCat.Ob := (1 : ℕ)

/-- The standard line `(1, 0)` of `S⁻¹𝒰`. -/
abbrev sLine : sContPermCat.Ob := ((1, 0) : ℕ × ℕ)

theorem trU_one_eq : trU 1 = tensR uContPermCat uLine := ContArrowFunctor.ext' rfl rfl

theorem trF_line_eq : trF (1, 0) = tensR sContPermCat sLine := ContArrowFunctor.ext' rfl rfl

/-- **Along `oneSingIso`, the Γ-fold action of `σ(a)` is right tensoring with `a`.** -/
theorem eps_actH (P : ContPermCat.{0}) (hP : (maySingGamma P).IsSpecial) (a : P.Ob) (q : ℕ) :
    actH (maySingGamma P) hP (vMay P a) q ≫ SSet.homologyMap (epsOne P).singNerveMap Zc q =
      SSet.homologyMap (epsOne P).singNerveMap Zc q ≫ SSet.homologyMap (tensR P a).singNerveMap Zc q := by
  have hF : ((epsOne P).comp ((tensL P a).comp (sigOne P))).singNerveMap ≫ (epsOne P).singNerveMap =
      (epsOne P).singNerveMap ≫ (tensL P a).singNerveMap := by
    rw [← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp]
    congr 1
    change (epsOne P).comp ((tensL P a).comp ((sigOne P).comp (epsOne P))) = _
    rw [epsOne_sigOne]
    rfl
  have h2 : SSet.homologyMap (((epsOne P).comp ((tensL P a).comp (sigOne P))).singNerveMap) Zc q ≫
      SSet.homologyMap (epsOne P).singNerveMap Zc q =
      SSet.homologyMap (epsOne P).singNerveMap Zc q ≫ SSet.homologyMap (tensR P a).singNerveMap Zc q := by
    rw [← SSet.homologyMap_comp, hF, SSet.homologyMap_comp, homologyMap_tensL_eq_tensR]
  rw [actH_may_tensL]
  exact h2

lemma isIso_hEps (P : ContPermCat.{0}) (q : ℕ) : IsIso (SSet.homologyMap (epsOne P).singNerveMap Zc q) :=
  RectBar.isIso_homologyMap_of_weak _ (SSetW.isWeakEquivalence_of_isIso (oneSingIso P).hom) q

/-- **The Γ-fold line actions along the actual level-one unit are line localization.** -/
theorem seqData_act_line (q : ℕ) :
    SeqData (actH KGeom KGeom_isSpecial (vMay uContPermCat uLine) q).hom
      (actH sGamma sGamma_isSpecial (vMay sContPermCat sLine) q).hom
      (SSet.homologyMap (PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1))) Zc q).hom := by
  have base := SeqLoc.seqData_of_isLocalizedModule (sUnitH q) (sUnitH_comm q) (sLineH_bijective q) (sQuillen q)
  have iK := isIso_hEps uContPermCat q
  have iS := isIso_hEps sContPermCat q
  let eK : (SSet.homology (PtSSet.toSSet.obj (KGeom.obj.obj (FinPt.of 1))) Zc q : ModuleCat ℤ) ≃ₗ[ℤ] HU q :=
    (asIso (SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q)).toLinearEquiv
  let eS : (SSet.homology (PtSSet.toSSet.obj (sGamma.obj.obj (FinPt.of 1))) Zc q : ModuleCat ℤ) ≃ₗ[ℤ] HS q :=
    (asIso (SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q)).toLinearEquiv
  have hK : actH KGeom KGeom_isSpecial (vMay uContPermCat uLine) q ≫ SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q =
      SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q ≫ SSet.homologyMap (tensR uContPermCat uLine).singNerveMap Zc q :=
    eps_actH uContPermCat KGeom_isSpecial uLine q
  have hS : actH sGamma sGamma_isSpecial (vMay sContPermCat sLine) q ≫ SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q =
      SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q ≫ SSet.homologyMap (tensR sContPermCat sLine).singNerveMap Zc q :=
    eps_actH sContPermCat sGamma_isSpecial sLine q
  have hU : SSet.homologyMap (PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1))) Zc q ≫
      SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q =
      SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q ≫ SSet.homologyMap unitA.singNerveMap Zc q := by
    have e : unitOne ≫ (epsOne sContPermCat).singNerveMap = (epsOne uContPermCat).singNerveMap ≫ unitA.singNerveMap :=
      unitΓ_one_square.trans (by rw [stageF_zero]; rfl)
    have h3 : SSet.homologyMap unitOne Zc q ≫ SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q =
        SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q ≫ SSet.homologyMap unitA.singNerveMap Zc q := by
      rw [← SSet.homologyMap_comp, e, SSet.homologyMap_comp]
    exact h3
  refine SeqLoc.seqData_congr _ eK.symm eS.symm (fun x => ?_) (fun y => ?_) (fun x => ?_) base
  · apply eK.injective
    rw [LinearEquiv.apply_symm_apply]
    have this : (SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q).hom
        ((actH KGeom KGeom_isSpecial (vMay uContPermCat uLine) q).hom (eK.symm x)) =
        (SSet.homologyMap (tensR uContPermCat uLine).singNerveMap Zc q).hom
          ((SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q).hom (eK.symm x)) :=
      congrArg (fun g => g.hom (eK.symm x)) hK
    change _ = (SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q).hom
      ((actH KGeom KGeom_isSpecial (vMay uContPermCat uLine) q).hom (eK.symm x))
    rw [this]
    change (SSet.homologyMap (trU 1).singNerveMap (ModuleCat.of ℤ ℤ) q).hom x = _
    rw [trU_one_eq]
    exact congrArg _ (eK.apply_symm_apply x).symm
  · apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have this : (SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q).hom
        ((actH sGamma sGamma_isSpecial (vMay sContPermCat sLine) q).hom (eS.symm y)) =
        (SSet.homologyMap (tensR sContPermCat sLine).singNerveMap Zc q).hom
          ((SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q).hom (eS.symm y)) :=
      congrArg (fun g => g.hom (eS.symm y)) hS
    change _ = (SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q).hom
      ((actH sGamma sGamma_isSpecial (vMay sContPermCat sLine) q).hom (eS.symm y))
    rw [this]
    change (SSet.homologyMap (trF (1, 0)).singNerveMap (ModuleCat.of ℤ ℤ) q).hom y = _
    rw [trF_line_eq]
    exact congrArg _ (eS.apply_symm_apply y).symm
  · apply eS.injective
    rw [LinearEquiv.apply_symm_apply]
    have this : (SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q).hom
        ((SSet.homologyMap (PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1))) Zc q).hom (eK.symm x)) =
        (SSet.homologyMap unitA.singNerveMap Zc q).hom
          ((SSet.homologyMap (epsOne uContPermCat).singNerveMap Zc q).hom (eK.symm x)) :=
      congrArg (fun g => g.hom (eK.symm x)) hU
    change _ = (SSet.homologyMap (epsOne sContPermCat).singNerveMap Zc q).hom
      ((SSet.homologyMap (PtSSet.toSSet.map (unitΓ.hom.app (FinPt.of 1))) Zc q).hom (eK.symm x))
    rw [this]
    change (SSet.homologyMap unitA.singNerveMap (ModuleCat.of ℤ ℤ) q).hom x = _
    exact congrArg _ (eK.apply_symm_apply x).symm

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
