module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.FiniteUnion
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Fiber.PointFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.WeakPushoutExtension
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.CollapseIndices
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.FiniteRigidQuotient
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.RigidModelJoin

variable {E B : SSet.{u}} (p : E ⟶ B) {L M : E.Subcomplex}

def quotientCongr (h : L = M) :
    pushout L.ι (L.ι ≫ p) ≅ pushout M.ι (M.ι ≫ p) := by
  subst M
  exact Iso.refl _

theorem quotientCongr_left (h : L = M) :
    pushout.inl L.ι (L.ι ≫ p) ≫ (quotientCongr p h).hom =
      pushout.inl M.ι (M.ι ≫ p) := by
  subst M
  simp [quotientCongr]

theorem quotientCongr_projection (h : L = M) :
    (quotientCongr p h).hom ≫ pushout.desc p (𝟙 B) (Category.comp_id _).symm =
      pushout.desc p (𝟙 B) (Category.comp_id _).symm := by
  subst M
  simp [quotientCongr]

variable {G : GradedGamma.{u}} (A : RigS G) {m n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (s : Fin (n + 1))

theorem collapseIdx_block :
    StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.collapseIdx d I (blockSubset d.toFun s) =
      blockCollapse d.toFun I.val s := by
  classical
  ext c
  simp only [StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.collapseIdx, blockCollapse,
    Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hU, h0, hz | hc⟩
    · exact Or.inl (congrArg RigidSubset.carrier hz)
    · exact Or.inr ⟨h0, hc⟩
  · rintro (rfl | hc)
    · exact ⟨Finset.singleton_subset_iff.2 (blockSubset d.toFun s).base_mem,
        Finset.mem_singleton_self _, Or.inl rfl⟩
    · exact ⟨hc.2.1.1, hc.1, Or.inr hc.2⟩

theorem union_eq_block :
    rUnion A d I (blockSubset d.toFun s) =
      union (A.sec m I) (blockSubset d.toFun s) (blockCollapse d.toFun I.val s) := by
  rw [StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.rUnion_eq_sup, collapseIdx_block]
  rfl

def blockQuotientIso :
    rQuot A d I (blockSubset d.toFun s) ≅
      quotient (A.sec m I) (blockSubset d.toFun s) (blockCollapse d.toFun I.val s) :=
  quotientCongr (rretr A I (blockSubset d.toFun s)) (union_eq_block A d I s)

theorem blockQuotientIso_map :
    rQuotMap A d I (blockSubset d.toFun s) ≫ (blockQuotientIso A d I s).hom =
      quotientMap (A.sec m I) (blockSubset d.toFun s) (blockCollapse d.toFun I.val s) :=
  quotientCongr_left _ _

theorem blockQuotientIso_projection :
    (blockQuotientIso A d I s).hom ≫
        quotientProjection (A.sec m I) (blockSubset d.toFun s) (blockCollapse d.toFun I.val s) =
      rQuotProj A d I (blockSubset d.toFun s) :=
  quotientCongr_projection _ _

theorem blockQuotientIso_inv_projection :
    (blockQuotientIso A d I s).inv ≫ rQuotProj A d I (blockSubset d.toFun s) =
      quotientProjection (A.sec m I) (blockSubset d.toFun s) (blockCollapse d.toFun I.val s) := by
  rw [← blockQuotientIso_projection A d I s, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

def blockFibreHomeo (b : SSet.toTop.obj ((A.sec m I).obj (zeroRS m))) :
    StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre (rQuotProj A d I (blockSubset d.toFun s)) b ≃ₜ
      RealizedFibre (A.sec m I) (blockSubset d.toFun s) (blockCollapse d.toFun I.val s) b where
  toFun x := ⟨SSet.toTop.map (blockQuotientIso A d I s).hom x.val, (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) x.val).symm.trans
      ((congrArg (fun f ↦ SSet.toTop.map f x.val) (blockQuotientIso_projection A d I s)).trans
        x.property)⟩
  invFun x := ⟨SSet.toTop.map (blockQuotientIso A d I s).inv x.val, (ConcreteCategory.congr_hom (SSet.toTop.map_comp _ _) x.val).symm.trans
      ((congrArg (fun f ↦ SSet.toTop.map f x.val) (blockQuotientIso_inv_projection A d I s)).trans
        x.property)⟩
  left_inv x := Subtype.ext (by
    change SSet.toTop.map (blockQuotientIso A d I s).inv
      (SSet.toTop.map (blockQuotientIso A d I s).hom x.val) = x.val
    rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, Iso.hom_inv_id,
      SSet.toTop.map_id]; rfl)
  right_inv x := Subtype.ext (by
    change SSet.toTop.map (blockQuotientIso A d I s).hom
      (SSet.toTop.map (blockQuotientIso A d I s).inv x.val) = x.val
    rw [← ConcreteCategory.comp_apply, ← SSet.toTop.map_comp, Iso.inv_hom_id,
      SSet.toTop.map_id]; rfl)
  continuous_toFun := ((SSet.toTop.map (blockQuotientIso A d I s).hom).hom.continuous.comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((SSet.toTop.map (blockQuotientIso A d I s).inv).hom.continuous.comp
    continuous_subtype_val).subtype_mk _

end StableAdams.SectionedSmashFibration.RigidModelJoin
