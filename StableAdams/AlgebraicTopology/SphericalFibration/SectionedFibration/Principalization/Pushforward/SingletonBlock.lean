module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.BlockMap
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.EquivalenceSubspace.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u
namespace StableAdams.PrincipalizationPushforward

theorem sourceSupport_singleton {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (i : Fin n) :
    sourceSupport d (sing i) = blockSubset d.toFun i.succ := by
  apply RigidSubset.ext
  ext a
  rw [sourceSupport_mem]
  change (a = 0 ∨ (d.toFun a ∈ (sing i).carrier ∧ d.toFun a ≠ 0)) ↔
    a ∈ pointedFibre d.toFun 0 i.succ
  rw [mem_pointedFibre]
  simp only [sing, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨h | h, h0⟩)
    · exact Or.inl h
    · exact (h0 h).elim
    · exact Or.inr h
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inr h, h ▸ Fin.succ_ne_zero i⟩

theorem factor_heq {m : ℕ} (Y : CWFactors.{u} m) {U V : RS m}
    (h : U = V) (x : Fobj Y U) (y : Fobj Y V)
    (he : ∀ (a : Crd U) (b : Crd V), a.val = b.val →
      HEq (coord Y x a) (coord Y y b)) : HEq x y := by
  subst V
  have hxy : x = y := funext fun a => eq_of_heq (he a a rfl)
  rw [hxy]

theorem singleton_grouping_heq (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (i : Fin n)
    (x : Fobj (factors X I) (sourceSupport d (sing i))) :
    HEq x (blockGrouping d (sing i) (factors X I) x (ci i)) := by
  apply factor_heq (factors X I) (sourceSupport_singleton d i)
  intro a b hab
  change HEq (coord (factors X I) x a)
    (coord (factors X I) x (blockSourceIndex d (sing i) (ci i) b))
  have he : a = blockSourceIndex d (sing i) (ci i) b := Subtype.ext hab
  rw [he]

theorem structural_family_congr {G : GradedGamma.{u}} (A : RigS G)
    (X : SmashPow.PtSSet.{u}) {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n)
    (I : Vec m) (p : NE (factors X I) (sections A m I))
    {U V : RS m} (hUV : U = V) (S : RS n)
    (hU : (imageRS d I U).carrier ⊆ S.carrier)
    (hV : (imageRS d I V).carrier ⊆ S.carrier)
    (x : Fobj (factors X I) U) (y : Fobj (factors X I) V) (hxy : HEq x y) :
    structural A d I U S hU ((nat p).val U x) =
      structural A d I V S hV ((nat p).val V y) := by
  subst V
  cases hxy
  rfl

def singletonGradeHomeo (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (i : Fin n) :
    Fobj (factors X (MonoidGamma.push d I)) (sing i) ≃ₜ
      RV X (∑ a ∈ Finset.univ.filter (fun a => d.toFun a = i.succ), I.val a) :=
  (insHomeo (factors X (MonoidGamma.push d I)) i).symm.trans
    (GradeTree.rankCast X (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero i)).symm).symm

theorem singletonGradeHomeo_blockMap (X : SmashPow.PtSSet.{u}) {m n : ℕ}
    (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (i : Fin n)
    (hp : 0 < ∑ a ∈ Finset.univ.filter (fun a => d.toFun a = i.succ), I.val a)
    (x : Fobj (factors X I) (sourceSupport d (sing i))) :
    singletonGradeHomeo X d I i (blockMap X d I (sing i) x) =
      blockTensor d.toFun I.val i.succ d.map_zero (Fin.succ_ne_zero i) hp X
        (blockGrouping d (sing i) (factors X I) x (ci i)) := by
  change (GradeTree.rankCast X (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero i)).symm).symm
    (GradeTree.rankCast X (MonoidGamma.push_apply_ne d I (Fin.succ_ne_zero i)).symm
      (blockQuotient d.toFun I.val i.succ d.map_zero (Fin.succ_ne_zero i) X
        (blockGrouping d (sing i) (factors X I) x (ci i)))) = _
  rw [Homeomorph.symm_apply_apply, blockQuotient_positive _ _ _ _ _ _ hp]

end StableAdams.PrincipalizationPushforward
