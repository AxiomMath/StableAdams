module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.PointFiberCriterion
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {G : GradedGamma.{u}} (A : RigS G) {m k : ℕ}
  (d : FinPt.of m ⟶ FinPt.of k) (I : Vec m) (s : Fin (k + 1))

def StructuralCartesian : Prop :=
  ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact (SectionMaps.baseAct A d I)
    (rretr A (MonoidGamma.push d I) (targetSingleton s))
    (rQuotProj A d I (blockSubset d.toFun s))
    (structuralQuotientMap A d I s) (structural_base A d I s).symm

theorem clause3_iff_cartesian
    (hp : ∀ V : RS m, SSet.modelCategoryQuillen.J.rlp (rretr A I V))
    (hq : SSet.modelCategoryQuillen.J.rlp
      (rretr A (MonoidGamma.push d I) (targetSingleton s))) :
    Clause3 A d I s ↔ StructuralCartesian A d I s := by
  have hc := simplicial_strict_cartesian_iff
    (rQuotProj A d I (blockSubset d.toFun s))
    (rretr A (MonoidGamma.push d I) (targetSingleton s))
    (structuralQuotientMap A d I s) (SectionMaps.baseAct A d I)
    (structural_base A d I s).symm
    (fun b ↦ StableAdams.ArithmeticFractureSquare.CanonicalFibreSource.actual_strict_to_mapping_path_weak
      A d I (blockSubset d.toFun s) b (fun V _ ↦ hp V)) hq
  exact hc.symm

variable {G' : GradedGamma.{u}} {A} {B : RigS G'} (f : RigSHom A B)

theorem structural_cartesian_iff
    (hw : ∀ (n : ℕ) (J : Vec n) (V : RS n), SSetW.IsWeakEquivalence (f.φ n J V)) :
    StructuralCartesian A d I s ↔ StructuralCartesian B d I s := by
  refine PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (f.φ m I (zeroRS m))
    (f.φ k (MonoidGamma.push d I) (targetSingleton s))
    (f.φ k (MonoidGamma.push d I) (zeroRS k))
    (rQuotMapH f d I (blockSubset d.toFun s))
    ?_ ?_ ?_ ?_ (hw _ _ _) (hw _ _ _) (hw _ _ _) ?_
  · exact (SectionMaps.baseAct_natural A d I f).symm
  · exact rretr_natural f _ _
  · exact (rQuotMapH_proj f d I _).symm
  · exact (SectionMaps.pdTo_natural A d I _ _ _ f).symm
  · exact StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.weq_rQuotMapH_of_weak d I _ f
      (fun V _ ↦ hw m I V)

theorem clause3_iff
    (hA : ∀ (n : ℕ) (J : Vec n) (V : RS n),
      SSet.modelCategoryQuillen.J.rlp (rretr A J V))
    (hB : ∀ (n : ℕ) (J : Vec n) (V : RS n),
      SSet.modelCategoryQuillen.J.rlp (rretr B J V))
    (hw : ∀ (n : ℕ) (J : Vec n) (V : RS n), SSetW.IsWeakEquivalence (f.φ n J V)) :
    Clause3 A d I s ↔ Clause3 B d I s :=
  (clause3_iff_cartesian A d I s (hA m I) (hA _ _ _)).trans
    ((structural_cartesian_iff d I s f hw).trans
      (clause3_iff_cartesian B d I s (hB m I) (hB _ _ _)).symm)

end StableAdams.SectionedFibrationInvariance
