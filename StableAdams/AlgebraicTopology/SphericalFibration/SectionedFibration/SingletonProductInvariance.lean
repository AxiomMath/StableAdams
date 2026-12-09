module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.ProductCriterion
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedFibrationInvariance
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {G : GradedGamma.{u}} (A : RigS G) (n : ℕ) (I : Vec n)

abbrev productBaseArrow (S : Rig n) := slift fun j : Crd S ↦ singletonBaseMap A n I j.val
abbrev productProjection (S : Rig n) := spiMap fun j : Crd S ↦ singletonProjection A n I j.val
abbrev productTotalArrow (S : Rig n) := productArrow (A.sec n I) (singletonMap A n I) S

def ProductCartesian (S : Rig n) : Prop :=
  ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact (productBaseArrow A n I S)
    (productProjection A n I S) (rretr A I S) (productTotalArrow A n I S)
    (product_square (singletonProjection A n I) (A.sec n I) (singletonBaseMap A n I)
      (singletonMap A n I) (singleton_base A n I) S)

theorem clause2_iff_cartesian
    (hA : ∀ (k : ℕ) (J : Vec k) (V : RS k),
      SSet.modelCategoryQuillen.J.rlp (rretr A J V)) :
    Clause2 A n I ↔ ∀ S, ProductCartesian A n I S := by
  apply forall_congr'
  intro S
  exact (original_fibres_iff_comparison_weak
    (singletonProjection A n I) (singletonSection A n I) (singleton_section_projection A n I)
    (A.sec n I) (singletonBaseMap A n I) (singletonMap A n I)
    (singleton_base A n I) (singleton_point A n I) (fun i ↦ hA _ _ _) (hA n I) S).trans
    (comparison_weak_iff_product_cartesian _ _ _ _ _ _ _ _ (fun i ↦ hA _ _ _) S)

variable {G' : GradedGamma.{u}} {A} {B : RigS G'} (f : RigSHom A B)

theorem singletonMap_natural (i : Fin n) :
    f.φ n I (sing i) ≫ singletonMap B n I i =
      singletonMap A n I i ≫ f.φ 1 (singletonGrade n I i) (fullRS 1) :=
  SectionMaps.liftTo_natural A (FinPt.proj n i) I _ _ _ f

theorem product_cartesian_iff (S : Rig n)
    (hw : ∀ (k : ℕ) (J : Vec k) (V : RS k), SSetW.IsWeakEquivalence (f.φ k J V)) :
    ProductCartesian A n I S ↔ ProductCartesian B n I S := by
  refine PointedSimplicialSetModel.sSet_isHomotopyCartesian_iff_of_weakEquivalence _ _ _ _ _ _ _ _ _ _
    (f.φ n I (zeroRS n))
    (spiMap fun j : Crd S ↦ f.φ 1 (singletonGrade n I j.val) (fullRS 1))
    (spiMap fun j : Crd S ↦ f.φ 1 (singletonGrade n I j.val) (zeroRS 1))
    (f.φ n I S) ?_ ?_ ?_ ?_ (hw _ _ _) (isWeakEquivalence_spiMap _ fun j ↦ hw _ _ _)
      (isWeakEquivalence_spiMap _ fun j ↦ hw _ _ _) (hw _ _ _)
  · apply shom_ext
    intro j
    simp only [productBaseArrow, Category.assoc, spiMap_π, slift_π_assoc, slift_π]
    exact (SectionMaps.baseAct_natural A (FinPt.proj n j.val) I f).symm
  · apply shom_ext
    intro j
    simp only [productProjection, Category.assoc, spiMap_π, spiMap_π_assoc]
    exact congrArg (sπ j ≫ ·) (rretr_natural f (singletonGrade n I j.val) (fullRS 1))
  · exact rretr_natural f _ _
  · apply shom_ext
    intro j
    simp only [productTotalArrow, productArrow, Category.assoc, spiMap_π, slift_π_assoc,
      slift_π]
    rw [← singletonMap_natural n I f, ← Category.assoc, f.φ_natural, Category.assoc]

theorem clause2_iff
    (hA : ∀ (k : ℕ) (J : Vec k) (V : RS k),
      SSet.modelCategoryQuillen.J.rlp (rretr A J V))
    (hB : ∀ (k : ℕ) (J : Vec k) (V : RS k),
      SSet.modelCategoryQuillen.J.rlp (rretr B J V))
    (hw : ∀ (k : ℕ) (J : Vec k) (V : RS k), SSetW.IsWeakEquivalence (f.φ k J V)) :
    Clause2 A n I ↔ Clause2 B n I :=
  (clause2_iff_cartesian A n I hA).trans
    ((forall_congr' fun S ↦ product_cartesian_iff n I f S hw).trans
      (clause2_iff_cartesian B n I hB).symm)

end StableAdams.SectionedFibrationInvariance
