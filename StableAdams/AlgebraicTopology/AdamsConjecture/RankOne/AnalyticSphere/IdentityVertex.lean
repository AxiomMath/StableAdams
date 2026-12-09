module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.NormalizerZeroSection
import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.IdentityVertex
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# The identity vertex of the lifted analytic zero support

The sphere insertion lowers to the same identity vertex through the
literal universe lift and the inactive-grade collapse.
-/

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

private abbrev analyticPiece {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)) :=
  E0an.obj (rigC PZ CT hRT J S)

private def analyticSphereEmptyVertexAt {n : ℕ} (J : Fin n → ℕ)
    {T : Finset (Fin n)} (hT : T = ∅) : (analyticPiece J T) _⦋0⦌ :=
  (eqToHom (congrArg (analyticPiece J) hT.symm)).app (op ⦋0⦌) (analyticSphereEmptyVertex J)

private theorem analyticSphereProductInclE0an_retr_const_at {n : ℕ} (J : Fin n → ℕ)
    {S T : Finset (Fin n)} (hT : T = ∅) (h : T ⊆ S) :
    analyticSphereProductInclE0an J S ≫ E0an.map (retrCT J h) =
      SSet.const (analyticSphereEmptyVertexAt J hT) := by
  subst T
  exact analyticSphereProductInclE0an_retr_const J S

/-- The identity-labelled vertex of the actual lifted rigid zero section. -/
def analyticSphereZeroVertexU (n : ℕ) (I : Vec n) (hI : I ≠ zv (FinPt.of n)) :
    ((rigSObjAnU.X.sec n I).obj (zeroRS n)) _⦋0⦌ :=
  (collapseIsoOfNot hI (idU.obj (analyticPiece (vecI I) (nz (zeroRS n).carrier)))).inv.app
    (op ⦋0⦌) (ULift.up (analyticSphereEmptyVertexAt (vecI I) (nz_zeroRS n)))

private theorem analytic_section_retr {n : ℕ} (I : Vec n) {S T : RS n} (h : T.carrier ⊆ S.carrier) :
    (rigSObjAnU.X.sec n I).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr h) =
      (collapseF (I = zv (FinPt.of n))).map
        (SSet.uliftFunctor.{1, 0}.map (E0an.map (retrCT (vecI I) (nz_mono h)))) := by
  have he : (rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map
      (StableAdams.SectionedFibrationClassification.RigidSubset.retr h) = retrCT (vecI I) (nz_mono h) :=
    ObjectProperty.hom_ext _ (rigidNerveC_retr CT hRT (basepointFixed_SN ZB) (vecI I) h)
  change (collapseF _).map (SSet.uliftFunctor.{1, 0}.map (E0an.map
    ((rigidNerveC CT hRT (basepointFixed_SN ZB) (vecI I)).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr h)))) = _
  rw [he]

private theorem lift_const {A B : SSet.{0}} (v : B _⦋0⦌) :
    SSet.uliftFunctor.{1, 0}.map (SSet.const (X := A) v) =
      SSet.const (Y := SSet.uliftFunctor.{1, 0}.obj B) (ULift.up v) :=
  rfl

private theorem collapse_retr_const {c : Prop} (hc : ¬ c) {K A B : SSet.{0}}
    (f : K ⟶ A) (g : A ⟶ B) (v : B _⦋0⦌) (h : f ≫ g = SSet.const v) :
    (SSet.uliftFunctor.{1, 0}.map f ≫ (collapseIsoOfNot hc (idU.obj A)).inv) ≫
        (collapseF c).map (SSet.uliftFunctor.{1, 0}.map g) =
      SSet.const ((collapseIsoOfNot hc (idU.obj B)).inv.app (op ⦋0⦌) (ULift.up v)) := by
  let F := SSet.uliftFunctor.{1, 0}
  let a := collapseIsoOfNot hc (F.obj A)
  let b := collapseIsoOfNot hc (F.obj B)
  have e := collapse_iso_natural hc (F.map g)
  have he : a.inv ≫ (collapseF c).map (F.map g) = F.map g ≫ b.inv :=
    (Iso.inv_comp_eq _).mpr (((Iso.eq_comp_inv _).mpr e).trans (Category.assoc _ _ _))
  change (F.map f ≫ a.inv) ≫ _ = _
  rw [Category.assoc, he, ← Category.assoc, ← F.map_comp, h]
  exact (congrArg (· ≫ b.inv) (lift_const v)).trans (SSet.const_comp _ _)

/-- The lifted sphere insertion lowers to the constant identity vertex. -/
theorem analyticSphereProductInclRigSU_retr_const (n : ℕ) (I : Vec n) (S : RS n)
    (hI : I ≠ zv (FinPt.of n)) :
    analyticSphereProductInclRigSU n I S hI ≫
        (rigSObjAnU.X.sec n I).map (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le n S)) =
      SSet.const (analyticSphereZeroVertexU n I hI) := by
  rw [analytic_section_retr]
  unfold analyticSphereProductInclRigSU analyticSphereZeroVertexU
  exact collapse_retr_const hI _ _ _
    (analyticSphereProductInclE0an_retr_const_at (vecI I) (nz_zeroRS n) (nz_mono (zeroRS_le n S)))

end StableAdams.ArithmeticFractureSquare.PointNerve

namespace StableAdams.RankOneFiberDegree

/-- The exact positive unary raw sphere lies over the identity vertex of
the lifted analytic section. -/
theorem positiveAnalyticUnaryInclRigSU_lower (m : ℕ) :
    positiveAnalyticUnaryInclRigSU m ≫
        (rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).map
          (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le 1 rankOneSupport)) =
      SSet.const (analyticSphereZeroVertexU 1 (positiveAnalyticUnaryGrade m)
        (positiveAnalyticUnaryGrade_ne_zero m)) := by
  unfold positiveAnalyticUnaryInclRigSU
  rw [Category.assoc, analyticSphereProductInclRigSU_retr_const, SSet.comp_const]

end StableAdams.RankOneFiberDegree
