module

import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.SectionInsertion
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.FiberHomology.ComparisonNaturality
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.DetectorEquivariance
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.CoefficientScalar

@[expose] public section

/-!
# The Adams degree on the actual positive unary arithmetic fibre

At the actual arithmetic anchors, the analytic rational comparison is
an equivariant monomorphism on localized homology.
-/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace StableAdams.RankOneFiberDegree

open private analyticUnaryPower analyticUnarySection from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.FiberInsertion
open private markedAnalyticRationalBase_simplyConnected from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticRationalFiber.FractureDiagramScalar

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hpq : p ≠ q)
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (m : ℕ)

private abbrev kappa := kapAn p E eP eS eE e₁ e₃

private theorem endomorphism_eq_nsmul_of_mono {C : Type*} [Category C] [Preadditive C]
    {X Y : C} (D : X ⟶ Y) [Mono D] (A : X ⟶ X) (T : Y ⟶ Y) (a : ℕ)
    (hs : A ≫ D = D ≫ T) (hT : T = a • 𝟙 Y) : A = a • 𝟙 X := by
  apply (cancel_mono D).mp
  rw [hs, hT, Preadditive.comp_nsmul, Preadditive.nsmul_comp, Category.comp_id, Category.id_comp]

include hpq hz in
/-- The actual Adams power acts by `q^(m+1)` on the replaced arithmetic
fibre over each anchor. The detector is available for the selected
arithmetic ladder by `selectedPositiveUnaryAFS_hasRationalFibreDetector`. -/
theorem positiveUnaryAFS_adamsFibre_scalar
    (hd : HasAFSRationalFibreDetector (RP.{1} p) (2 * m + 2)
      (kappa p E eP eS eE e₁ e₃) 1 (positiveAnalyticUnaryGrade m) rankOneSupport)
    (x : SSet.toTop.obj (((afsObj (kappa p E eP eS eE e₁ e₃)).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (y : SSet.toTop.obj
      (((RF.obj (afsObj (kappa p E eP eS eE e₁ e₃))).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (z : rationalSourceRealization.obj (((hatAn p E eP eS eE e₁).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1)))
    (w : rationalSourceRealization.obj ((rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :
    let _ : SimplyConnectedSpace (SSet.toTop.obj
      (((RF.obj (afsObj (kappa p E eP eS eE e₁ e₃))).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :=
        (section_replacement_simplyConnected_iff (afsObj (kappa p E eP eS eE e₁ e₃))
          1 (positiveAnalyticUnaryGrade m) (zeroRS 1)).mp hd.1
    anchoredReplacedFibreHomologyMap (RP.{1} p) (2 * m + 2)
      (psiAFSTop p E eP eS eE e₁ e₃) 1 (positiveAnalyticUnaryGrade m) rankOneSupport y y =
      q ^ (m + 1) • 𝟙 _ := by
  let _ : SimplyConnectedSpace (SSet.toTop.obj
      (((RF.obj (afsObj (kappa p E eP eS eE e₁ e₃))).X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) :=
    (section_replacement_simplyConnected_iff (afsObj (kappa p E eP eS eE e₁ e₃))
      1 (positiveAnalyticUnaryGrade m) (zeroRS 1)).mp hd.1
  let _ : SimplyConnectedSpace (rationalSourceRealization.obj
      ((rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).obj (zeroRS 1))) := markedAnalyticRationalBase_simplyConnected m
  let R := RP.{1} p
  let d := 2 * (m + 1)
  let D := actualAnalyticRationalFibreDetector p E eP eS eE e₁ e₃ hpq hz R d 1 (positiveAnalyticUnaryGrade m)
    rankOneSupport hd x y z w
  have hD : Mono D := actualAnalyticRationalFibreDetector_mono p E eP eS eE e₁ e₃ hpq hz R d 1 (positiveAnalyticUnaryGrade m)
    rankOneSupport hd x y z w
  have hs := actualAnalyticRationalFibreDetector_equivariant p E eP eS eE e₁ e₃ hpq hz R d 1 (positiveAnalyticUnaryGrade m)
    rankOneSupport hd x y z w
  dsimp only at hs
  have ht := positiveAnalyticUnaryRationalDiagramPower_scalar_coeff R m q (Fact.out : q.Prime).pos w
  dsimp only [analyticUnaryPower, analyticUnarySection] at ht
  let power := StableAdams.ArithmeticFractureSquare.RigidReedyU.secNat (psiAnRigSU q (Fact.out : q.Prime).pos) 1 (positiveAnalyticUnaryGrade m)
  let _ : SimplyConnectedSpace
      (((rationalDiagramFunctor (RS 1)).obj (rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m))).obj (zeroRS 1)) :=
    markedAnalyticRationalBase_simplyConnected m
  let T := diagramFibreMap R d ((rationalDiagramFunctor (RS 1)).map power)
    (StableAdams.SectionedFibrationClassification.RigidSubset.retr (zeroRS_le 1 rankOneSupport)) w w
  have hT : T = q ^ (m + 1) • 𝟙 _ := ht
  let A := anchoredReplacedFibreHomologyMap R d
    (psiAFSTop p E eP eS eE e₁ e₃) 1 (positiveAnalyticUnaryGrade m) rankOneSupport y y
  change A = q ^ (m + 1) • 𝟙 _
  exact endomorphism_eq_nsmul_of_mono D A T (q ^ (m + 1)) hs hT

end StableAdams.RankOneFiberDegree
