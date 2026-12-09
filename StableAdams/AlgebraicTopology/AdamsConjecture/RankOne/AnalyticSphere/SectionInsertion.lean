module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ProductInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.AnalyticSphere.UniverseLift
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticAdamsOperation
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.AdamsOperation
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# The positive sphere enters the exact marked analytic section

The identity-label insertion commutes with Adams after the literal universe
lift and inactive collapse. At positive unary rank the support product has
one coordinate.
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneNorm StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- Insert the actual fibre into the lifted and normalized analytic section. -/
def analyticSphereProductInclRigSU (n : ℕ) (I : Vec n) (S : RS n) (hI : I ≠ zv (FinPt.of n)) :
    SSet.uliftFunctor.{1, 0}.obj (diagSing (anSphXG fixedSN (vecI I) (nz S.carrier))) ⟶
      (rigSObjAnU.X.sec n I).obj S :=
  SSet.uliftFunctor.{1, 0}.map (analyticSphereProductInclE0an (vecI I) (nz S.carrier)) ≫
    (collapseIsoOfNot hI ((E0an ⋙ idU).obj (rigC PZ CT hRT (vecI I) (nz S.carrier)))).inv

private theorem analyticSpherePower_rigSection (n : ℕ) (I : Vec n) (S : RS n)
    (q : ℕ) (hq : 0 < q) :
    (psiAnRigSU q hq).φ n I S =
      (collapseF (I = zv (FinPt.of n))).map
        ((E0an ⋙ idU).map (homRCC CT hRT hRT (psiSNHom q hq) (vecI I) (nz S.carrier))) :=
  rfl

/-- The strict power square survives lifting and inactive collapse. -/
theorem analyticSphereProductInclRigSU_psi (n : ℕ) (I : Vec n) (S : RS n)
    (hI : I ≠ zv (FinPt.of n)) (q : ℕ) (hq : 0 < q)
    (hS : ∀ i : Fin (nz S.carrier).card, 0 < vecI I (sEnum (nz S.carrier) i)) :
    analyticSphereProductInclRigSU n I S hI ≫ (psiAnRigSU q hq).φ n I S =
      SSet.uliftFunctor.{1, 0}.map
        (diagSingMap (analyticSphereProductPower (vecI I) (nz S.carrier) q)) ≫
          analyticSphereProductInclRigSU n I S hI := by
  rw [analyticSpherePower_rigSection]
  unfold analyticSphereProductInclRigSU
  exact collapse_sq hI (analyticSphereProductInclE0an (vecI I) (nz S.carrier))
    (E0an.map (homRCC CT hRT hRT (psiSNHom q hq) (vecI I) (nz S.carrier)))
    (diagSingMap (analyticSphereProductPower (vecI I) (nz S.carrier) q))
    (analyticSphereProductInclE0an_psi (vecI I) (nz S.carrier) q hq hS)

end StableAdams.ArithmeticFractureSquare.PointNerve

namespace StableAdams.RankOneFiberDegree

/-- The positive unary rank vector with coefficient `m + 1`. -/
abbrev positiveAnalyticUnaryGrade (m : ℕ) : Vec 1 := RankLocal.vecOne (m + 1)

theorem positiveAnalyticUnaryGrade_ne_zero (m : ℕ) :
    positiveAnalyticUnaryGrade m ≠ zv (FinPt.of 1) := by
  intro h
  have h' := congrArg (fun I : Vec 1 => I.1 (1 : Fin 2)) h
  simp [positiveAnalyticUnaryGrade, RankLocal.vecOne, zv] at h'

theorem positiveAnalyticUnaryGrade_vecI (m : ℕ) :
    vecI (positiveAnalyticUnaryGrade m) = fun _ : Fin 1 => m + 1 := by
  funext t
  simp [vecI, positiveAnalyticUnaryGrade, RankLocal.vecOne]

private def unarySphereIsoAt (m : ℕ) {J : Fin 1 → ℕ} (hJ : J = fun _ => m + 1) :
    sphTop (m + 1) ≅ anSphXG fixedSN J (nz rankOneSupport.carrier) := by
  subst J
  refine NatIso.ofComponents (fun s => ?_) (fun α => ?_)
  · refine TopCat.isoOfHomeo
      { toFun := fun x _ => x
        invFun := fun x => x k0
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun j => congrArg x (Subsingleton.elim k0 j)
        continuous_toFun := continuous_pi fun _ => continuous_id
        continuous_invFun := continuous_apply k0 }
  · exact ConcreteCategory.hom_ext _ _ fun _ => rfl

private theorem unarySphereIsoAt_power (m q : ℕ) {J : Fin 1 → ℕ} (hJ : J = fun _ => m + 1) :
    (unarySphereIsoAt m hJ).hom ≫ analyticSphereProductPower J (nz rankOneSupport.carrier) q =
      powTopSK q (m + 1) ≫ (unarySphereIsoAt m hJ).hom := by
  subst J
  rfl

/-- The full-support product of the actual analytic unary grade has one factor. -/
def positiveAnalyticUnarySphereIso (m : ℕ) :
    sphTop (m + 1) ≅ anSphXG fixedSN (vecI (positiveAnalyticUnaryGrade m)) (nz rankOneSupport.carrier) :=
  unarySphereIsoAt m (positiveAnalyticUnaryGrade_vecI m)

/-- Insert the lifted raw sphere into the actual positive unary full support. -/
def positiveAnalyticUnaryInclRigSU (m : ℕ) :
    positiveAnalyticSphereRawU m ⟶
      (rigSObjAnU.X.sec 1 (positiveAnalyticUnaryGrade m)).obj rankOneSupport :=
  SSet.uliftFunctor.{1, 0}.map (diagSingMap (positiveAnalyticUnarySphereIso m).hom) ≫
    analyticSphereProductInclRigSU 1 (positiveAnalyticUnaryGrade m) rankOneSupport
      (positiveAnalyticUnaryGrade_ne_zero m)

/-- At every positive unary rank, Adams restricts strictly to the inserted
literal raw sphere power. -/
theorem positiveAnalyticUnaryInclRigSU_psi (m q : ℕ) (hq : 0 < q) :
    positiveAnalyticUnaryInclRigSU m ≫ (psiAnRigSU q hq).φ 1 (positiveAnalyticUnaryGrade m)
      rankOneSupport = positiveAnalyticSphereRawPowerU m q ≫ positiveAnalyticUnaryInclRigSU m := by
  have hs (i : Fin (nz rankOneSupport.carrier).card) :
      0 < vecI (positiveAnalyticUnaryGrade m) (sEnum (nz rankOneSupport.carrier) i) := by
    rw [positiveAnalyticUnaryGrade_vecI]
    exact Nat.succ_pos m
  unfold positiveAnalyticUnaryInclRigSU positiveAnalyticSphereRawPowerU
  rw [Category.assoc, analyticSphereProductInclRigSU_psi _ _ _ _ q hq hs, ← Category.assoc,
    ← Functor.map_comp, ← dsm_comp]
  unfold positiveAnalyticUnarySphereIso
  rw [unarySphereIsoAt_power, dsm_comp, Functor.map_comp, Category.assoc]

end StableAdams.RankOneFiberDegree
