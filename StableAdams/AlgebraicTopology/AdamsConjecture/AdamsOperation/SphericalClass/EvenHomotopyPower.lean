module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import StableAdams.AlgebraicTopology.Completion.Rational.HomotopyGroups
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.KTheory.BU.SimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.OfStableBU
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.EvenPostnikov
import StableAdams.AlgebraicTopology.KTheory.Grassmannian.HomotopyGroup.StableBU
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.AnalyticPowerDetection
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.ModP
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.AlgebraicPermutativeCategories StableAdams.GammaSpaceHomotopyTheory

noncomputable section
namespace StableAdams.RankOneFiberDegree

private abbrev singStableBU := TopCat.toSSet.obj (TopCat.of BUst)
private abbrev realStableBU := SSet.toTop.obj singStableBU

private theorem stableBU_sphericalClass_of_counit (k : ℕ)
    (h : HasRationalSphericalClass (TopCat.of (ULift.{1} realStableBU)) k) :
    HasRationalSphericalClass (TopCat.of (ULift.{1} BUst)) k := by
  let ε := (sSetTopAdj.counit.app (TopCat.of BUst)).hom
  let down := (Homeomorph.ulift : ULift.{1} realStableBU ≃ₜ realStableBU)
  let up := (Homeomorph.ulift.symm : BUst ≃ₜ ULift.{1} BUst)
  let f := up.toHomotopyEquiv.toFun.comp (ε.comp down.toHomotopyEquiv.toFun)
  have hf : IsCubicalWeakEquivalence f := (isCubicalWeakEquivalence_homeomorph up).comp
    ((SingularCounitTriad.isCubicalWeakEquivalence_counit (TopCat.of BUst)).comp
      (isCubicalWeakEquivalence_homeomorph down))
  exact (hasRationalSphericalClass_iff_of_topWE (TopWE.of_weq f hf) k).mp h

/-- Every positive even degree of the lifted stable Grassmannian has a nonzero rational spherical class. -/
theorem stableBU_liftedSphericalClass (k : ℕ) :
    HasRationalSphericalClass (TopCat.of (ULift.{1} BUst)) (2*k) := by
  let _ : SimplyConnectedSpace realStableBU := sc_sing (TopCat.of BUst)
  let z : realStableBU := Classical.choice inferInstance
  let hab (a b : HomotopyGroup.Pi 1 realStableBU z) : a*b = b*a :=
    (SphereDegreeGen.subsingleton_pi1_of_simplyConnected z).elim _ _
  apply stableBU_sphericalClass_of_counit
  exact postnikovEven_liftedSphericalClass (hasPointedCWType_real singStableBU z) hab
    (fun j => ⟨realizedSingStableBUPi_evenInt j z⟩) (fun j => realizedSingStableBUPi_odd_subsingleton j z) k

end StableAdams.RankOneFiberDegree

namespace StableAdams.PLocalStableAdamsConjecture

/-- For every nonzero rank in the stable range, the constructed marked Adams map has the
classical Adams power on the positive even homotopy groups of its unary base section. -/
theorem placMarkedUnaryZeroAdams_piEven_power (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (k : ℕ) (hm : k+1 ≤ Iv J 0) :
    let f := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
    ∀ x (δ : Path (f x) x) (v : HomotopyGroup (Fin (2*k+2)) _ x),
      basepointChange δ (2*k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl v) = v ^ (q^(k+1)) := by
  have hJ : J ≠ GradedPermCat.zv (FinPt.of 1) := by
    rintro rfl
    exact Nat.not_succ_le_zero k hm
  apply placMarkedUnaryZeroAdams_piEven_of_one_spherical_class p q hpq J k hm
  exact markedHatAn_sphericalWitness_of_stableBU p q hpq J hJ (2*k) (by omega) (stableBU_liftedSphericalClass k)

end StableAdams.PLocalStableAdamsConjecture
