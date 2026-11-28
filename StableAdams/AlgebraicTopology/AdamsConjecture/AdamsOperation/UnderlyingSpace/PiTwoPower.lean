module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.PiTwoTorsionFree
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.SectionSimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.FractureSectionPathPower
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.ReedySectionPathPower
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.RankOneFiberDegree StableAdams.ConnectiveComplexKTheory.GammaBar

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture

/-- On every positive rank of the actual RF unary zero section, the marked
Adams operation raises π₂ to the qth power after any return of the basepoint. -/
theorem placMarkedUnaryZeroAdams_piTwo_power (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hm : 1 ≤ Iv J 0) :
    let g := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
    ∀ z (δ : Path (g z) z) (v : HomotopyGroup (Fin 2) _ z),
      Serre.basepointChange δ 2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl v) = v ^ q := by
  have hJ : J ≠ GradedPermCat.zv (FinPt.of 1) := by
    intro h
    subst J
    exact Nat.not_succ_le_zero 0 hm
  let A := arithmeticFractureBGL p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  let f : A ⟶ A := psiAFSTop p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  let _ : SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec 1 J).obj (zeroRS 1))) :=
    (section_simplyConnected_iff (weaklyEquivalent_afsKapAn_plTop_marked p q hpq) 1 J (zeroRS 1)).mpr
      (plTop_section_simplyConnected p analyticBaseVertex J (zeroRS 1))
  let y : (markedGLSection 1 J (zeroRS 1)) _⦋0⦌ :=
    ((tauTop analyticBaseVertex analyticBaseVertex 1 J).app (zeroRS 1)).app _ (topENVtx analyticBaseVertex 1 J (zeroRS 1))
  let x := (sSetTopAdj.unit.app (markedGLSection 1 J (zeroRS 1))).app _ y
  exact rfSectionPathPower f 1 J (zeroRS 1) 2 q
    (markedAFSSection_piTwo_power_along_path p q hpq J hJ x (placMarkedGLZero_piTwo_torsionFree J hJ hm _))

end StableAdams.PLocalStableAdamsConjecture
