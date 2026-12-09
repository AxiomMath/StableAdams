module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.OrbitComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.EvenHomotopyGroups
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

/-- The analytic rational action determines the marked unary Adams action in every even degree in the stable range. -/
theorem placMarkedUnaryZeroAdams_piEven_of_rational (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (k : ℕ) (hm : k+1 ≤ Iv J 0)
    (ha : let a := psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
          let g := (rationalSourceSectionMap a 1 J (zeroRS 1)).hom
          ∀ z (γ : Path (g z) z) (w : HomotopyGroup (Fin (2*k+2)) _ z),
            Serre.basepointChange γ (2*k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl w) = w ^ (q^(k+1))) :
    let g := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
    ∀ z (δ : Path (g z) z) (v : HomotopyGroup (Fin (2*k+2)) _ z),
      Serre.basepointChange δ (2*k+2) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl v) = v ^ (q^(k+1)) := by
  have hJ : J ≠ GradedPermCat.zv (FinPt.of 1) := by
    intro h
    subst J
    exact Nat.not_succ_le_zero k hm
  let A := arithmeticFractureBGL p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  let f : A ⟶ A := psiAFSTop p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  let _ : SimplyConnectedSpace (SSet.toTop.obj ((A.X.sec 1 J).obj (zeroRS 1))) :=
    (section_simplyConnected_iff (weaklyEquivalent_afsKapAn_plTop_marked p q hpq) 1 J (zeroRS 1)).mpr
      (plTop_section_simplyConnected p analyticBaseVertex J (zeroRS 1))
  let y : (markedGLSection 1 J (zeroRS 1)) _⦋0⦌ :=
    ((tauTop analyticBaseVertex analyticBaseVertex 1 J).app (zeroRS 1)).app _ (topENVtx analyticBaseVertex 1 J (zeroRS 1))
  let x := (sSetTopAdj.unit.app (markedGLSection 1 J (zeroRS 1))).app _ y
  apply rfSectionPathPower f 1 J (zeroRS 1) (2*k+2) (q^(k+1))
  intro z δ v
  let a := psiHatAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
  let i := (realizedAFSRationalProjection (kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p)
    (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) 1 J (zeroRS 1)).hom
  have sq := realizedAFSRationalProjection_natural a _
    (psiHatAn_kapAn p (wittComplexEmbedding q) (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)) 1 J (zeroRS 1)
  exact path_power_of_projection _ _ i (congrArg TopCat.Hom.hom sq) (2*k) (q^(k+1)) z δ
    (markedAFSSectionPi_injective p q hpq (2*k) 1 J (zeroRS 1) x
      (placMarkedGLZero_piEven_torsionFree J hJ _ k hm) z) (ha _) v

end StableAdams.PLocalStableAdamsConjecture
