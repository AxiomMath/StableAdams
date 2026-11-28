module

public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.BlockQuotient.FiberLiftScalar
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.PositiveSingletonDegree
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.SingletonDegree

@[expose] public section

/-! The actual marked Adams endpoint on each structural smash quotient. -/

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration
open scoped unitInterval

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

namespace StableAdams.SectionedFibrationClassification.CBar

open private markedMultigradeBaseSimplyConnected from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.PositiveSingletonDegree

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "pre" => AFS.afsObj (kapAn p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p))
local notation "ψ" => psiAFSTop p E (completedPointBaseVertex p) (pairingBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p) (etaleBaseVertex p)
local notation "Y" => (RF.obj pre).X
local notation "Zat(" n "," J ")" => SSet.toTop.obj (((Y).sec n J).obj (zeroRS n))

/-- In the actual marked row every supplied return lift of the Adams
endomorphism of a structural block quotient has degree q to the sum of the
block ranks, measured in twice that sum's homological degree. -/
theorem rf_principal_frame_marked_block_lift_degree (hpq : p ≠ q)
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (J : Vec m) (i : Fin n)
    (b : Zat(m, J)) (γ : Path (realizedSectionMap (RF.map ψ) m J (zeroRS m) b) b)
    (L : C(fiberTop (realizedBlockProjection Y d J i) b × I,
      SSet.toTop.obj (rQuot Y d J (blockSubset d.toFun i.succ))))
    (hL : ∀ z, realizedBlockProjection Y d J i (L z) = γ z.2)
    (h₀ : ∀ z, L (z, 0) = (replacedBlockFibreMap ψ d J i b z).val) :
    nH (RP.{1} p) (2 * (MonoidGamma.push d J).val i.succ)
      (TopCat.toSSet.map (fibreLiftEndpoint (realizedBlockProjection Y d J i) γ L hL)) =
      q ^ ((MonoidGamma.push d J).val i.succ) • 𝟙 _ := by
  let K := MonoidGamma.push d J
  let b' := realizedStructuralBase Y d J b
  let _ : SimplyConnectedSpace Zat(n, MonoidGamma.push d J) :=
    markedMultigradeBaseSimplyConnected p q hpq n K
  exact replacedBlockFibreLiftEndpoint_scalar ψ d J i b (RP.{1} p)
    (2 * K.val i.succ) (q ^ (K.val i.succ))
    ((isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq).structuralSmash d J i.succ (Fin.succ_ne_zero i))
    (rf_principal_frame_marked_singleton_degree p q hpq n K i b') γ L hL h₀

end StableAdams.SectionedFibrationClassification.CBar
