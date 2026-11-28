module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.PositiveSingletonDegree
import all StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.PositiveSingletonDegree
import all StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.PointedFiber
import all StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonFiberProjection
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.WeaklyContractibleFiber

@[expose] public section

/-! The marked Adams degree in every singleton, including the strict rank-zero unit. -/

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.SerreLocal StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.RankOneFiberDegree
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace StableAdams.SectionedFibrationClassification.CBar

open private markedMultigradeBaseSimplyConnected from StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberDegree.SphereFiber.PositiveSingletonDegree
open private forget_marked from StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.PointedFiber
open private singletonCoordinateHomeomorph from StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonFiberProjection

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime]

local notation "E" => StableAdams.ArithmeticFractureSquare.wittComplexEmbedding q
local notation "P" => completedPointBaseVertex p
local notation "S" => pairingBaseVertex p
local notation "M" => etaleBaseVertex p
local notation "pre" => AFS.afsObj (kapAn p E P S M M M)
local notation "ψ" => psiAFSTop p E P S M M M
local notation "Zat(" n "," J ")" => SSet.toTop.obj (((RF.obj pre).X.sec n J).obj (zeroRS n))

/-- At rank zero the literal fibre model is the point. The Adams action
therefore acts trivially on the actual anchored homology in every degree. -/
theorem rf_principal_frame_marked_singleton_zero_identity (hpq : p ≠ q)
    (n : ℕ) (J : Vec n) (i : Fin n) (h₀ : J.val i.succ = 0)
    (b : Zat(n, J)) (k : ℕ) :
    letI := markedMultigradeBaseSimplyConnected p q hpq n J
    anchoredReplacedFibreHomologyMap (RP.{1} p) k ψ n J (sing i) b b = 𝟙 _ := by
  let _ := markedMultigradeBaseSimplyConnected p q hpq n J
  let Y := realizedFactors (singularLocalTwoSphere p) (fun j : Fin n ↦ J.val j.succ)
  let W := TopCat.of (Y.Y i)
  let _ : Subsingleton W := realizedFactors_zero (singularLocalTwoSphere p)
    (fun j : Fin n ↦ J.val j.succ) i h₀
  let _ : Unique W := ⟨⟨Y.y₀ i⟩, fun _ => Subsingleton.elim _ _⟩
  let π := realizedProjection (RF.obj pre) n J (sing i)
  have hf : TopWE (fiberTop π b) (TopCat.of (Fobj Y (sing i))) :=
    forget_marked ((isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq).fibreModel n J (sing i) b)
  have hw : TopWE (fiberTop π b) W := hf.trans (TopWE.of_homeo (singletonCoordinateHomeomorph Y i))
  exact anchoredStrictFibreMap_eq_id_of_weakPoint (RP.{1} p) k
    (replacedProjection_serre pre n J (sing i))
    (realizedSectionMap (RF.map ψ) n J (sing i))
    (realizedSectionMap (RF.map ψ) n J (zeroRS n))
    (realizedSectionMap_projection (RF.map ψ) n J (sing i)) b hw

/-- At every anchor the actual marked singleton fibre map has scalar q raised
to the complex rank in twice that rank's homological degree. -/
theorem rf_principal_frame_marked_singleton_degree (hpq : p ≠ q)
    (n : ℕ) (J : Vec n) (i : Fin n) (b : Zat(n, J)) :
    letI := markedMultigradeBaseSimplyConnected p q hpq n J
    anchoredReplacedFibreHomologyMap (RP.{1} p) (2 * J.val i.succ) ψ n J (sing i) b b =
      q ^ (J.val i.succ) • 𝟙 _ := by
  let _ := markedMultigradeBaseSimplyConnected p q hpq n J
  cases h : J.val i.succ with
  | zero =>
    simpa only [Nat.mul_zero, pow_zero, one_nsmul] using
      rf_principal_frame_marked_singleton_zero_identity p q hpq n J i h b 0
  | succ m =>
    exact rf_principal_frame_marked_singleton_scalar p q hpq n J i m h b

end StableAdams.SectionedFibrationClassification.CBar
