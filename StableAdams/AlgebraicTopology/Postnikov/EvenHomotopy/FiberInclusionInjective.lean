module

import all TauCeti.AlgebraicTopology.Homotopy.Hurewicz.Cubical.Basic
import all TauCeti.AlgebraicTopology.Singular.Cubical.Comparison.Basic
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.Hurewicz.Comparison.Coefficients
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.SingularHomology
import StableAdams.AlgebraicTopology.Postnikov.EvenHomotopy.StageOddHomology
import StableAdams.AlgebraicTopology.Postnikov.EvenHomotopy.SerreSpectralSequence
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology HomotopicalAlgebra Limits TensorProduct TauCeti
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.PostnikovFibers StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.SimpleRAcyclic StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
open SSet.modelCategoryQuillen

set_option maxHeartbeats 1600000
noncomputable section
namespace StableAdams.RankOneFiberDegree

private theorem fibreGenerator_detected {F : Type} [TopologicalSpace F] (x : F) (k : ℕ)
    (h : ∀ j < k+2, Subsingleton (HomotopyGroup (Fin j) F x))
    (e : Additive (HomotopyGroup (Fin (k+2)) F x) ≃+ ℤ) :
    HomotopyGroup.cubicalHurewicz ℚ (k+1) (e.symm 1).toMul ≠ 0 := by
  intro hz
  let v := e.symm 1
  have ht : hurewiczR ℚ x k ((1 : ℚ) ⊗ₜ[ℤ] v) = 0 := by
    rw [hurewiczR_tmul, one_smul]
    exact hz
  have hzero := (Killing.hurewiczR_bijective ℚ h).injective (ht.trans (map_zero _).symm)
  let f := (LinearEquiv.lTensor ℚ e.toIntLinearEquiv).trans (TensorProduct.rid ℤ ℚ)
  have bad := congrArg f hzero
  simp [f, v] at bad

variable {Z : Type} [TopologicalSpace Z] [SimplyConnectedSpace Z] {z : Z}
  (hZ : HasPointedCWType Z z) (hab : ∀ a b : HomotopyGroup.Pi 1 Z z, a*b = b*a)
  (hEven : ∀ k, Nonempty (HomotopyGroup.Pi (2*k+2) Z z ≃* Multiplicative ℤ))
  (hOdd : ∀ k, Subsingleton (HomotopyGroup.Pi (2*k+3) Z z))

include hZ hab hEven hOdd in
theorem postnikovEvenFib_incl_injective (k : ℕ) :
    Function.Injective (SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (fibIncl hZ hab (2*k))))
      (ModuleCat.of ℚ ℚ) (2*k+2)).hom := by
  let p := TopCat.ofHom (proj hZ hab (2*k+1))
  let b := base hZ hab (2*k+1)
  let _ := pathConnectedSpace_P hZ hab (2*k+1)
  let _ : SimplyConnectedSpace (P hZ hab (2*k+1)) :=
    SphereDegreeGen.simplyConnectedSpace_of_subsingleton_pi1 (postnikovStage_piOne_of_sc hZ hab _ (by omega))
  let _ : Fibration (TopCat.toSSet.map p) := isKanFibration_toSSet_map p (isSerreFibration_proj hZ hab (2*k))
  let _ : PathConnectedSpace (fiberTop p b) := pathConnectedSpace_Fib hZ hab (2*k)
  apply evenSerre_fibreEdge_injective ℚ p b _ (by omega)
  · exact postnikovStage_oddHomology_vanish hZ hab hEven hOdd (2*k+1) (by omega) (2*k+3) ⟨k+1, by omega⟩
  · intro j hj hlt
    have hs := subsingleton_singH_of_connected ℚ (fiberTop p b) (2*k+2)
      (fun x _ hi => subsingleton_homotopyGroup_Fib_lt hZ hab (2*k) x _ hi) (by omega : j ≠ 0) hlt
    exact ModuleCat.isZero_iff_subsingleton.mpr ((abutmentEquiv ℚ _ j).toEquiv.subsingleton_congr.mp hs)

include hZ hab hEven hOdd in
theorem postnikovEvenFib_incl_nonzero (k : ℕ) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (fibIncl hZ hab (2*k))))
      (ModuleCat.of ℚ ℚ) (2*k+2) ≠ 0 := by
  intro hzero
  let F := TopCat.of (Fib hZ hab (2*k))
  let e : Additive (HomotopyGroup (Fin (2*k+2)) F (fibBase hZ hab (2*k))) ≃+ ℤ :=
    ((fibEquiv hZ hab (2*k)).trans (hEven k).some).toAdditive
  have hg := fibreGenerator_detected (fibBase hZ hab (2*k)) (2*k)
    (subsingleton_homotopyGroup_Fib_lt_base hZ hab (2*k)) e
  have hi := postnikovEvenFib_incl_injective hZ hab hEven hOdd k
  rw [hzero] at hi
  have hs : Subsingleton (mathlibH ℚ F (2*k+2)) := ⟨fun a b => hi (by rfl)⟩
  exact hg (((singularCubicalHomologyIso ℚ F (2*k+2)).toLinearEquiv.toEquiv.subsingleton_congr.mp hs).elim _ _)

end StableAdams.RankOneFiberDegree
