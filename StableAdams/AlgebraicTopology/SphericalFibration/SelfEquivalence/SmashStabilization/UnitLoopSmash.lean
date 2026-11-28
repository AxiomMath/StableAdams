module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.SphereUnitLoop
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.LoopSmash
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.SmashPower.FlatPowerRealization
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.ContData StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CWFlatSmash StableAdams.ArithmeticFractureSquare.LocalizedSmashUnit
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm StableAdams.SectionedSmashFibration
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p

private theorem block_val (j : Fin (m+1)) (t : Fin 2) :
    (originalMaySphereBlockIndex m ⟨j,t⟩).val = 2*j.val+t.val := by
  change (finSigmaFinEquiv (n := fun _ : Fin (m+1) => 2) ⟨j,t⟩).val = _
  simp [finSigmaFinEquiv_apply,Nat.mul_comm]

private abbrev blockLeaf (m : ℕ) (z : Fin (2*(m+1)) → I) (l : Fin (m+1)) :=
  originalMaySphereUnitLeaf p
    (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
      (fun t => z (originalMaySphereBlockIndex m ⟨l,t⟩))))

private theorem block_append (z : Fin (2*(m+1)) → I) (s : Fin 2 → I) :
    blockLeaf p (m+1) (Fin.append z s) = Fin.append (blockLeaf p m z) (blockLeaf p 0 s) := by
  funext j
  induction j using Fin.addCases with
  | left j =>
    rw [Fin.append_left]
    unfold blockLeaf
    refine congrArg (fun f : Fin 2 → I => originalMaySphereUnitLeaf p
      (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2 f))) ?_
    funext t
    have h : originalMaySphereBlockIndex (m+1) ⟨Fin.castAdd 1 j,t⟩ =
        Fin.castAdd 2 (originalMaySphereBlockIndex m ⟨j,t⟩) := by
      apply Fin.ext; simp [block_val]
    rw [h,Fin.append_left]
  | right j =>
    rw [Fin.append_right]
    unfold blockLeaf
    refine congrArg (fun f : Fin 2 → I => originalMaySphereUnitLeaf p
      (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2 f))) ?_
    funext t
    have h : originalMaySphereBlockIndex (m+1) ⟨Fin.natAdd (m+1) j,t⟩ =
        Fin.natAdd (2*(m+1)) (originalMaySphereBlockIndex 0 ⟨j,t⟩) := by
      apply Fin.ext
      rw [block_val, Fin.val_natAdd, Fin.val_natAdd, block_val 0 j t]
      omega
    rw [h]
    exact Fin.append_right z s _

theorem originalMayPositiveSphereUnitLoop_smash :
    originalMayPositiveSmashLoop p m (originalMayPositiveSphereUnitLoop p m)
      (originalMayPositiveSphereUnitLoop p 0) = originalMayPositiveSphereUnitLoop p (m+1) := by
  apply GenLoop.ext
  intro z
  let a := fun i => z (Fin.castAdd 2 i)
  let b := fun i => z (Fin.natAdd (2*(m+1)) i)
  have hz : z = Fin.append a b := by
    funext l
    induction l using Fin.addCases with
    | left l => simp [a]
    | right l => rw [Fin.append_right]; rfl
  rw [hz,originalMayPositiveSmashLoop_append]
  let v := originalMayPositiveSphereUnitLoop p m a
  let w := originalMayPositiveSphereUnitLoop p 0 b
  have ht : (eP X m 0).symm (TopSmash.mk (kpair v w)) = tV X (i := m+1) (j := 1) v w :=
    (eP X m 0).symm_apply_eq.mpr (eP_tV m 0 v w).symm
  rw [ht]
  apply (fxFlatHomeo X (m+1)).injective
  apply (blockHomeo (RP X) m 0).injective
  rw [fxFlatHomeo_tV]
  unfold v w
  simp only [originalMayPositiveSphereUnitLoop_apply]
  erw [originalMayPositiveSphereUnit_cube, originalMayPositiveSphereUnit_cube, originalMayPositiveSphereUnit_cube]
  change _ = blockHomeo (RP X) m 0 (Flat.mk (blockLeaf p (m+1) (Fin.append a b)))
  rw [block_append]
  exact (blockHomeo_mk (RP X) m 0 _ _).symm

end StableAdams.SectionedFibrationClassification.CBar
