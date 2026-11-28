module

public import StableAdams.Topology.Homotopy.Freudenthal.MappingSpaceSuspension
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.LoopSmash
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.SphereUnitLoop
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.UnitLoopSmash
public import StableAdams.Tactic.Extensions
public import StableAdams.Topology.Homotopy.Freudenthal.LocalizedSuspension
public import StableAdams.Topology.Sphere.CubeQuotient.TopCatSphere

@[expose] public section

open StableAdams.PLocalPicardGroup.HomotopyExcision StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ConnectiveComplexKTheory.ContData TauCeti
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "D" => 2*m+2

def originalMayPositiveCubeUnitMap :=
  (sphereLoopEquiv D (rpt X (m+1))).symm (originalMayPositiveSphereUnitLoop p m)

private theorem append_two {d : ℕ} (a : Cube d) (s : Cube 2) :
    Fin.append (Fin.append a (lastCube (s 0))) (lastCube (s 1)) = Fin.append a s := by
  funext l
  refine Fin.addCases (m := d) (n := 2) (fun l => ?_) (fun l => ?_) l
  ·
    change Fin.append (Fin.append a _) _ (Fin.castAdd 1 (Fin.castAdd 1 l)) = _
    simp
  ·
    rw [Fin.append_right]
    fin_cases l
    · change Fin.append (Fin.append a _) _ (Fin.castAdd 1 (Fin.natAdd d 0)) = _
      rw [Fin.append_left, Fin.append_right]
      rfl
    · change Fin.append (Fin.append a _) _ (Fin.natAdd (d+1) 0) = _
      rw [Fin.append_right]
      rfl

private theorem double_suspend_mk {d k : ℕ} [NeZero d] [NeZero k]
    (f : PtMapSet (sphereBase d) (sphereBase k)) (a : Cube d) (s : Cube 2)
    (v : Cube k) (hv : f.val (sphereMk d a) = sphereMk k v) :
    (cubeSphereSuspendMap (cubeSphereSuspendMap f)).val (sphereMk (d+2) (Fin.append a s)) =
      sphereMk (k+2) (Fin.append v s) := by
  rw [← append_two a s, cubeSphereSuspendMap_mk, cubeSphereSuspendMap_mk, hv,
    suspCyl_mk, suspCyl_mk, append_two]

theorem originalMayPositiveSmashPi_cubeUnit_natural {d : ℕ} [NeZero d]
    (a : HomotopyGroup (Fin d) (CubeSphere D) (sphereBase D)) :
    let u := originalMayPositiveCubeUnitMap p m
    let u' := originalMayPositiveCubeUnitMap p (m+1)
    originalMayPositiveSmashPi p m (originalMayPositiveSphereUnitLoop p 0)
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map u.val u.property a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map u'.val u'.property
        (cubeSuspendOnClasses (d+1) (D+1) (cubeSuspendOnClasses d D a)) := by
  dsimp only
  obtain ⟨γ,rfl⟩ := Quotient.exists_rep a
  let f := (sphereLoopEquiv d (sphereBase D)).symm γ
  have hf : hcls γ = sphereComponentsEquiv.{0} d (sphereBase D) (ZerothHomotopy.mk (ptMk f)) := by
    change hcls γ = hcls ((sphereLoopEquiv d _) f)
    exact congrArg hcls ((sphereLoopEquiv d _).apply_symm_apply γ).symm
  change originalMayPositiveSmashPi p m _ (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ _ (hcls γ)) =
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map _ _ (cubeSuspendOnClasses _ _ (cubeSuspendOnClasses _ _ (hcls γ)))
  conv_rhs => rw [hf, cubeSuspendOnClasses_mk, cubeSuspendOnClasses_mk]
  apply congrArg hcls
  apply GenLoop.ext
  intro z
  let x : Cube d := fun i => z (Fin.castAdd 2 i)
  let s : Cube 2 := fun i => z (Fin.natAdd d i)
  have hz : z = Fin.append x s := by
    funext i
    exact Fin.addCases (fun i => (Fin.append_left x s i).symm) (fun i => (Fin.append_right x s i).symm) i
  change originalMayPositiveSmashLoop p m (StableAdams.CubicalRelativeHomotopy.GenLoop.map _ _ γ) _ z =
    (originalMayPositiveCubeUnitMap p (m+1)).val
      ((cubeSphereSuspendMap (cubeSphereSuspendMap f)).val (sphereMk _ z))
  rw [hz,originalMayPositiveSmashLoop_append]
  obtain ⟨v,hv⟩ := Quot.exists_rep (γ.val x)
  have hv' : f.val (sphereMk d x) = sphereMk D v := hv.symm
  rw [double_suspend_mk f x s v hv']
  have H := congrArg (fun L : Ω^ (Fin (D+2)) (RV X ((m+1)+1)) (rpt X ((m+1)+1)) =>
    L.val (Fin.append v s)) (originalMayPositiveSphereUnitLoop_smash p m)
  change originalMayPositiveSmashLoop p m _ _ (Fin.append v s) = _ at H
  rw [originalMayPositiveSmashLoop_append] at H
  change (eP X m 0).symm (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair
    ((originalMayPositiveCubeUnitMap p m).val (γ.val x)) _)) = _
  rw [← hv]
  exact H

end StableAdams.SectionedFibrationClassification.CBar
