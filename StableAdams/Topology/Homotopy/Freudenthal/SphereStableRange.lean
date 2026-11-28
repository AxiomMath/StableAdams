module

public import StableAdams.Topology.Homotopy.Freudenthal.MappingSpaceSuspension
import StableAdams.Topology.Homotopy.Freudenthal.SphereSuspension
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.DegreeMapHomology
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.ArithmeticFractureSquare.CompactTest
open TauCeti
namespace StableAdams.PLocalPicardGroup.HomotopyExcision
variable {m n : ℕ} [NeZero m] [NeZero n]

private abbrev sphereClass (f : PtMapSet (sphereBase m) (sphereBase n)) :=
  sphereComponentsEquiv.{0} m (sphereBase n) (ZerothHomotopy.mk (ptMk f))

private theorem sphereClass_surjective :
    Function.Surjective (sphereClass (m := m) (n := n)) := by
  intro a
  obtain ⟨v,rfl⟩ := (sphereComponentsEquiv.{0} m (sphereBase n)).surjective a
  induction v using Quotient.inductionOn with | h f => exact ⟨WithGeneratedByTopology.equiv f,rfl⟩

private theorem map_taut (f : PtMapSet (sphereBase m) (sphereBase n)) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f.val f.property (hcls (tautLoop m)) = sphereClass f := rfl

private theorem stable_eq_actual_zpow (d : ℤ)
    (hd : cubeSphereSuspension m m (hcls (tautLoop m)) = hcls (tautLoop (m+1)) ^ d)
    (a : HomotopyGroup (Fin m) (CubeSphere n) (sphereBase n)) :
    cubeSphereSuspension n m a = (cubeSuspendOnClasses m n a) ^ d := by
  obtain ⟨f,rfl⟩ := sphereClass_surjective a
  rw [cubeSuspendOnClasses_mk, ← map_taut, cubeSphereSuspension_natural, hd]
  exact map_zpow (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (cubeSphereSuspendMap f).val
    (cubeSphereSuspendMap f).property) _ _

private theorem reverse_powers {r : ℕ} [NeZero r] (d e : ℤ)
    (h : (hcls (tautLoop r) ^ e) ^ d = hcls (tautLoop r))
    (a : HomotopyGroup (Fin r) (CubeSphere n) (sphereBase n)) : (a ^ e) ^ d = a := by
  obtain ⟨f,rfl⟩ := sphereClass_surjective a
  let F := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin r) f.val f.property
  change (F (hcls (tautLoop r)) ^ e) ^ d = F (hcls (tautLoop r))
  rw [← map_zpow, ← map_zpow, h]

theorem cubeSuspendOnClasses_bijective (m n : ℕ) [NeZero n] (hm : 2 ≤ m) (hr : m ≤ 2*n-2) :
    Function.Bijective (@cubeSuspendOnClasses m n ⟨by omega⟩ _) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  have hm' : m = k+2 := by omega
  clear hk
  subst m
  let m := k+2
  have hgen (a : HomotopyGroup (Fin (m+1)) (CubeSphere (m+1)) (sphereBase (m+1))) :
      ∃ d : ℤ, a = hcls (tautLoop (m+1)) ^ d := by
    exact exists_zpow_tautLoop (k+1) a
  obtain ⟨d,hd⟩ := hgen (cubeSphereSuspension m m (hcls (tautLoop m)))
  obtain ⟨v,hv⟩ := (cubeSphereSuspension_bijective m m (by dsimp [m]; omega)).2 (hcls (tautLoop (m+1)))
  obtain ⟨e,he⟩ := hgen (cubeSuspendOnClasses m m v)
  have h := (congrArg (fun x => x ^ d) he.symm).trans ((stable_eq_actual_zpow d hd v).symm.trans hv)
  have bp : Function.Bijective (fun x : HomotopyGroup (Fin (m+1)) (CubeSphere (n+1)) (sphereBase (n+1)) => x ^ d) := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun x => x ^ e, ?_, reverse_powers d e h⟩
    intro x
    change (x ^ d) ^ e = x
    rw [← zpow_mul, mul_comm d e, zpow_mul]
    exact reverse_powers d e h x
  apply (Function.Bijective.of_comp_iff' bp _).mp
  have eqn := funext (stable_eq_actual_zpow (n := n) d hd)
  change Function.Bijective (fun x => cubeSuspendOnClasses m n x ^ d)
  rw [← eqn]
  exact cubeSphereSuspension_bijective n m hr

end StableAdams.PLocalPicardGroup.HomotopyExcision
