module

public import StableAdams.Topology.Homotopy.Freudenthal.SphereMapSuspension
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.WellPointed

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
namespace StableAdams.PLocalPicardGroup.HomotopyExcision
universe u
variable (m n : ℕ) [NeZero m] [NeZero n]

noncomputable def cubeSphereSuspendPtMap :
    C(PtMap.{u} (sphereBase m) (sphereBase n), PtMap.{u} (sphereBase (m+1)) (sphereBase (n+1))) where
  toFun f := ptMk (cubeSphereSuspendMap (WithGeneratedByTopology.equiv f))
  continuous_toFun := by
    apply continuous_of_kify
    intro K φ
    apply continuous_symm_comp
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    let : CompactSpace (CubeSphere m) := Quot.compactSpace
    have ev : Continuous (fun p : CubeSphere m × tests K => (φ p.2).val p.1) :=
      continuous_eval.comp
        (((continuous_subtype_val.comp φ.continuous).comp continuous_snd).prodMk continuous_fst)
    exact (cubeSphereSuspendMap_family_continuous (fun t => φ t) ev).comp continuous_swap

theorem cubeSphereSuspendPtMap_apply (f : PtMapSet (sphereBase m) (sphereBase n)) :
    cubeSphereSuspendPtMap.{u} m n (ptMk f) = ptMk (cubeSphereSuspendMap f) := rfl

/-- Suspension induced by applying the appended-coordinate operation to a map representative. -/
noncomputable def cubeSuspendOnClasses :
    HomotopyGroup (Fin m) (CubeSphere n) (sphereBase n) →
      HomotopyGroup (Fin (m+1)) (CubeSphere (n+1)) (sphereBase (n+1)) :=
  sphereComponentsEquiv.{0} (m+1) (sphereBase (n+1)) ∘
    Quotient.map (cubeSphereSuspendPtMap.{0} m n)
      (fun _ _ h => Joined.map h (cubeSphereSuspendPtMap.{0} m n).continuous) ∘
    (sphereComponentsEquiv.{0} m (sphereBase n)).symm

theorem cubeSuspendOnClasses_mk (f : PtMapSet (sphereBase m) (sphereBase n)) :
    cubeSuspendOnClasses m n (sphereComponentsEquiv.{0} m (sphereBase n) (ZerothHomotopy.mk (ptMk f))) =
      sphereComponentsEquiv.{0} (m+1) (sphereBase (n+1))
        (ZerothHomotopy.mk (ptMk (cubeSphereSuspendMap f))) := by
  unfold cubeSuspendOnClasses
  dsimp only [Function.comp]
  rw [Equiv.symm_apply_apply]
  rfl

end StableAdams.PLocalPicardGroup.HomotopyExcision
