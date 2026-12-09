module

public import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
public import StableAdams.Topology.Homotopy.Freudenthal.MappingSpaceSuspension
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open scoped unitInterval Topology.Homotopy
namespace StableAdams.PLocalPicardGroup.HomotopyExcision
universe u
variable (m n : ℕ) [NeZero m] [NeZero n]

private abbrev asLoop (f : PtMap.{u} (sphereBase m) (sphereBase n)) :=
  sphereLoopEquiv m (sphereBase n) (WithGeneratedByTopology.equiv f)

private theorem asLoop_suspend (f : PtMap.{u} (sphereBase m) (sphereBase n)) (y : Cube (m+1)) :
    (asLoop.{u} (m+1) (n+1) (cubeSphereSuspendPtMap.{u} m n f)).val y =
      suspCyl n ((asLoop.{u} m n f).val (fun i => y (Fin.castAdd 1 i)), y (Fin.natAdd m 0)) := rfl

private noncomputable def translate (f : PtMap.{u} (sphereBase m) (sphereBase n)) :=
  sphereTranslateAt.{u} m (sphereBase n) 0 (asLoop.{u} m n f)

theorem cubeSphereSuspendPtMap_translate (f g : PtMap.{u} (sphereBase m) (sphereBase n)) :
    cubeSphereSuspendPtMap.{u} m n ((translate.{u} m n f).toFun g) =
      (sphereTranslateAt.{u} (m+1) (sphereBase (n+1)) (Fin.castAdd 1 (0 : Fin m))
        (asLoop.{u} _ _ (cubeSphereSuspendPtMap.{u} m n f))).toFun (cubeSphereSuspendPtMap.{u} m n g) := by
  apply ptMap_ext_sphereLoop.{u}
  apply GenLoop.ext
  intro y
  rw [sphereLoopEquiv_sphereTranslateAt]
  change (asLoop.{u} _ _ (cubeSphereSuspendPtMap.{u} m n ((translate.{u} m n f).toFun g))).val y = _
  rw [asLoop_suspend]
  change suspCyl n ((sphereLoopEquiv _ _ (WithGeneratedByTopology.equiv
    ((sphereTranslateAt.{u} _ _ _ _).toFun g))).val _, _) = _
  rw [sphereLoopEquiv_sphereTranslateAt]
  simp only [GenLoop.coe_coe, transAt_apply]
  split_ifs <;> simp only [← GenLoop.coe_coe, asLoop_suspend, slice_update_castAdd,
    Function.update_of_ne (castAdd_zero_ne_natAdd (n := m) (0 : Fin 1)).symm]

theorem map_bijective_reanchor {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(X,Y)) (x : X) {y : Y} (h : F x = y) (j : ℕ) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F h) ↔
      Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := x) rfl) := by
  subst y; rfl

theorem bijective_at_translate {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (F : C(X,Y)) (e : ContinuousMap.HomotopyEquiv X X) (e' : ContinuousMap.HomotopyEquiv Y Y)
    (sq : ∀ x, F (e.toFun x) = e'.toFun (F x)) (x : X) (j : ℕ)
    (hx : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := x) rfl)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (x := e.toFun x) rfl) := by
  apply (map_bijective_reanchor F _ (sq x) j).mp
  apply (Function.Bijective.of_comp_iff _ ((isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 j x)).mp
  have h : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin j) F (sq x) ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.toFun rfl =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e'.toFun rfl ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map F rfl := by
    funext a
    induction a using Quotient.inductionOn with | h P => ?_
    apply congrArg Quotient.mk''
    exact GenLoop.ext _ _ fun t => sq (P.val t)
  rw [h]
  exact ((isCubicalWeakEquivalence_of_homotopyEquiv e').2.2 j (F x)).comp hx

end StableAdams.PLocalPicardGroup.HomotopyExcision
