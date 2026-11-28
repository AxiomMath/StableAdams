module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.LoopSpaceSuspension
public import StableAdams.Topology.MappingSpace.CubicalSphere
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory Simplicial
open scoped unitInterval Topology.Homotopy
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass
open StableAdams.ArithmeticFractureSquare.Serre Spectrum PtSSet

def frontCoord (n : ℕ) : Fin 1 ⊕ Fin n ≃ Fin (n+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv a := by
    rcases a with a | a
    · have : a = 0 := Fin.eq_zero a
      subst this
      rfl
    · rfl
  right_inv a := by
    induction a using Fin.cases with
    | zero => rfl
    | succ a => rfl

def frontLoops {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) :
    Ω^ (Fin 1) (Ω^ (Fin n) X x) GenLoop.const ≃ₜ Ω^ (Fin (n+1)) X x :=
  (GenLoop.genLoopGenLoopEquiv x).trans (GenLoop.congr x (frontCoord n))

theorem frontLoops_apply {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ)
    (p : Ω^ (Fin 1) (Ω^ (Fin n) X x) GenLoop.const) (t : Fin (n+1) → I) :
    frontLoops x n p t = p (fun _ => t 0) (Fin.tail t) := rfl

def frontShift {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) :
    HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) GenLoop.const ≃
      HomotopyGroup (Fin (n+1)) X x :=
  genLoopHomeoHomotopyGroupEquiv (frontLoops x n)

theorem frontShift_mk {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ)
    (p : Ω^ (Fin 1) (Ω^ (Fin n) X x) GenLoop.const) :
    frontShift x n ⟦p⟧ = ⟦frontLoops x n p⟧ := rfl

theorem frontLoops_structure (E : Spectrum.{u}) (k n : ℕ)
    (p : Ω^ (Fin 1) (Ω^ (Fin n) (|toSSet.obj (E.E k)|) (E.rb k)) GenLoop.const) :
    frontLoops (E.rb (k+1)) (n+1)
      (StableAdams.CubicalRelativeHomotopy.GenLoop.map (suspensionLoops E k n) (suspensionLoops_const E k n) p) =
      E.suspLoop k (n+1) (frontLoops (E.rb k) n p) := by
  apply GenLoop.ext
  intro t
  rfl

theorem frontShift_structure (E : Spectrum.{u}) (k n : ℕ)
    (a : HomotopyGroup (Fin 1)
      (Ω^ (Fin n) (|toSSet.obj (E.E k)|) (E.rb k)) GenLoop.const) :
    frontShift (E.rb (k+1)) (n+1)
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (suspensionLoops E k n) (suspensionLoops_const E k n) a) =
      E.suspMap k (n+1) (frontShift (E.rb k) n a) := by
  induction a using Quotient.inductionOn with
  | h p => exact congrArg Quotient.mk'' (frontLoops_structure E k n p)

theorem frontShift_post {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (g : C(X,Y)) (hg : g x = y) (n : ℕ)
    (a : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) GenLoop.const) :
    frontShift y n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (loopPost n x y g hg)
      (loopPost_const x n y g hg) a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g hg (frontShift x n a) := by
  induction a using Quotient.inductionOn with
  | h p =>
    exact congrArg Quotient.mk'' (GenLoop.ext _ _ fun _ => rfl)

end StableAdams.MappingTorusLoopClass
