module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Basic
import Mathlib.CategoryTheory.Shift.Basic
import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The ordered sequential trace on the fundamental group

The realization point need not be the spectrum basepoint. After suspension, the trace translates
its iterated loop to the constant-loop component before putting the trace coordinate first.
-/

open Topology CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.ArithmeticFractureSquare.Serre StableAdams.MappingTorusLoopClass
open StableAdams.SequentialMappingCone.OrderedStableSuspension
open scoped unitInterval Topology.Homotopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace

/-- The continuous map underlying the iterated structure maps on realization points. -/
def iterPointMap (E : Spectrum.{u}) (n : ℕ) :
    C(|toSSet.obj (E.E 0)|, Ω^ (Fin n) (|toSSet.obj (E.E n)|) (E.rb n)) :=
  match n with
  | 0 => toContinuousMap (genLoopHomeoOfIsEmpty (Fin 0) (E.rb 0)).symm
  | n+1 => (suspensionLoops E n n).comp (iterPointMap E n)

@[simp] theorem iterPointMap_apply (E : Spectrum.{u}) (n : ℕ) (x : |toSSet.obj (E.E 0)|) :
    iterPointMap E n x = iterPoint E x n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (E.suspLoop n n) ih

/-- The inverse of the singleton-cube identification, with Mathlib's fundamental group law. -/
private def fromFundamental {X : Type u} [TopologicalSpace X] (x : X) :
    FundamentalGroup X x ≃* HomotopyGroup (Fin 1) X x :=
  (HomotopyGroup.pi1MulEquivFundamentalGroup (X := X) (x := x)).symm

private theorem fromFundamental_loop {X : Type u} [TopologicalSpace X] {x : X} (p : Path x x) :
    fromFundamental x (FundamentalGroup.fromPath ⟦p⟧) =
      ⟦(genLoopEquivOfUnique (Fin 1)).symm p⟧ := rfl

/-- The homomorphism induced by the iterated structure maps at the specified realization point. -/
def iterClassHom (E : Spectrum.{u}) (x : |toSSet.obj (E.E 0)|) (n : ℕ) :
    FundamentalGroup (|toSSet.obj (E.E 0)|) x →*
      HomotopyGroup (Fin 1) (Ω^ (Fin n) (|toSSet.obj (E.E n)|) (E.rb n)) (iterPoint E x n) :=
  (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (iterPointMap E n) (iterPointMap_apply E n x)).comp
    (fromFundamental x).toMonoidHom

@[simp] theorem iterClassHom_loop (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|}
    (p : Path x x) (n : ℕ) :
    iterClassHom E x n (FundamentalGroup.fromPath ⟦p⟧) = iterLoopClass E p n := by
  rw [iterClassHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, fromFundamental_loop,
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, iterLoopClass]
  apply congrArg Quotient.mk''
  apply GenLoop.ext
  intro t
  change iterPointMap E n (p (t default)) = iterLoop E p n (t default)
  rw [iterPointMap_apply, iterLoop_apply]

/-- Translate to the constant-loop component without changing the order of path multiplication. -/
def normalizationHom {Z : Type u} [TopologicalSpace Z] {z : Z}
    (n : ℕ) [NeZero n] (i : Fin n) (a : Ω^ (Fin n) Z z) :
    HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) a →*
      HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) GenLoop.const :=
  (basepointChangeMulEquiv (backtrackPath n i a) 1).toMonoidHom.comp
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (inverseTranslate n i a) rfl)

@[simp] theorem normalizationHom_apply {Z : Type u} [TopologicalSpace Z] {z : Z}
    (n : ℕ) [NeZero n] (i : Fin n) (a : Ω^ (Fin n) Z z)
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) Z z) a) :
    normalizationHom n i a b = normalizedClass n i a b := rfl

private theorem frontLoops_trans {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ)
    (p q : Ω^ (Fin 1) (Ω^ (Fin n) X x) GenLoop.const) :
    frontLoops x n (GenLoop.transAt 0 p q) =
      GenLoop.transAt 0 (frontLoops x n p) (frontLoops x n q) := by
  change GenLoop.congr x (frontCoord n) (GenLoop.genLoopGenLoopEquiv x (GenLoop.transAt 0 p q)) = _
  rw [genLoopGenLoopEquiv_transAt, congr_transAt]
  rfl

/-- The shift used by the trace, with its outer coordinate first rather than last. -/
def frontShiftMulEquiv {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) :
    HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) GenLoop.const ≃*
      HomotopyGroup (Fin (n+1)) X x :=
  genLoopHomeoHomotopyGroupMulEquiv (frontLoops x n) 0 0 (frontLoops_trans x n)

@[simp] theorem frontShiftMulEquiv_apply {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ)
    (b : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) GenLoop.const) :
    frontShiftMulEquiv x n b = frontShift x n b := rfl

private def stableClassHom (E : Spectrum.{u}) :
    HomotopyGroup (Fin 3) (|toSSet.obj (E.E 2)|) (E.rb 2) →*
      Multiplicative (E.stableHomotopyGroup 1) :=
  let f : Additive (HomotopyGroup (Fin 3) (|toSSet.obj (E.E 2)|) (E.rb 2)) →+
      E.stableHomotopyGroup 1 := (stageClass E 1 2 1 (by decide)).hom
  f.toMultiplicativeRight

/-- Stabilization from the fundamental group of a realized sequential-spectrum level-zero component. -/
def traceHom (E : Spectrum.{u}) (x : |toSSet.obj (E.E 0)|) :
    FundamentalGroup (|toSSet.obj (E.E 0)|) x →* Multiplicative (E.stableHomotopyGroup 1) :=
  (stableClassHom E).comp ((frontShiftMulEquiv (E.rb 2) 2).toMonoidHom.comp
    ((normalizationHom 2 0 (iterPoint E x 2)).comp (iterClassHom E x 2)))

/-- On representatives the homomorphism is the existing ordered trace, with no sign change. -/
@[simp] theorem traceHom_loop (E : Spectrum.{u}) {x : |toSSet.obj (E.E 0)|} (p : Path x x) :
    traceHom E x (FundamentalGroup.fromPath ⟦p⟧) = Multiplicative.ofAdd (stableTrace E p) := by
  simp only [traceHom, MonoidHom.comp_apply, iterClassHom_loop, normalizationHom_apply,
    MulEquiv.coe_toMonoidHom, frontShiftMulEquiv_apply]
  rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SequentialTrace
