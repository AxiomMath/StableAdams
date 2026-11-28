module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.AlgebraicTopology.KTheory.K0.Space.PullbackHomotopy
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Projection-cycle K₀ of compact contractible spaces

Homotopic maps with compact source induce the same map on the actual
projection-cycle K₀. The identity of a contractible space is homotopic to a
constant map, so every class is constant and its reduced part vanishes.
This does not calculate K₀ of a sphere or assert Bott periodicity.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Homotopic maps with compact source induce equal pullbacks on all virtual
projection-cycle classes. -/
theorem KZeroSpace.map_homotopic [CompactSpace X] {f g : C(X, Y)}
    (h : f.Homotopic g) : KZeroSpace.map f = KZeroSpace.map g := by
  obtain ⟨H⟩ := h
  let H' : C(X × unitInterval, Y) :=
    ⟨fun p => H (p.2, p.1),
      H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have hzero : homotopyMapSlice H' (0 : unitInterval) = f := by
    apply ContinuousMap.ext
    intro x
    exact H.map_zero_left x
  have hone : homotopyMapSlice H' (1 : unitInterval) = g := by
    apply ContinuousMap.ext
    intro x
    exact H.map_one_left x
  have h := KZeroSpace.map_homotopy H'
  change KZeroSpace.map (homotopyMapSlice H' (0 : unitInterval)) =
    KZeroSpace.map (homotopyMapSlice H' (1 : unitInterval)) at h
  rw [hzero, hone] at h
  exact h

/-- Pullback along a constant map first evaluates at its value and then
returns the resulting scalar K₀ class as a constant class. -/
theorem KZeroSpace.map_const (y : Y) :
    KZeroSpace.map (ContinuousMap.const X y) =
      (KZeroSpace.constant X).comp (KZeroSpace.pointEval y) := by
  change KZero.map (pullbackCoeffHom (ContinuousMap.const X y)) =
    (KZero.map (constantCoeffHom X)).comp (KZero.map (pointEvalCoeffHom y))
  rw [← KZero.map_comp]
  rfl

/-- On a compact contractible space, every projection-cycle K₀ class is
completely determined by evaluation at any chosen point. -/
theorem KZeroSpace.constant_pointEval_of_contractible
    [CompactSpace X] [ContractibleSpace X] (x : X) :
    (KZeroSpace.constant X).comp (KZeroSpace.pointEval x) =
      AddMonoidHom.id (KZeroSpace X) := by
  obtain ⟨y, hy⟩ := id_nullhomotopic X
  have hcenter : (KZeroSpace.constant X).comp (KZeroSpace.pointEval y) =
      AddMonoidHom.id (KZeroSpace X) := by
    rw [← KZeroSpace.map_const y, ← KZeroSpace.map_homotopic hy,
      KZeroSpace.map_id]
  apply AddMonoidHom.ext
  intro a
  have ha : KZeroSpace.constant X (KZeroSpace.pointEval y a) = a :=
    DFunLike.congr_fun hcenter a
  have hxy : KZeroSpace.pointEval x a = KZeroSpace.pointEval y a := by
    calc
      KZeroSpace.pointEval x a =
          KZeroSpace.pointEval x
            (KZeroSpace.constant X (KZeroSpace.pointEval y a)) :=
        congrArg (KZeroSpace.pointEval x) ha.symm
      _ = KZeroSpace.pointEval y a := by
        exact DFunLike.congr_fun (KZeroSpace.pointEval_constant x)
          (KZeroSpace.pointEval y a)
  change KZeroSpace.constant X (KZeroSpace.pointEval x a) = a
  rw [hxy]
  exact ha

/-- Point evaluation is injective on projection-cycle K₀ of a compact
contractible space. -/
theorem KZeroSpace.pointEval_injective_of_contractible
    [CompactSpace X] [ContractibleSpace X] (x : X) :
    Function.Injective (KZeroSpace.pointEval x) := by
  intro a b hab
  calc
    a = KZeroSpace.constant X (KZeroSpace.pointEval x a) :=
      (DFunLike.congr_fun (KZeroSpace.constant_pointEval_of_contractible x) a).symm
    _ = KZeroSpace.constant X (KZeroSpace.pointEval x b) := congrArg _ hab
    _ = b := DFunLike.congr_fun (KZeroSpace.constant_pointEval_of_contractible x) b

/-- Genuine pointed reduced projection-cycle K₀ vanishes on every compact
contractible space. -/
theorem ReducedKZeroSpace.eq_zero_of_contractible
    [CompactSpace X] [ContractibleSpace X] (x : X)
    (a : ReducedKZeroSpace X x) : a = 0 := by
  apply Subtype.ext
  apply KZeroSpace.pointEval_injective_of_contractible x
  have ha : KZeroSpace.pointEval x a.1 = 0 := a.2
  simpa using ha

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
