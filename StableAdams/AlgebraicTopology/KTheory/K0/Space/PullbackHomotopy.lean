module

public import StableAdams.AlgebraicTopology.KTheory.K0.Space.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.K0.MurrayVonNeumann.Lemmas
import StableAdams.AlgebraicTopology.KTheory.K0.Space.ProjectionFamilyHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the actual projection-cycle K₀ pullback

A continuous homotopy `X × I → Y` induces the same K₀ pullback at both
endpoints when `X` is compact. Every projection cycle over `C(Y, ℂ)` is a
finite continuous projection family, so the finite-family time-slice theorem
extends through Grothendieck group completion by `KZero.hom_ext`.
-/

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

open StableAdams.SphereKTheory.ComplexTopologicalKTheory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A fixed time slice of a continuous map from a product. -/
def homotopyMapSlice (H : C(X × Set.Icc (0 : ℝ) 1, Y))
    (t : Set.Icc (0 : ℝ) 1) : C(X, Y) :=
  ⟨fun x => H (x, t), H.continuous.comp (continuous_id.prodMk continuous_const)⟩

@[simp]
theorem homotopyMapSlice_apply (H : C(X × Set.Icc (0 : ℝ) 1, Y))
    (t : Set.Icc (0 : ℝ) 1) (x : X) :
    homotopyMapSlice H t x = H (x, t) := rfl

/-- Homotopic continuous maps pull every virtual projection-cycle K₀ class
back to the same class, for a compact source. -/
theorem KZeroSpace.map_homotopy [CompactSpace X]
    (H : C(X × Set.Icc (0 : ℝ) 1, Y)) :
    KZeroSpace.map (homotopyMapSlice H (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) =
      KZeroSpace.map (homotopyMapSlice H (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := by
  apply KZero.hom_ext
  intro c
  let p : ProjectionFamily Y (Fin c.size) :=
    ProjectionFamily.ofMatrixSection c.proj c.isProj
  have hcycle : p.toCycle = c := by
    cases c with
    | mk n Q hQ =>
        exact Cycle.eq_of_proj_eq
          (ProjectionFamily.toMatrixSection_ofMatrixSection Q hQ)
  let P : ProjectionFamily (X × Set.Icc (0 : ℝ) 1) (Fin c.size) :=
    ProjectionFamily.pullback H p
  have hslice (t : Set.Icc (0 : ℝ) 1) :
      (P.timeSlice t).toKZero = KZeroSpace.map (homotopyMapSlice H t) (KZero.mk c) := by
    have hpull : P.timeSlice t =
        ProjectionFamily.pullback (homotopyMapSlice H t) p := by
      apply ProjectionFamily.ext
      intro x
      rfl
    rw [hpull, ProjectionFamily.toKZero_pullback]
    change KZeroSpace.map (homotopyMapSlice H t) (KZero.mk p.toCycle) =
      KZeroSpace.map (homotopyMapSlice H t) (KZero.mk c)
    rw [hcycle]
  calc
    KZeroSpace.map (homotopyMapSlice H (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (KZero.mk c) =
      (P.timeSlice (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).toKZero :=
        (hslice _).symm
    _ = (P.timeSlice (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1)).toKZero :=
      P.toKZero_timeSlice_zero_eq_one
    _ = KZeroSpace.map (homotopyMapSlice H (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1))
        (KZero.mk c) := hslice _

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory
