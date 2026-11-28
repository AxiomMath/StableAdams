module

public import Mathlib.Topology.Category.TopCat.Sphere

@[expose] public section

/-
Copyright (c) 2026 Jiazhen Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiazhen Xia

Adapted from https://github.com/jzxia/WhiteheadTheorem (Apache 2.0), by way of https://github.com/Vilin97/lean-pool.
-/

namespace StableAdams.GammaSpaceHomotopyTheory.Whitehead

/-!
# The boundary inclusion of the disk

`diskBoundaryIncl n : ∂𝔻 n ⟶ 𝔻 n` is the boundary inclusion of the `n`-disk, a monomorphism.
Disks and their boundaries are Hausdorff, and `∂𝔻 0` is empty. The disks `TopCat.disk`,
`TopCat.diskBoundary` and the notations `𝔻 n`, `∂𝔻 n` are those of
`Mathlib.Topology.Category.TopCat.Sphere`.
-/

universe u

namespace TopCat
open _root_.TopCat  

open scoped TopCat _root_.TopCat

/-- Finite-dimensional closed disks are Hausdorff. -/
noncomputable instance diskT2Space (n : ℕ) : T2Space (disk.{u} n) := by
  unfold disk
  infer_instance

/-- Finite-dimensional disk boundaries are Hausdorff. -/
noncomputable instance diskBoundaryT2Space (n : ℕ) : T2Space (diskBoundary.{u} n) := by
  unfold diskBoundary
  infer_instance

/-- The inclusion `∂𝔻 n ⟶ 𝔻 n` of the boundary of the `n`-disk. -/
def diskBoundaryIncl (n : ℕ) : diskBoundary.{u} n ⟶ disk.{u} n :=
  ofHom
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p, le_of_eq hp⟩
      continuous_toFun := ⟨fun t ⟨s, ⟨r, hro, hrs⟩, hst⟩ ↦ by
        rw [isOpen_induced_iff, ← hst, ← hrs]
        tauto⟩ }

instance {n : ℕ} : CategoryTheory.Mono (diskBoundaryIncl n) :=
  TopCat.mono_iff_injective _ |>.mpr <| by
    intro ⟨x, hx⟩ ⟨y, hy⟩ h
    have hxy : x = y := by
      have hv := congrArg (fun z : disk n => z.down.val) h
      change x = y at hv
      exact hv
    subst y
    rfl

instance isEmpty_diskBoundary_zero : IsEmpty (diskBoundary.{u} 0) := by
  unfold diskBoundary
  simp_all only [isEmpty_ulift, Set.isEmpty_coe_sort]
  apply Set.subset_empty_iff.mp
  intro x hx
  have x0 : ‖x‖ = 0 := by rw [Subsingleton.elim x 0, norm_zero]
  simp_all

end TopCat

end StableAdams.GammaSpaceHomotopyTheory.Whitehead
