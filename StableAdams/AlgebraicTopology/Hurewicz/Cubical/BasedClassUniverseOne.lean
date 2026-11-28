/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Based.HomotopyClass

@[expose] public section

noncomputable section

open TauCeti
open TauCeti.SingularCube
open TauCeti.NormalizedCubicalChain

namespace StableAdams.McDuffSegalGroupCompletion.LiftedBasedClass

attribute [local instance 0] ULift.module ULift.smulLeft

variable {X : Type 1} [TopologicalSpace X] {x : X}

def basedClassHom (x : X) (n : ℕ) :
    NormalizedCubicalChain X (ULift.{1} ℤ) (n + 2) →ₗ[(ULift.{1} ℤ)] Additive (HomotopyGroup (Fin (n + 2)) X x) :=
  (CubicalChain.degenerate X (ULift.{1} ℤ) (n + 2)).liftQ
    (Finsupp.linearCombination (ULift.{1} ℤ) fun c ↦ Additive.ofMul (basedClass x c)) <| by
      rw [CubicalChain.degenerate_def, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      simp [basedClass_of_isDegenerate hc, HomotopyGroup.ofMul_const]

@[simp]
theorem basedClassHom_ofCube {n : ℕ} (c : SingularCube X (n + 2)) :
    basedClassHom x n (ofCube X (ULift.{1} ℤ) c) = Additive.ofMul (basedClass x c) := by
  simp [basedClassHom, ofCube_def]

/-- An `(n + 2)`-based cube is sent to its class as a generalized loop. -/
theorem basedClassHom_ofCube_of_isBased {n : ℕ} {c : SingularCube X (n + 2)}
    (hc : c.IsBased (n + 2) x) :
    basedClassHom x n (ofCube X (ULift.{1} ℤ) c) =
      Additive.ofMul (α := HomotopyGroup (Fin (n + 2)) X x)
        ⟦⟨c, isBased_iff_mem_genLoop.1 hc⟩⟧ := by
  rw [basedClassHom_ofCube, basedClass_of_isBased hc]

/-- **Boundaries of based cubes have trivial class**: the boundary of an `(n + 2)`-based
`(n + 3)`-cube is sent to zero in `π_{n+2}(X, x)`. Equivalently, the alternating sum of the classes
of its faces, which are generalized loops, vanishes. -/
theorem basedClassHom_boundary_ofCube {n : ℕ} {c : SingularCube X (n + 3)}
    (hc : c.IsBased (n + 2) x) : basedClassHom x n (boundary X (ULift.{1} ℤ) (n + 2) (ofCube X (ULift.{1} ℤ) c)) = 0 := by
  have h := TauCeti.NormalizedCubicalChain.basedClassHom_boundary_ofCube hc
  simp only [boundary_ofCube, map_sum, map_smul, map_sub,
    TauCeti.NormalizedCubicalChain.basedClassHom_ofCube] at h
  simp only [boundary_ofCube, map_sum, map_smul, map_sub, basedClassHom_ofCube]
  convert h using 1

/-- The boundary of a combination of `(n + 2)`-based `(n + 3)`-cubes is sent to zero in
`π_{n+2}(X, x)`. -/
theorem basedClassHom_boundary_of_mem_span {n : ℕ} {g : NormalizedCubicalChain X (ULift.{1} ℤ) (n + 3)}
    (hg : g ∈ Submodule.span (ULift.{1} ℤ) (ofCube X (ULift.{1} ℤ) '' {c | c.IsBased (n + 2) x})) :
    basedClassHom x n (boundary X (ULift.{1} ℤ) (n + 2) g) = 0 := by
  induction hg using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨c, hc, rfl⟩ := h
    exact basedClassHom_boundary_ofCube hc
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul a _ _ h => simp [h]

end StableAdams.McDuffSegalGroupCompletion.LiftedBasedClass
