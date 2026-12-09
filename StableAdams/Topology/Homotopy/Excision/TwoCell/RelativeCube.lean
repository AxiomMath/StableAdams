module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.CubeCoordinates

@[expose] public section

/-!
# Relative cubes and their homotopies in coordinates

Membership in `RelGenLoop (m + 1) X A a` and relative homotopies, tested in the coordinates of
`relative-cube-conventions` (the distinguished coordinate last): the last top face goes to `A`,
the jar `init y ∈ ∂I^m ∨ y_last = 0` goes to `a`.
-/

open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

open StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram

variable {X : Type*} [TopologicalSpace X] {A : Set X} {a : A} {m : ℕ}

lemma mem_boundaryJar_iff' (y : Fin (m + 1) → I) :
    y ∈ StableAdams.GammaSpaceHomotopyTheory.Whitehead.Cube.boundaryJar (m + 1) ↔
      Fin.init y ∈ Cube.boundary (Fin m) ∨ y (Fin.last m) = 0 := by
  have := snoc_mem_boundaryJar_iff (Fin.init y) (y (Fin.last m))
  rwa [Fin.snoc_init_self] at this

/-- Membership test for relative cubes in coordinates. -/
lemma mem_relGenLoop_of (f : C(Fin (m + 1) → I, X))
    (hlid : ∀ y : Fin (m + 1) → I, y (Fin.last m) = 1 → f y ∈ A)
    (hjar : ∀ y : Fin (m + 1) → I, Fin.init y ∈ Cube.boundary (Fin m) ∨ y (Fin.last m) = 0 →
      f y = a) : f ∈ RelGenLoop (m + 1) X A a :=
  RelGenLoop.mem_of_boundaryLid_and_boundaryJar f (fun y hy => hlid y hy)
    (fun y hy => hjar y ((mem_boundaryJar_iff' y).1 hy))

lemma relGenLoop_lid (f : RelGenLoop (m + 1) X A a) (y : Fin (m + 1) → I)
    (hy : y (Fin.last m) = 1) : f.1 y ∈ A :=
  f.2.1 y ⟨Fin.last m, Or.inr hy⟩

lemma relGenLoop_jar (f : RelGenLoop (m + 1) X A a) (y : Fin (m + 1) → I)
    (hy : Fin.init y ∈ Cube.boundary (Fin m) ∨ y (Fin.last m) = 0) : f.1 y = a :=
  f.2.2 y ((mem_boundaryJar_iff' y).2 hy)

/-- A relative homotopy from a family of maps all of whose stages are relative cubes. -/
lemma relHomotopic_of_family (f g : RelGenLoop (m + 1) X A a)
    (G : C(I × (Fin (m + 1) → I), X)) (h0 : ∀ y, G (0, y) = f.1 y) (h1 : ∀ y, G (1, y) = g.1 y)
    (hlid : ∀ t (y : Fin (m + 1) → I), y (Fin.last m) = 1 → G (t, y) ∈ A)
    (hjar : ∀ t (y : Fin (m + 1) → I),
      Fin.init y ∈ Cube.boundary (Fin m) ∨ y (Fin.last m) = 0 → G (t, y) = a) :
    RelGenLoop.Homotopic f g :=
  ⟨{ toFun := G
     continuous_toFun := G.continuous
     map_zero_left := h0
     map_one_left := h1
     prop' := fun t => mem_relGenLoop_of _ (fun y hy => hlid t y hy) (fun y hy => hjar t y hy) }⟩

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision
