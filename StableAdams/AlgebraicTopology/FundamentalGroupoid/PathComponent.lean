module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Fundamental groups of path components

Based loops and their relative homotopies take values in the basepoint's path component.
-/

open unitInterval

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.PathComponent

variable {X : Type*} [TopologicalSpace X] (x : X)

/-- The inclusion of the path component with its subspace topology. -/
def incl : C(pathComponent x, X) := ⟨Subtype.val, continuous_subtype_val⟩

private theorem path_mem {a b : X} (p : Path a b) (ha : a ∈ pathComponent x) (t : I) :
    p t ∈ pathComponent x := by
  haveI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩)
  apply Joined.mem_pathComponent _ ha
  simpa only [p.source] using (PathConnectedSpace.joined (0 : I) t).map p.continuous

private def restrictPath {a b : pathComponent x} (p : Path a.val b.val) : Path a b where
  toFun t := ⟨p t, path_mem x p a.property t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem restrictPath_map {a b : pathComponent x} (p : Path a b) :
    restrictPath x (p.map (incl x).continuous) = p :=
  Path.ext (funext fun _ => Subtype.ext rfl)

private def restrictHomotopy {a b : pathComponent x} {p q : Path a.val b.val}
    (H : p.Homotopy q) : (restrictPath x p).Homotopy (restrictPath x q) where
  toFun z := ⟨H z, path_mem x (H.eval z.1) a.property z.2⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.apply_zero t)
  map_one_left t := Subtype.ext (H.apply_one t)
  prop' s t ht := Subtype.ext (ContinuousMap.HomotopyRel.eq_fst H s ht)

/-- Inclusion of a path component induces a bijection on π₁ at any point in it. -/
theorem fundamentalGroupMap_bijective_at (b : pathComponent x) :
    Function.Bijective (FundamentalGroup.map (incl x) b) := by
  refine ⟨?_, ?_⟩
  · intro a a' h
    obtain ⟨a⟩ := a
    obtain ⟨a'⟩ := a'
    replace h := congrArg CategoryTheory.End.asHom h
    induction a using Path.Homotopic.Quotient.ind with
    | mk p =>
      induction a' using Path.Homotopic.Quotient.ind with
      | mk q =>
        change Path.Homotopic.Quotient.mk (p.map (incl x).continuous) =
          Path.Homotopic.Quotient.mk (q.map (incl x).continuous) at h
        obtain ⟨H⟩ := Quotient.exact h
        have hr : Path.Homotopic (restrictPath x (p.map (incl x).continuous))
            (restrictPath x (q.map (incl x).continuous)) := ⟨restrictHomotopy x H⟩
        rw [restrictPath_map, restrictPath_map] at hr
        exact congrArg CategoryTheory.End.of (Quotient.sound hr)
  · intro a
    obtain ⟨a⟩ := a
    induction a using Path.Homotopic.Quotient.ind with
    | mk p =>
      let pp : Path b b := restrictPath x p
      refine ⟨FundamentalGroup.fromPath ⟦pp⟧, ?_⟩
      apply CategoryTheory.End.ext
      change Path.Homotopic.Quotient.mk (pp.map (incl x).continuous) = Path.Homotopic.Quotient.mk p
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ => rfl))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.PathComponent
