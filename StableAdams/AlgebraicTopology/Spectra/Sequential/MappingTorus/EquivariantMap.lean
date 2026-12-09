module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.Realization
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Directed maps of closed mapping tori

An equivariant continuous vertex map descends to the actual torus quotient without changing
its interval coordinate. This preserves the positive loop and its integral winding.
-/

open unitInterval Topology CategoryTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The literal quotient map induced by an equivariant vertex map. -/
def map (f : C(X, X)) (g : C(Y, Y)) (j : C(X, Y))
    (hj : ∀ x, j (f x) = g (j x)) : C(Torus f, Torus g) :=
  desc f ((vertex g).comp j)
    ((cylinder g).comp (ContinuousMap.prodMap (ContinuousMap.id I) j))
    (fun x => cylinder_zero g (j x))
    (fun x => (cylinder_one g (j x)).trans (congrArg (vertex g) (hj x).symm))

@[simp] theorem map_vertex (f : C(X, X)) (g : C(Y, Y)) (j : C(X, Y))
    (hj : ∀ x, j (f x) = g (j x)) (x : X) :
    map f g j hj (vertex f x) = vertex g (j x) := rfl

@[simp] theorem map_cylinder (f : C(X, X)) (g : C(Y, Y)) (j : C(X, Y))
    (hj : ∀ x, j (f x) = g (j x)) (t : I) (x : X) :
    map f g j hj (cylinder f (t, x)) = cylinder g (t, j x) := rfl

/-- A descended map is determined by its vertex and full-interval restrictions. -/
theorem continuousMap_ext (f : C(X, X)) {A : Type*} [TopologicalSpace A]
    {r s : C(Torus f, A)} (hv : ∀ x, r (vertex f x) = s (vertex f x))
    (hc : ∀ t x, r (cylinder f (t, x)) = s (cylinder f (t, x))) : r = s := by
  apply ContinuousMap.ext
  intro z
  induction z using Quot.ind with
  | mk z =>
    rcases z with x | ⟨t, x⟩
    · exact hv x
    · exact hc t x

/-- The image closing path starts at the actual image under the target endomorphism. -/
def mapClosingPath (f : C(X, X)) (g : C(Y, Y)) (j : C(X, Y))
    (hj : ∀ x, j (f x) = g (j x)) (x : X) (c : Path (f x) x) :
    Path (g (j x)) (j x) :=
  (c.map j.continuous).cast (hj x).symm rfl

/-- Exact naturality of the positive loop, including the entire closing path. -/
theorem map_loop (f : C(X, X)) (g : C(Y, Y)) (j : C(X, Y))
    (hj : ∀ x, j (f x) = g (j x)) (x : X) (c : Path (f x) x) :
    (loop f x c).map (map f g j hj).continuous =
      loop g (j x) (mapClosingPath f g j hj x c) := by
  apply Path.ext
  funext t
  change map f g j hj ((loop f x c) t) =
    (loop g (j x) (mapClosingPath f g j hj x c)) t
  simp only [loop, Path.trans_apply]
  split_ifs <;> rfl

/-- At equal universes this is the existing spectral comparison's torus map, definitionally. -/
theorem map_eq_torusMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, X)) (g : C(Y, Y)) (j : C(X, Y))
    (hj : ∀ x, j (f x) = g (j x)) :
    map f g j hj = torusMap (a := f) (b := g) j hj := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
