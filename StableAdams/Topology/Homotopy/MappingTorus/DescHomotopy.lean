module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.MappingTorus.CoconeHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative homotopies of closed mapping-torus descents

Jointly continuous cylinder families descend through the two literal seams.
A homotopy fixed at both interval ends induces a homotopy fixed on the vertex space.
-/

open unitInterval
open scoped Topology.Homotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u v w
variable {X : Type u} {Y : Type v} {T : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

/-- A jointly continuous family on the actual quotient, with locally compact parameter. -/
def descFamily [LocallyCompactSpace T] (f : C(X, X))
    (g : C(X × T, Y)) (h : C((I × X) × T, Y))
    (h₀ : ∀ x s, h ((0, x), s) = g (x, s))
    (h₁ : ∀ x s, h ((1, x), s) = g (f x, s)) : C(Torus f × T, Y) :=
  (desc f g.curry h.curry
    (fun x => ContinuousMap.ext (h₀ x))
    (fun x => ContinuousMap.ext (h₁ x))).uncurry

/-- Every parameter value restricts to the prescribed vertex family. -/
theorem descFamily_vertex [LocallyCompactSpace T] (f : C(X, X))
    (g : C(X × T, Y)) (h : C((I × X) × T, Y)) (h₀ h₁) (x : X) (s : T) :
    descFamily f g h h₀ h₁ (vertex f x, s) = g (x, s) := rfl

/-- Every cylinder and family parameter survives the quotient construction. -/
theorem descFamily_cylinder [LocallyCompactSpace T] (f : C(X, X))
    (g : C(X × T, Y)) (h : C((I × X) × T, Y)) (h₀ h₁)
    (t : I) (x : X) (s : T) :
    descFamily f g h h₀ h₁ (cylinder f (t, x), s) = h ((t, x), s) := rfl

variable (f : C(X, X)) (j : C(X, Y))
  (H₀ H₁ : j.Homotopy (j.comp f))
  (K : ContinuousMap.HomotopyRel H₀.toContinuousMap H₁.toContinuousMap
    {z : I × X | z.1 = 0 ∨ z.1 = 1})

/-- Descent of a two-parameter cylinder homotopy, relative to the whole vertex space. -/
def descHomotopyRel : ContinuousMap.HomotopyRel
    (descHomotopy f j H₀) (descHomotopy f j H₁) (Set.range (vertex f)) where
  toContinuousMap :=
    (descFamily f (j.comp ContinuousMap.fst)
      (K.toHomotopy.toContinuousMap.comp ContinuousMap.prodSwap)
      (fun x s => (K.eq_fst s (Or.inl rfl)).trans (H₀.apply_zero x))
      (fun x s => (K.eq_fst s (Or.inr rfl)).trans (H₀.apply_one x))).comp
      ContinuousMap.prodSwap
  map_zero_left q := by
    induction q using Quot.ind with
    | mk z =>
      rcases z with x | ⟨t, x⟩
      · rfl
      · exact K.apply_zero (t, x)
  map_one_left q := by
    induction q using Quot.ind with
    | mk z =>
      rcases z with x | ⟨t, x⟩
      · rfl
      · exact K.apply_one (t, x)
  prop' s q hq := by
    obtain ⟨x, rfl⟩ := hq
    rfl

/-- The vertex map is fixed at every homotopy parameter, without source compactness. -/
theorem descHomotopyRel_vertex (s : I) (x : X) :
    descHomotopyRel f j H₀ H₁ K (s, vertex f x) = j x := rfl

/-- The entire two-parameter cylinder is the supplied joint homotopy. -/
theorem descHomotopyRel_cylinder (s t : I) (x : X) :
    descHomotopyRel f j H₀ H₁ K (s, cylinder f (t, x)) = K (s, (t, x)) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
