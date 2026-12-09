module

public import StableAdams.Topology.Homotopy.MappingCone.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Inv
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

/-!
# Extending an actual projection family over a mapping cone

If the pullback of a finite projection family on the base has a continuous
homotopy through finite complex star projections to a constant projection,
the mapping-cone quotient glues that homotopy to the original family.  This
constructs a genuine extension, with equality on the base even before K₀.
It does not assert that equality in K₀ supplies such a homotopy.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber

open StableAdams.SphereKTheory.ComplexTopologicalKTheory
open StableAdams.SphereKTheory.TopologicalMappingCone

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Glue a base projection family to a projection homotopy over the cone
cylinder.  The upper endpoint is one fixed complex projection matrix. -/
def ProjectionFamily.extendOverCone {n : ℕ} (f : C(X, Y))
    (p : ProjectionFamily Y (Fin n))
    (H : ProjectionFamily (X × unitInterval) (Fin n))
    (q : Matrix (Fin n) (Fin n) ℂ) (hq : IsStarProjection q)
    (hattach : ∀ x : X, p (f x) = H (x, 0))
    (hapex : ∀ x : X, H (x, 1) = q) :
    ProjectionFamily (Space f) (Fin n) := by
  let g : C(Y, Matrix (Fin n) (Fin n) ℂ) := ⟨p, p.continuous⟩
  let k : C(X × unitInterval, Matrix (Fin n) (Fin n) ℂ) := ⟨H, H.continuous⟩
  let w : C(Space f, Matrix (Fin n) (Fin n) ℂ) :=
    lift f g k q hattach hapex
  refine ⟨w, w.continuous, ?_⟩
  intro z
  induction z using Quot.inductionOn with
  | _ raw =>
      rcases raw with y | a
      · exact p.isStarProjection y
      · rcases a with v | u
        · exact H.isStarProjection v
        · cases u
          exact hq

/-- The constructed family really restricts to the original base family,
pointwise and before passing to its K₀ class. -/
theorem ProjectionFamily.extendOverCone_base {n : ℕ} (f : C(X, Y))
    (p : ProjectionFamily Y (Fin n))
    (H : ProjectionFamily (X × unitInterval) (Fin n))
    (q : Matrix (Fin n) (Fin n) ℂ) (hq : IsStarProjection q)
    (hattach : ∀ x : X, p (f x) = H (x, 0))
    (hapex : ∀ x : X, H (x, 1) = q) :
    ProjectionFamily.pullback (base f)
      (ProjectionFamily.extendOverCone f p H q hq hattach hapex) = p := by
  apply ProjectionFamily.ext
  intro y
  rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.Cofiber
