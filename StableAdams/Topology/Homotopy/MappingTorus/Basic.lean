module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Path
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The closed loop of a mapping torus

The ordinary mapping torus identifies the initial end of the cylinder by the identity and the
final end by the given endomorphism. Its positive loop traverses the interval before closing
in the vertex space.
-/

open unitInterval Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, X))

/-- The two seams of the ordinary mapping torus. -/
inductive Seam : X ⊕ (I × X) → X ⊕ (I × X) → Prop
  | start (x : X) : Seam (Sum.inr (0, x)) (Sum.inl x)
  | finish (x : X) : Seam (Sum.inr (1, x)) (Sum.inl (f x))

/-- The ordinary topological quotient defining the mapping torus. -/
abbrev Torus := Quot (Seam f)

/-- The inclusion of the vertex space. -/
def vertex : C(X, Torus f) :=
  ⟨fun x => Quot.mk _ (Sum.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- The characteristic map of the cylinder, with parameter first. -/
def cylinder : C(I × X, Torus f) :=
  ⟨fun z => Quot.mk _ (Sum.inr z), continuous_quot_mk.comp continuous_inr⟩

@[simp] theorem cylinder_zero (x : X) : cylinder f (0, x) = vertex f x :=
  Quot.sound (Seam.start x)

@[simp] theorem cylinder_one (x : X) : cylinder f (1, x) = vertex f (f x) :=
  Quot.sound (Seam.finish x)

/-- Descend a vertex map and cylinder map agreeing on the two seams. -/
def desc (g : C(X, Y)) (h : C(I × X, Y))
    (h₀ : ∀ x, h (0, x) = g x) (h₁ : ∀ x, h (1, x) = g (f x)) : C(Torus f, Y) where
  toFun := Quot.lift (Sum.elim g h) (by rintro _ _ (⟨x⟩ | ⟨x⟩); exacts [h₀ x, h₁ x])
  continuous_toFun := continuous_quot_lift _ (g.continuous.sumElim h.continuous)

@[simp] theorem desc_vertex (g : C(X, Y)) (h : C(I × X, Y)) (h₀ h₁) (x : X) :
    desc f g h h₀ h₁ (vertex f x) = g x := rfl

@[simp] theorem desc_cylinder (g : C(X, Y)) (h : C(I × X, Y)) (h₀ h₁) (z : I × X) :
    desc f g h h₀ h₁ (cylinder f z) = h z := rfl

/-- The path from `x` to `f x` given by increasing the cylinder parameter. -/
def intervalPath (x : X) : Path (vertex f x) (vertex f (f x)) where
  toFun t := cylinder f (t, x)
  continuous_toFun := (cylinder f).continuous.comp (continuous_id.prodMk continuous_const)
  source' := cylinder_zero f x
  target' := cylinder_one f x

/-- First traverse the cylinder positively, then return to `x` through the vertex space. -/
def loop (x : X) (c : Path (f x) x) : Path (vertex f x) (vertex f x) :=
  (intervalPath f x).trans (c.map (vertex f).continuous)

/-- Endpoint identification on the unit interval, in the presentation of `AddCircle`. -/
abbrev IntervalCircle := Quot (AddCircle.EndpointIdent (1 : ℝ) 0)

/-- The quotient map of the interval. -/
def intervalQuot : C(I, IntervalCircle) :=
  ⟨fun t => Quot.mk _ ⟨t, by rw [zero_add]; exact t.property⟩,
    continuous_quot_mk.comp (continuous_subtype_val.subtype_mk
      (fun t : I => by rw [zero_add]; exact t.property))⟩

@[simp] theorem intervalQuot_one : intervalQuot 1 = intervalQuot 0 := by
  change Quot.mk (AddCircle.EndpointIdent (1 : ℝ) 0) _ = Quot.mk _ _
  refine Eq.trans ?_ (Quot.sound (AddCircle.EndpointIdent.mk (p := (1 : ℝ)) (a := 0))).symm
  exact congrArg (Quot.mk _) (Subtype.ext (zero_add (1 : ℝ)).symm)

/-- Collapse the vertex space to the endpoint of `I/∂I`, retaining the interval coordinate. -/
def collapse : C(Torus f, IntervalCircle) :=
  desc f (ContinuousMap.const X (intervalQuot 0)) (intervalQuot.comp ContinuousMap.fst)
    (fun _ => rfl) (fun _ => intervalQuot_one)

@[simp] theorem collapse_vertex (x : X) : collapse f (vertex f x) = intervalQuot 0 := rfl

@[simp] theorem collapse_cylinder (t : I) (x : X) :
    collapse f (cylinder f (t, x)) = intervalQuot t := rfl

/-- The increasing, endpoint-identified interval. -/
def positiveLoop : Path (intervalQuot 0) (intervalQuot 0) where
  toContinuousMap := intervalQuot
  source' := rfl
  target' := intervalQuot_one

/-- Under the collapse, the closing path disappears and the interval keeps its direction. -/
theorem collapse_loop (x : X) (c : Path (f x) x) :
    Path.Homotopic ((loop f x c).map (collapse f).continuous) positiveLoop := by
  rw [loop, Path.map_trans]
  have h : (c.map (vertex f).continuous).map (collapse f).continuous = Path.refl (intervalQuot 0) :=
    Path.ext (funext fun _ => rfl)
  rw [h]
  exact Path.Homotopic.trans_refl positiveLoop

/-- The interval quotient with its positive orientation, parametrized as the complex unit circle. -/
def intervalCircleHomeo : IntervalCircle ≃ₜ Circle :=
  (AddCircle.homeoIccQuot (1 : ℝ) 0).symm.trans (AddCircle.homeomorphCircle one_ne_zero)

/-- The interval quotient homeomorphism follows the counterclockwise exponential. -/
theorem intervalCircleHomeo_apply (t : I) :
    intervalCircleHomeo (intervalQuot t) = Circle.exp (2 * Real.pi * (t : ℝ)) := by
  unfold intervalCircleHomeo
  rw [Homeomorph.trans_apply]
  have h : (AddCircle.homeoIccQuot (1 : ℝ) 0).symm (intervalQuot t) =
      ((t : ℝ) : UnitAddCircle) := rfl
  rw [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

/-- Descend an invariant vertex map by making it constant along each cylinder interval. -/
def descInvariant (g : C(X, Y)) (hg : ∀ x, g (f x) = g x) : C(Torus f, Y) :=
  desc f g (g.comp ContinuousMap.snd) (fun _ => rfl) (fun x => (hg x).symm)

@[simp] theorem descInvariant_vertex (g : C(X, Y)) (hg : ∀ x, g (f x) = g x) (x : X) :
    descInvariant f g hg (vertex f x) = g x := rfl

@[simp] theorem descInvariant_cylinder (g : C(X, Y)) (hg : ∀ x, g (f x) = g x) (t : I) (x : X) :
    descInvariant f g hg (cylinder f (t, x)) = g x := rfl

/-- A constant-interval extension sends the loop to the image of the closing path, with only
an initial constant segment removed. -/
theorem descInvariant_loop (g : C(X, Y)) (hg : ∀ x, g (f x) = g x)
    (x : X) (c : Path (f x) x) :
    Path.Homotopic ((loop f x c).map (descInvariant f g hg).continuous)
      ((c.map g.continuous).cast (hg x).symm rfl) := by
  have hh := Path.Homotopic.refl_trans ((c.map g.continuous).cast (hg x).symm rfl)
  have he : (loop f x c).map (descInvariant f g hg).continuous =
      (Path.refl (g x)).trans ((c.map g.continuous).cast (hg x).symm rfl) := by
    exact Path.ext (funext fun t => by
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · exact congrArg (descInvariant f g hg)
            (ite_eq_left ht : (loop f x c) t = _) |>.trans ((ite_eq_left ht).symm)
      · exact congrArg (descInvariant f g hg)
            (ite_eq_right ht : (loop f x c) t = _) |>.trans ((ite_eq_right ht).symm))
  exact he ▸ hh

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
