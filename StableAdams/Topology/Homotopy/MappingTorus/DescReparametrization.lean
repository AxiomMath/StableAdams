module

public import StableAdams.Topology.Homotopy.MappingTorus.DescHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Interval reparametrization of mapping-torus descent

Convex interpolation on the actual unit interval fixes its ends and the quotient vertex space.
-/

open unitInterval
open scoped Topology.Homotopy
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
  (f : C(X, X)) (j : C(X, Y)) (H : j.Homotopy (j.comp f))
  (ρ : C(I, I)) (h₀ : ρ 0 = 0) (h₁ : ρ 1 = 1)

/-- The full homotopy with its interval parameter changed by an endpoint-preserving map. -/
def homotopyReparam : j.Homotopy (j.comp f) where
  toContinuousMap := H.toContinuousMap.comp
    (ContinuousMap.prodMap ρ (ContinuousMap.id X))
  map_zero_left x := by change H (ρ 0, x) = j x; rw [h₀, H.apply_zero]
  map_one_left x := by
    change H (ρ 1, x) = j (f x)
    exact (congrArg (fun t => H (t, x)) h₁).trans (H.apply_one x)

/-- Convex interpolation gives the two-parameter relative homotopy, rather than assuming one. -/
def homotopyReparamRel : ContinuousMap.HomotopyRel
    H.toContinuousMap (homotopyReparam f j H ρ h₀ h₁).toContinuousMap
    {z : I × X | z.1 = 0 ∨ z.1 = 1} where
  toFun z := H ((Path.Homotopy.reparam Path.id ρ ρ.continuous h₀ h₁)
    (z.1, z.2.1), z.2.2)
  continuous_toFun := H.continuous.comp
    (((Path.Homotopy.reparam Path.id ρ ρ.continuous h₀ h₁).continuous.comp
      (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  map_zero_left z :=
    congrArg (fun t => H (t, z.2))
      ((Path.Homotopy.reparam Path.id ρ ρ.continuous h₀ h₁).apply_zero z.1)
  map_one_left z :=
    congrArg (fun t => H (t, z.2))
      ((Path.Homotopy.reparam Path.id ρ ρ.continuous h₀ h₁).apply_one z.1)
  prop' s z hz := by
    rcases z with ⟨t, x⟩
    change H ((Path.Homotopy.reparam Path.id ρ ρ.continuous h₀ h₁) (s, t), x) = H (t, x)
    rcases hz with hz | hz
    · change t = 0 at hz
      rw [hz, Path.Homotopy.source]
    · change t = 1 at hz
      rw [hz, Path.Homotopy.target]

/-- The actual quotient descents are homotopic relative to the whole original vertex space. -/
def descReparamRel : ContinuousMap.HomotopyRel
    (descHomotopy f j H) (descHomotopy f j (homotopyReparam f j H ρ h₀ h₁))
    (Set.range (vertex f)) :=
  descHomotopyRel f j H (homotopyReparam f j H ρ h₀ h₁)
    (homotopyReparamRel f j H ρ h₀ h₁)

/-- At every pair of times, the whole cylinder is the explicit convex interval interpolation. -/
theorem descReparamRel_cylinder (s t : I) (x : X) :
    descReparamRel f j H ρ h₀ h₁ (s, cylinder f (t, x)) =
      H ((Path.Homotopy.reparam Path.id ρ ρ.continuous h₀ h₁) (s, t), x) := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
