module

public import StableAdams.AlgebraicTopology.KTheory.BottClass.PointEvaluation
public import StableAdams.AlgebraicTopology.KTheory.K0.Product.CommRing
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.AlgebraicTopology.KTheory.Sphere.TwoSphere.BottMultiplesSurjective
public import StableAdams.AlgebraicTopology.KTheory.BottClass.InfiniteOrder.StableDeterminantWinding
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual reduced Bott class is a normalized generator of reduced K₀(S²)

The checked integer-span surjectivity and infinite additive order combine
through the canonical integer-multiples homomorphism. The resulting additive
equivalence sends `1` to the chosen reduced Bott projection class.
-/

noncomputable section

namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory

open KTheory

/-- Integer multiples of the selected reduced Bott projection give a
normalized additive equivalence onto the genuine projection-cycle reduced
K₀ group of the literal metric two-sphere. -/
def bottReducedIntEquiv :
    ℤ ≃+ ReducedKZeroSpace SphereTwo bottNorth := by
  let f : ℤ →+ ReducedKZeroSpace SphereTwo bottNorth :=
    (zmultiplesHom (ReducedKZeroSpace SphereTwo bottNorth))
      (bottReducedKZero bottNorth)
  have hf : (f : ℤ → ReducedKZeroSpace SphereTwo bottNorth) =
      (fun k : ℤ => k • bottReducedKZero bottNorth) := by
    funext k
    simp [f]
  have hinj : Function.Injective f := by
    rw [hf]
    have hnot : ¬ IsOfFinAddOrder (bottReducedKZero bottNorth) :=
      addOrderOf_eq_zero_iff.mp bottReducedKZero_north_addOrderOf_eq_zero
    exact injective_zsmul_iff_not_isOfFinAddOrder.mpr hnot
  have hsurj : Function.Surjective f := by
    rw [hf]
    exact bottReduced_zsmul_surjective
  exact AddEquiv.ofBijective f ⟨hinj, hsurj⟩

/-- The equivalence is literally the integer scalar action on Bott. -/
@[simp] theorem bottReducedIntEquiv_apply (k : ℤ) :
    bottReducedIntEquiv k = k • bottReducedKZero bottNorth := rfl

end StableAdams.SphereKTheory.ComplexTopologicalKTheory
