module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ElementaryFibration.AffineAlgebra
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.ElementaryFibration
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The full projection of a finite projection

* `fullProj`: the base projection `x ↦ (fibπ x).1` of the points of `A` over `O`, as a continuous
  map.
-/

noncomputable section

open Set Topology MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (O : Set (Fin m → ℂ))

/-- The base projection of the points of `A` over `O`. -/
def fullProj : C(fibX G O, O) := ⟨fun x => (fibπ G O x).1, continuous_fst.comp (continuous_fibπ G O)⟩

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
