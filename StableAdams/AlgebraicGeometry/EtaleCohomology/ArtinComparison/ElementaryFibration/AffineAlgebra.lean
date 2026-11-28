module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.HypersurfaceMultisection
public import Mathlib.Topology.Covering.Basic
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Multisection
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Algebraic elementary fibrations are coverings off the hypersurface

Let `G : ℂ[x₀, …, x_m] → A` be an algebra map whose analytic projection is a covering map off
the hypersurface `H = 0`. Split coordinates as `(y, x) = ((x₁, …, x_m), x₀)` and let `O ⊆ ℂᵐ`. Then:

* `fibX G O`: the points of `A` lying over `O`, and `fibπ : fibX G O → O × ℂ` the actual analytic
  map;
* **`isCoveringMapOn_fibπ`**: `fibπ` is a covering map over the complement of the hypersurface in
  `O × ℂ`.
-/

noncomputable section

open MvPolynomial Topology unitInterval

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
  (O : Set (Fin m → ℂ))

/-- The split analytic projection `χ ↦ (y, x)`. -/
def splitProj (χ : AffPt A) : (Fin m → ℂ) × ℂ := splitHomeo m (coordMap G χ)

/-- The points of `A` over `O`. -/
abbrev fibX : Set (AffPt A) := splitProj G ⁻¹' {p | p.1 ∈ O}

/-- `{p | p.1 ∈ O} ≃ₜ O × ℂ`. -/
def baseHomeo : {p : (Fin m → ℂ) × ℂ | p.1 ∈ O} ≃ₜ O × ℂ where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
    (continuous_snd.comp continuous_subtype_val)
  continuous_invFun := ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _

/-- The actual elementary-fibration map of points of `A` over `O`. -/
def fibπ : fibX G O → O × ℂ := baseHomeo O ∘ Set.restrictPreimage {p | p.1 ∈ O} (splitProj G)

lemma fibπ_apply (χ : fibX G O) :
    ((fibπ G O χ).1.1, (fibπ G O χ).2) = splitProj G χ.1 := rfl

variable {G} {H : MvPolynomial (Fin (m + 1)) ℂ}

/-- **The elementary-fibration map is a covering over the complement of the hypersurface.** -/
theorem isCoveringMapOn_fibπ (hcov : IsCoveringMapOn (coordMap G) {z | MvPolynomial.eval z H ≠ 0}) :
    IsCoveringMapOn (fibπ G O) (restrictBase (hyperD H) O)ᶜ := by
  have h1 : IsCoveringMapOn (splitProj G) (hyperD H)ᶜ := by
    have := hcov.homeomorph_comp (splitHomeo m)
    have hs : (hyperD H)ᶜ = (splitHomeo m).symm ⁻¹' {z | MvPolynomial.eval z H ≠ 0} := by
      ext p; exact Iff.rfl
    rw [hs]; exact this
  have h2 := (h1.restrictPreimage {p | p.1 ∈ O}).homeomorph_comp (baseHomeo O)
  have hs : (restrictBase (hyperD H) O)ᶜ = (baseHomeo O).symm ⁻¹' (Subtype.val ⁻¹' (hyperD H)ᶜ) := by
    ext q; exact Iff.rfl
  rw [hs]; exact h2

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
