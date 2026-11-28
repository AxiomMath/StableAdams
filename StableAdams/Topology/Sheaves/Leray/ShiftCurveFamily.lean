module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.CurveFamily.DirectImage
public import StableAdams.Topology.Sheaves.Leray.SingularPushforwardExact
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Vanishing stalks of the direct image presheaf give stalkwise vanishing

If the direct image presheaf `W ↦ H^{n+1}(σ⁻¹ W; k)` (`dirImPre`) of a map `σ` has zero stalks, then
`LocVanish σ k n` holds (`locVanish_of_stalk_zero`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.HigherKilling

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

/-- **Vanishing stalks of `W ↦ H^{n+1}(σ⁻¹W)` give `LocVanish`.** -/
theorem locVanish_of_stalk_zero {Ps Bs : TopCat.{0}} (σ : Ps ⟶ Bs) (k : Type) [Field k] (n : ℕ)
    (h : ∀ (v : Bs) (t : (dirImPre σ k (n + 1)).stalk v), t = 0) : LocVanish σ k n := by
  intro V y hy c
  have h0 : (dirImPre σ k (n + 1)).germ V y hy c = (dirImPre σ k (n + 1)).germ V y hy 0 := by
    rw [h _ ((dirImPre σ k (n + 1)).germ V y hy c), map_zero]
  obtain ⟨W, hyW, iU, iV, e⟩ := TopCat.Presheaf.germ_eq (dirImPre σ k (n + 1)) y hy hy c 0 h0
  refine ⟨W, leOfHom iU, hyW, ?_⟩
  rw [map_zero] at e
  exact e

variable {A : Type} [CommRing A] [Algebra ℂ A]

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
