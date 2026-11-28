module

public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Levels
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficient properties of the Bousfield–Kan `𝔽_p`-completion

For a prime `p`, the literal completion functor
`StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p = resolutionFunctor (simplicialMonad (ZMod p)) ⋙ Tot`
on `SSet.{0}` satisfies:

* (A) `completion₀_kanComplex`: every `(completionFunctor₀ p).obj A` is a Kan complex, for every
  `A`, including the empty simplicial set;
* (B) `completion₀_map_isWeakEquivalence`: `completionFunctor₀ p` sends weak equivalences to weak
  equivalences, for all `A`, `B`, including empty ones;
* (C) `completion₀_point_isWeakEquivalence`: the completion of the point is weakly contractible.

`bk_completion_coefficient_props` packages the three conjuncts.

Proof. For `A` with a vertex `x₀`, the affine resolution is Reedy fibrant
(`affine_resolution_reedy_fibrancy_gamma`). `Tot Z` is Kan for Reedy fibrant `Z`
(`tot_kanComplex_of_reedyFib`: a horn in `Tot Z` is a lifting problem of `Λ ⊗ Δ[•] ⟶ Δ ⊗ Δ[•]`,
whose relative latching maps are the anodyne pushout-products `Λ ⊗ Δ[n] ∪ Δ ⊗ ∂Δ[n] ⊆ Δ ⊗ Δ[n]`).
A weak equivalence `f` induces levelwise weak equivalences `T^{n+1} f` (homology detection for
one affine stage, iterated), and `Tot` preserves weak equivalences between Reedy fibrant objects
(`tot_weakEquivalence_of_reedy`, Ken Brown's lemma in the Reedy model structure, `Tot` of a Reedy
trivial fibration being a trivial fibration). For `A` without vertices the resolution levels are
empty (an affine combination has coefficient sum `1`), so is `Tot`, and a weak equivalence out of
`A` has empty target. The resolution of the point is a levelwise point.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCoefficient

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine

variable (p : ℕ) [Fact p.Prime]

/-- **(A) The completion of any simplicial set is a Kan complex.** -/
theorem completion₀_kanComplex (A : SSet.{0}) : SSet.KanComplex ((completionFunctor₀ p).obj A) := by
  by_cases h : Nonempty (A _⦋0⦌)
  · obtain ⟨x₀⟩ := h
    exact tot_kanComplex_of_reedyFib _
      (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma (ZMod p) A x₀).1
  · exact kanComplex_of_isEmpty _ (isEmpty_tot_resolution (ZMod p) A (not_nonempty_iff.1 h))

/-- **(B) The completion preserves weak equivalences.** -/
theorem completion₀_map_isWeakEquivalence {A B : SSet.{0}} (f : A ⟶ B)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor₀ p).map f) := by
  by_cases h : Nonempty (A _⦋0⦌)
  · obtain ⟨x₀⟩ := h
    exact tot_weakEquivalence_of_reedy (resolutionMap (simplicialMonad (ZMod p)) f)
      (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma (ZMod p) A x₀).2.1
      (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma (ZMod p) B
        (f.app _ x₀)).2.1
      (fun n => isWeakEquivalence_pwMap (ZMod p) f hf x₀ (n.len + 1))
  · have hA := not_nonempty_iff.1 h
    have hB := isEmpty_of_isWeakEquivalence hf hA
    have := isIso_of_isEmpty ((completionFunctor₀ p).map f) (isEmpty_tot_resolution (ZMod p) A hA)
      (isEmpty_tot_resolution (ZMod p) B hB)
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

omit [Fact p.Prime] in
/-- **(C) The completion of the point is weakly contractible.** -/
theorem completion₀_point_isWeakEquivalence :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (toUnit ((completionFunctor₀ p).obj (𝟙_ SSet.{0}))) := by
  let _ : ∀ (n : SimplexCategory) (k : SimplexCategoryᵒᵖ),
      Unique (((resolution (simplicialMonad (ZMod p)) (𝟙_ SSet.{0})).obj n).obj k) :=
    fun n k => uniquePwObj (ZMod p) _ uniqueUnitObj (n.len + 1) k
  have : IsIso (toUnit ((completionFunctor₀ p).obj (𝟙_ SSet.{0}))) :=
    isIso_toUnit_of_unique _ (uniqueTotObj (resolution (simplicialMonad (ZMod p)) (𝟙_ SSet.{0})))
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **The BK coefficient properties of `completionFunctor₀ p`**: Kan values for every input,
preservation of weak equivalences for all inputs, and weak contractibility of the completed
point. -/
theorem bk_completion_coefficient_props (p : ℕ) [Fact p.Prime] :
    (∀ A : SSet.{0}, SSet.KanComplex ((completionFunctor₀ p).obj A)) ∧
    (∀ {A B : SSet.{0}} (f : A ⟶ B), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor₀ p).map f)) ∧
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (toUnit ((completionFunctor₀ p).obj (𝟙_ SSet.{0}))) :=
  ⟨completion₀_kanComplex p, fun f hf => completion₀_map_isWeakEquivalence p f hf,
    completion₀_point_isWeakEquivalence p⟩

end StableAdams.ArithmeticFractureSquare.BKCoefficient
