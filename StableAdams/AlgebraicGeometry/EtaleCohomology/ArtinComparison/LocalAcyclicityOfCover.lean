module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Coproducts
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The summands of the analytic space of a coproduct

Let `s i : X i ⟶ Spec ℂ` be a family of schemes over `ℂ`, with coproduct `Sigma.desc s`.

* `sigmaIdx`: the continuous map from `Pt (Sigma.desc s)` to the index type sending a point to the
  index of its summand (through `sigmaPtHomeomorph`);
* `sigmaIncl`, `isEmbedding_sigmaIncl`, `range_sigmaIncl`: the inclusion of the summand `Pt (s i)`
  is an embedding with range the fibre of `sigmaIdx` over `i`;
* `fibreHomeo`: hence `Pt (s i)` is homeomorphic to that fibre.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories TopCat Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

variable (k : Type) [Field k]

section sigma

variable {ι : Type} [TopologicalSpace ι] (X : ι → Scheme.{0})
  (s : ∀ i, X i ⟶ SpecC)

/-- The summand index of a point of the coproduct. -/
def sigmaIdx : C(Pt (Sigma.desc s), ι) :=
  ⟨fun x => ((sigmaPtHomeomorph X s).symm x).1,
    (continuous_sigma fun _ => continuous_const).comp (sigmaPtHomeomorph X s).symm.continuous⟩

/-- The inclusion of a summand. -/
abbrev sigmaIncl (i : ι) : Pt (s i) → Pt (Sigma.desc s) :=
  Pt.map (s i) (Sigma.ι X i) (Sigma.ι_desc _ _)

omit [TopologicalSpace ι] in
lemma sigmaIncl_eq (i : ι) (y : Pt (s i)) : sigmaIncl X s i y = sigmaPtHomeomorph X s ⟨i, y⟩ := rfl

lemma sigmaIdx_incl (i : ι) (y : Pt (s i)) : sigmaIdx X s (sigmaIncl X s i y) = i := by
  change ((sigmaPtHomeomorph X s).symm (sigmaPtHomeomorph X s ⟨i, y⟩)).1 = i
  rw [Homeomorph.symm_apply_apply]

omit [TopologicalSpace ι] in
lemma isEmbedding_sigmaIncl (i : ι) : IsEmbedding (sigmaIncl X s i) :=
  (isOpenEmbedding_Pt_map_of_isOpenImmersion (Sigma.desc s) (s i) (Sigma.ι X i)
    (Sigma.ι_desc _ _)).1.isEmbedding

lemma range_sigmaIncl (i : ι) :
    Set.range (sigmaIncl X s i) = sigmaIdx X s ⁻¹' {i} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact sigmaIdx_incl X s i y
  · intro hx
    obtain ⟨⟨j, y⟩, hy⟩ := (sigmaPtHomeomorph X s).surjective x
    have hj : j = i := by
      have := hx
      change ((sigmaPtHomeomorph X s).symm x).1 = i at this
      rw [← hy, Homeomorph.symm_apply_apply] at this
      exact this
    subst hj
    exact ⟨y, (sigmaIncl_eq X s j y).trans hy⟩

/-- The summand `P(X_i)` as the fibre of `sigmaIdx` over `i`. -/
def fibreHomeo (i : ι) : Pt (s i) ≃ₜ sigmaIdx X s ⁻¹' {i} :=
  (isEmbedding_sigmaIncl X s i).toHomeomorph.trans (Homeomorph.setCongr (range_sigmaIncl X s i))

lemma fibreHomeo_val (i : ι) (y : Pt (s i)) :
    ((fibreHomeo X s i y : sigmaIdx X s ⁻¹' {i}) : Pt (Sigma.desc s)) = sigmaIncl X s i y := rfl

end sigma

end Artin

end StableAdams.EtaleHomotopyType
