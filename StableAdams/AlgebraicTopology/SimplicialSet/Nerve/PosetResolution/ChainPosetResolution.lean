module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPosetLastObject
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPosetFullSubcategory
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.HeightLabelledCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The finite-chain poset resolves a direct category

Let `D` be a small category with `ht : D → ℕ` strictly increasing on every nonidentity arrow.
`Chain D` is the type of nonempty finite chains `d₀ → ⋯ → d_m` (`m = 0` allowed) of nonidentity
arrows, recorded with all their objects and arrows (`ComposableArrows D m`). It is partially
ordered by face selection: `σ ≤ τ` when `σ = τ ∘ δ` as functors for a strictly increasing
`δ : Fin (m + 1) → Fin (n + 1)`. The last-object functor `last ht hht : Chain D ⥤ D` (on the
preorder category) sends `σ ≤ τ` to the terminal tail of `τ` from the selected last object, and
`N(last ht hht)` is a weak equivalence. A full subcategory gives the full subposet of chains
entirely inside it, compatibly with `last` and the inclusions; intersections and the empty case
are literal.
-/

open CategoryTheory Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace ChainPoset

open StableAdams.GammaSpaceHomotopyTheory

/-! ### The height-labelled specialization -/

section HeightLabelled

variable (C : Type u) [SmallCategory C]

/-- The last-object functor `ℓ : P(D C) ⥤ D C` of the height-labelled category `D C`. -/
noncomputable abbrev heightLabelledLast : Chain (HeightLabelled.D C) ⥤ HeightLabelled.D C :=
  last HeightLabelled.D.height (fun f hf => HeightLabelled.height_lt_of_ne_id f hf)

/-- `N ℓ : N P(D C) ⟶ N (D C)` is a weak equivalence. -/
theorem isWeakEquivalence_nerveMap_heightLabelledLast :
    SSetW.IsWeakEquivalence (nerveMap (heightLabelledLast C)) :=
  isWeakEquivalence_nerveMap_last _ _

/-- The composite `P(D C) ⥤ D C ⥤ C` also has weakly equivalent nerve map. -/
theorem isWeakEquivalence_nerveMap_heightLabelledLast_comp_π :
    SSetW.IsWeakEquivalence (nerveMap (heightLabelledLast C ⋙ HeightLabelled.π C)) :=
  (isWeakEquivalence_nerveMap_heightLabelledLast C).comp
    (HeightLabelled.isWeakEquivalence_nerveMap_π C)

end HeightLabelled

/-! ### Package -/

end ChainPoset

end StableAdams.ArithmeticFractureSquare
