module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CommonPrefix
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.MixedWord
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strong cotensor prefix simultaneous refinement

For the stipulated simplicial model data
`D` and a parameter simplicial set `K` (in the application `K = Δ[q]`; a `q`-arrow `A → B` of `C_q`
is a map `A ⊗ K ⟶ B`):

1. two strong prefixes `P¹, P²` of a run (`Run`, `Prefix`, `Prefix.IsStrong`) have a common
   strong prefix (`common`) with levelwise trivial-fibration morphisms to both, the identity on
   `T` and over every `A_l`, compatible with the parameter arrows; every `U_l` is bifibrant;
2. this is natural in ordinary marked maps of input diagrams and in maps of the supplied prefixes
   (`commonMap`), strictly functorially;
3. if `t` has an ordinary section `s_i` which is a trivial cofibration, a strong prefix is chosen
   functorially (`split`, `splitMap`) with trivial-cofibration sections `s_l`, `u_l s_l = 1`,
   `g_l (s_l ⊗ 1) = s_{l+1} f_l`, and `s_i` the given section;
4. the zero-length prefix is `(T, t, s_i)`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial

universe u v

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.MixedConv

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

/-- Every map of prefixes over a marked map of runs is levelwise weak (two-out-of-three with
the trivial fibrations `u_l`); in particular so are the natural maps of common prefixes and of
split prefixes. -/
theorem Prefix.Hom.weak {i : ℕ} {R R' : Run D K i} {φ : Run.Hom R R'} {P : Prefix R}
    {P' : Prefix R'} (ψ : Prefix.Hom φ P P') (l : ℕ) (h : l ≤ i) :
    weakEquivalences M (ψ.c l h) := by
  refine (weakEquivalences M).of_postcomp _ (P'.u l h) (we_of_tf (P'.hu l h)) ?_
  rw [ψ.hu]
  exact (weakEquivalences M).comp_mem _ _ (we_of_tf (P.hu l h)) (φ.wα l h)

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix
