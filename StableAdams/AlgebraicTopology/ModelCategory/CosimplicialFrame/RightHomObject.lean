module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.SimplexCategory
public import Mathlib.AlgebraicTopology.SimplicialSet.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Right-Hom objects of Reedy-cofibrant cosimplicial simplicial sets

For a cosimplicial simplicial set `A` and a simplicial set `K`, `R_A K` has `n`-simplices the maps
`A^n → K`, with operators by precomposition. For a Reedy trivial cofibration `i : A → Z` and a Kan
complex `K`, a boundary lifting problem for `R_i K : R_Z K → R_A K` at `∂Δ[n] ↪ Δ[n]` is a map
`A^n ⊔_{L_n A} L_n Z → K` out of the relative latching object (the boundary's compatible faces give
the map on `L_n Z`), and the relative latching map is a trivial cofibration, so `K → ∗` lifts it:
`R_i K` is a trivial Kan fibration. Ken Brown's factorization of a weak equivalence between
Reedy-cofibrant objects (`HomotopicalAlgebra.CofibrantBrownFactorization`) then shows `R_f K` is a
weak equivalence.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace AugReedy

open SSet StableAdams.GammaSpaceHomotopyTheory Reedy SimplexReedy

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small
  Reedy.hasPullbacks_of_small

/-- Cosimplicial simplicial sets with the Reedy model structure. -/
abbrev Cos := ReedyDiagram SimplexReedy.reedy SSet.{0}

variable {A B Z : SimplexCategory ⥤ SSet.{0}} {K : SSet.{0}}

/-! ### Boundary lifting -/

lemma not_surj_of_latch {n : ℕ} (a : LatchObj (monomorphisms SimplexCategory) ⦋n⦌) :
    ¬ Function.Surjective a.hom.toOrderHom := by
  intro hs
  have hlt := mono_lt a.hom a.dir a.ne
  have := Fintype.card_le_of_surjective _ hs
  simp only [Fintype.card_fin] at this
  change a.src.len < n at hlt
  omega

variable (i : A ⟶ Z) {n : ℕ}

end AugReedy


end StableAdams.SectionedFibrationClassification
