module

public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.Stalk
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.FaceLabelGluing
public import Mathlib.CategoryTheory.Sites.LocallySurjective

@[expose] public section

/-!
# Consistent face labellings over `⦋1⦌`

`pairwiseConsistent_zero`: any family `ws : Fin 2 → (⦋k⦌ ⟶ ⦋0⦌) → Q` of labellings of the two
faces of `⦋1⦌` is pairwise consistent (`PairwiseConsistent`), because no map `⦋k⦌ ⟶ ⦋1⦌` misses
both vertices.
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {C : Type u} [Category.{v} C]

variable (K : SimplicialObject (Cᵒᵖ ⥤ Type v)) (k : ℕ) {P : Cᵒᵖ ⥤ Type v} (f : P ⟶ K _⦋k⦌)

section matching

variable {J : GrothendieckTopology C} [Presheaf.IsLocallySurjective J f]

/-- No map `⦋k⦌ ⟶ ⦋1⦌` misses both vertices. -/
lemma pairwiseConsistent_zero {Q : Type*} (ws : Fin 2 → (⦋k⦌ ⟶ ⦋0⦌) → Q) :
    PairwiseConsistent ws := by
  intro a b α ha hb
  by_cases hab : a = b
  · subst hab
    rfl
  · exfalso
    have h1 := ha 0
    have h2 := hb 0
    have h3 := (α.toOrderHom 0).isLt
    have h4 := a.isLt
    have h5 := b.isLt
    simp only [SimplexCategory.len_mk] at h3
    rw [ne_eq, Fin.ext_iff] at h1 h2
    rw [Fin.ext_iff] at hab
    omega

end matching

end SheafCech

end StableAdams.EtaleHomotopyType
