module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Reversal of chains and ordinal conjugation

Combinatorics for comparing `N A` and `N(Aᵒᵖ)` by ordinal conjugation `α ↦ α^{rev}`,
`α^{rev}(i) = n - α(m - i)`: the reversal functor `revF n : Fin (n+1) ⥤ (Fin (n+1))ᵒᵖ`,
`i ↦ op (rev i)`, which intertwines conjugation of ordinal maps (`rev_toCat_revF`); the
conjugation `cj σ = σ ⋙ rev.op` of chains of `Δᵒᵖ`, an involution (`cj_cj`); and the vertex
`vtx a` of `N A`, for `A : Type` with `Category.{0}`.
-/

open CategoryTheory Opposite Simplicial

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.OpNerve

open SimplexCategory

/-! ### Reversal of composable arrows -/

/-- `i ↦ op (rev i)`, a functor `Fin (n+1) ⥤ (Fin (n+1))ᵒᵖ`. -/
def revF (n : ℕ) : Fin (n + 1) ⥤ (Fin (n + 1))ᵒᵖ where
  obj i := op (Fin.rev i)
  map h := (homOfLE (Fin.rev_le_rev.2 (leOfHom h))).op

variable {A : Type} [Category.{0} A]

/-- Conjugation of ordinal maps intertwines the reversal functors. -/
lemma rev_toCat_revF {m n : ℕ} (α : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    (toCat.map (rev.map α)).toFunctor ⋙ revF n = revF m ⋙ (toCat.map α).toFunctor.op :=
  CategoryTheory.Functor.ext (fun i => by
      change op (Fin.rev ((α.toOrderHom (Fin.rev i)).rev)) = op (α.toOrderHom (Fin.rev i))
      rw [Fin.rev_rev])
    (fun _ _ _ => Subsingleton.elim _ _)

lemma comp_eq_self {n : ℕ} {C : Type*} [Category C] (x : Fin (n + 1) ⥤ C) (f : Fin (n + 1) ⥤ Fin (n + 1))
    (hf : ∀ i, f.obj i = i) : f ⋙ x = x := by
  obtain rfl : f = 𝟭 _ := CategoryTheory.Functor.ext hf (fun _ _ _ => Subsingleton.elim _ _)
  rfl

/-! ### Conjugation of chains of `Δᵒᵖ` -/

/-- `σ ⋙ rev.op`. -/
abbrev cj {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) : ComposableArrows SimplexCategoryᵒᵖ p :=
  σ ⋙ rev.op

lemma cj_cj {p : ℕ} (σ : ComposableArrows SimplexCategoryᵒᵖ p) : cj (cj σ) = σ :=
  CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ f => by
    simp only [Functor.comp_map, Functor.op_map, eqToHom_refl, Category.id_comp,
      Category.comp_id]
    apply Quiver.Hom.unop_inj
    exact rev_map_rev_map (σ.map f).unop)

/-! ### Vertices -/

/-- The vertex `a` of `N A`. -/
abbrev vtx (a : A) : Δ[0] ⟶ nerve A := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ a)

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.OpNerve
