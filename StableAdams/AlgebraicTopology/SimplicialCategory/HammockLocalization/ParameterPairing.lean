module

public import Mathlib.Order.BourbakiWitt
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.Basic
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# Pairing hammock words with a parameter simplex

Support for `hammock-relative-transformation-prisms`. For a relative category `(C, W)` put
`(C × [1], W₁)` with `W₁` the arrows whose `C`-component lies in `W` (`WFst W`). A monotone row
index `l : [n] → [1]` pairs every vertical chain `c : [n] → C` with `l`, giving the chain
`j ↦ (c_j, l_j)` of `C × [1]` (`pairChain`), and every column with the identity of `l`
(`pairCol`). This is a prefunctor of column quivers (`pairQ`) which

* preserves every reduction step (`step_pair`), hence normal forms after any further relative
  functor;
* commutes with row restriction, `θ` acting on `l` by precomposition (`restrict_pairQ`).
-/

open CategoryTheory Quiver Simplicial

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Hammock.Column

variable {C : Type u} [Category.{v} C]

/-- The relative structure of `C × [1]`: arrows whose `C`-component is marked. -/
def WFst (W : MorphismProperty C) : MorphismProperty (C × Fin 2) := fun _ _ f => W f.1

instance (W : MorphismProperty C) [W.IsStableUnderComposition] :
    (WFst W).IsStableUnderComposition where
  comp_mem f g hf hg := W.comp_mem f.1 g.1 hf hg

instance (W : MorphismProperty C) [W.ContainsIdentities] : (WFst W).ContainsIdentities where
  id_mem X := W.id_mem X.1

instance (W : MorphismProperty C) [W.IsMultiplicative] : (WFst W).IsMultiplicative where

variable {W : MorphismProperty C} {n : ℕ}

/-- The functor `[n] ⥤ [1]` of a row index. -/
abbrev lf (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) : Fin (n + 1) ⥤ Fin 2 :=
  l.toOrderHom.monotone.functor

/-- **The paired chain** `j ↦ (c_j, l_j)`. -/
def pairChain (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) (c : VChain W n) :
    VChain (WFst W) n where
  F := c.F.prod' (lf l)
  mem h := c.mem h

/-- The paired column. -/
def pairCol (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) {c d : VChain W n} :
    Column c d → Column (pairChain l c) (pairChain l d)
  | fwd α => fwd (NatTrans.prod' α (𝟙 (lf l)))
  | bwd β hβ => bwd (NatTrans.prod' β (𝟙 (lf l))) (fun i => hβ i)

/-- **The pairing prefunctor** of column quivers. -/
def pairQ (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1) :
    VChain W n ⥤q VChain (WFst W) n where
  obj c := pairChain l c
  map e := pairCol l e

variable (l : SimplexCategory.mk n ⟶ SimplexCategory.mk 1)

lemma isId_pair {c d : VChain W n} {e : Column c d} (h : IsId e) : IsId (pairCol l e) := by
  cases h with
  | fwd => exact IsId.fwd _
  | bwd hc => exact IsId.bwd _ _

/-- **Pairing commutes with row restriction.** -/
lemma restrict_pairQ {m : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) {a b : VChain W n} :
    ∀ (w : Path a b),
    (restrictQ θ).mapPath ((pairQ l).mapPath w) = (pairQ (θ ≫ l)).mapPath ((restrictQ θ).mapPath w)
  | Path.nil => rfl
  | Path.cons w e => by
    simp only [Prefunctor.mapPath_cons]
    rw [restrict_pairQ θ w]
    cases e <;> rfl

/-- The relative functor `c ↦ (c, i)`. -/
abbrev incl (i : Fin 2) : C ⥤ C × Fin 2 := (𝟭 C).prod' ((Functor.const C).obj i)

lemma incl_rel (i : Fin 2) : W ≤ (WFst W).inverseImage (incl i) := fun _ _ _ h => h

variable [W.IsStableUnderComposition]

/-- **Pairing preserves each reduction.** -/
theorem step_pair {a b : VChain W n} {p p' : Path a b} (h : Step p p') :
    Step ((pairQ l).mapPath p) ((pairQ l).mapPath p') := by
  cases h with
  | compFwd q α α' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.compFwd (x := (pairQ l).obj _) (y := (pairQ l).obj _) (z := (pairQ l).obj _) _
      (NatTrans.prod' α (𝟙 (lf l))) (NatTrans.prod' α' (𝟙 (lf l))) _
  | compBwd q β hβ β' hβ' r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.compBwd (x := (pairQ l).obj _) (y := (pairQ l).obj _) (z := (pairQ l).obj _) _
      (NatTrans.prod' β (𝟙 (lf l))) (fun i => hβ i) (NatTrans.prod' β' (𝟙 (lf l)))
      (fun i => hβ' i) _
  | del q e he r =>
    simp only [Prefunctor.mapPath_comp, Prefunctor.mapPath_cons]
    exact Step.del _ _ (isId_pair l he) _

lemma reflTransGen_pair {a b : VChain W n} {p p' : Path a b}
    (h : Relation.ReflTransGen Step p p') :
    Relation.ReflTransGen Step ((pairQ l).mapPath p) ((pairQ l).mapPath p') := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail (step_pair l hs)

end StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy
