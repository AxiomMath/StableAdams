module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.Reindexing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block permutations as symmetry maps of the smash-power products
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K : SplitSimplicial B} {s : SimplexCategory} {T : C} {l m n : ℕ}

lemma reC_reC (e : Fin (m + 1) → Fin (n + 1)) (e' : Fin (l + 1) → Fin (m + 1))
    (x : T ⟶ (K.smashPow n).obj' s) : reC e' (reC e x) = reC (e ∘ e') x :=
  prjN_ext l fun k => by rw [reC_prj, reC_prj, reC_prj]; rfl

lemma reC_id (x : T ⟶ (K.smashPow n).obj' s) : reC id x = x :=
  prjN_ext n fun k => by rw [reC_prj]; rfl

variable (K s) in
lemma powRe_comp (e : Fin (m + 1) → Fin (n + 1)) (e' : Fin (l + 1) → Fin (m + 1)) :
    powRe K s e ≫ powRe K s e' = powRe K s (e ∘ e') := by
  rw [powRe, powRe, powRe, coprod.map_map, Category.comp_id, reC_comp, Category.comp_id, reC_reC]

variable (K s) in
lemma powRe_id : powRe K s (id : Fin (n + 1) → Fin (n + 1)) = 𝟙 _ := by
  rw [powRe, reC_id, coprod.map_id_id]

@[reassoc] lemma powRe_splitStr (e : Fin (m + 1) → Fin (n + 1)) :
    powRe K s e ≫ splitStr ((K.smashPow m).p s) = splitStr ((K.smashPow n).p s) := by
  apply coprod.hom_ext
  · rw [inl_powRe_assoc, inl_splitStr, inl_splitStr]
  · rw [← Category.id_comp coprod.inr, Category.assoc, inr_powRe_assoc, inr_splitStr,
      Category.assoc, inr_splitStr, reC_p]

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B : C}
  {K : SplitSimplicial B} {s : SimplexCategory} {T : C} {n : ℕ}
  {G : C} {pG : G ⟶ B} {e : B ⟶ G} {μ : pullback pG pG ⟶ G} {he : e ≫ pG = 𝟙 B}
  {hμ : μ ≫ pG = pullback.fst _ _ ≫ pG} (A : SplitAct K e μ he hμ)

/-- With unit group coordinates the wreath action is the coordinate permutation. -/
lemma SplitAct.powActPt_unit (σ : Equiv.Perm (Fin (n + 1))) (x : T ⟶ (K.smashPow n).obj' s)
    (g : Fin (n + 1) → (T ⟶ G)) (hg : ∀ j, x ≫ (K.smashPow n).p s = g j ≫ pG)
    (hu : ∀ j, g j = x ≫ (K.smashPow n).p s ≫ e) : A.powActPt σ x g hg = reC σ x := by
  apply prjN_ext n
  intro j
  rw [A.powActPt_prj, reC_prj]
  refine Eq.trans ?_ (A.unit s (x ≫ K.prj s n (σ j)))
  congr 1
  rw [hu, Category.assoc, prj_p_assoc]

/-- The action of a permutation with unit tuple coordinates is the reindexing `powRe σ`. -/
lemma SplitAct.powAct_unit (σ : Equiv.Perm (Fin (n + 1))) {Γ : Tuple pG n}
    (c : T ⟶ B ⨿ (K.smashPow n).obj' s) (t : T ⟶ Γ.Γ)
    (h : c ≫ splitStr ((K.smashPow n).p s) = t ≫ Γ.pΓ)
    (ht : ∀ j, t ≫ Γ.γ j = t ≫ Γ.pΓ ≫ e) :
    pullback.lift c t h ≫ A.powAct s σ Γ = c ≫ powRe K s σ := by
  apply split_cases c
  · intro P q b hb
    rw [A.powAct_pt_comp, liftEqG hb rfl, A.powAct_base _ _ (by
      have := q ≫= h
      rw [reassoc_of% hb, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]), reassoc_of% hb, inl_powRe]
  · intro P q x hx
    have hxt : x ≫ (K.smashPow n).p s = (q ≫ t) ≫ Γ.pΓ := by
      have := q ≫= h
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    rw [A.powAct_pt_comp, liftEqG hx rfl, A.powAct_inr _ _ hxt, reassoc_of% hx, inr_powRe]
    congr 1
    refine A.powActPt_unit σ x _ _ fun j => ?_
    rw [Category.assoc, ht, ← Category.assoc q, ← Category.assoc (q ≫ t), ← hxt, Category.assoc]

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
