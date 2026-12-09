module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.WreathAction
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.BaseChange
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of wreath actions on smash powers

If a complement
action is compatible with a base-change structure, so are the induced wreath actions of `(σ, γ)` on
all smash powers.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B B' : C}
  {K' : SplitSimplicial B'} {K : SplitSimplicial B} {b : B' ⟶ B} (F : BC K' K b)
  {G G' : C} {pG : G ⟶ B} {pG' : G' ⟶ B'} {e : B ⟶ G} {μ : pullback pG pG ⟶ G} {he : e ≫ pG = 𝟙 B}
  {hμ : μ ≫ pG = pullback.fst _ _ ≫ pG} {e' : B' ⟶ G'} {μ' : pullback pG' pG' ⟶ G'}
  {he' : e' ≫ pG' = 𝟙 B'} {hμ' : μ' ≫ pG' = pullback.fst _ _ ≫ pG'}
  (A : SplitAct K e μ he hμ) (A' : SplitAct K' e' μ' he' hμ') {gG : G' ⟶ G} (hG : gG ≫ pG = pG' ≫ b)

/-- The complement actions commute with base change. -/
def SplitAct.IsBC : Prop :=
  ∀ s, A'.a s ≫ F.φ s = pullback.map _ _ _ _ (F.φ s) gG b (F.over s).symm hG.symm ≫ A.a s

variable {F A A' hG} (hA : SplitAct.IsBC F A A' hG) {s : SimplexCategory} {T : C} {n : ℕ}
include hA

lemma SplitAct.IsBC.actPt (x : T ⟶ K'.obj' s) (g : T ⟶ G') (h : x ≫ K'.p s = g ≫ pG') :
    A'.actPt x g h ≫ F.φ s = A.actPt (x ≫ F.φ s) (g ≫ gG)
      (by rw [Category.assoc, F.over, ← Category.assoc, h, Category.assoc, Category.assoc, hG]) := by
  rw [SplitAct.actPt, Category.assoc, hA s, ← Category.assoc, lift_pullbackMap]

lemma SplitAct.IsBC.powActPt (σ : Equiv.Perm (Fin (n + 1))) (x : T ⟶ (K'.smashPow n).obj' s)
    (g : Fin (n + 1) → (T ⟶ G')) (hg : ∀ j, x ≫ (K'.smashPow n).p s = g j ≫ pG') :
    A'.powActPt σ x g hg ≫ (F.pow n).φ s =
      A.powActPt σ (x ≫ (F.pow n).φ s) (fun j => g j ≫ gG) (fun j => by
        rw [Category.assoc, (F.pow n).over, ← Category.assoc, hg, Category.assoc, Category.assoc,
          hG]) := by
  apply prjN_ext
  intro j
  rw [Category.assoc, BC.pow_prj, ← Category.assoc, A'.powActPt_prj, hA.actPt, A.powActPt_prj]
  exact A.actPt_congr (by rw [Category.assoc, Category.assoc, BC.pow_prj]) _ _

variable {Γ' : Tuple pG' n} {Γ : Tuple pG n} {gΓ : Γ'.Γ ⟶ Γ.Γ} (hΓp : gΓ ≫ Γ.pΓ = Γ'.pΓ ≫ b)
  (hΓ : ∀ j, gΓ ≫ Γ.γ j = Γ'.γ j ≫ gG)
include hΓp hΓ

/-- The wreath actions commute with base
change. -/
theorem SplitAct.IsBC.powAct (σ : Equiv.Perm (Fin (n + 1))) :
    A'.powAct s σ Γ' ≫ coprod.map b ((F.pow n).φ s) =
      pullback.map _ _ _ _ (coprod.map b ((F.pow n).φ s)) gΓ b
        (splitStr_bc b _ ((F.pow n).over s)).symm hΓp.symm ≫ A.powAct s σ Γ := by
  apply split_cases (pullback.fst (splitStr ((K'.smashPow n).p s)) Γ'.pΓ)
  · intro P q x₀ hx
    have hq : q = pullback.lift (x₀ ≫ coprod.inl) (q ≫ pullback.snd _ _)
        (by rw [← hx, Category.assoc, Category.assoc, pullback.condition]) :=
      pullback.hom_ext (by rw [pullback.lift_fst, hx]) (by rw [pullback.lift_snd])
    have hb : x₀ = (q ≫ pullback.snd _ _) ≫ Γ'.pΓ := by
      have := q ≫= pullback.condition (f := splitStr ((K'.smashPow n).p s)) (g := Γ'.pΓ)
      rw [reassoc_of% hx, inl_splitStr, Category.comp_id] at this
      rw [this, Category.assoc]
    rw [hq, A'.powAct_base_assoc _ _ hb, coprod.inl_map, lift_pullbackMap_assoc,
      liftEqG (show (x₀ ≫ coprod.inl) ≫ coprod.map b ((F.pow n).φ s) = (x₀ ≫ b) ≫ coprod.inl by
        rw [Category.assoc, coprod.inl_map, Category.assoc]) rfl,
      A.powAct_base _ _ (by simp only [hb, Category.assoc, hΓp]),
      Category.assoc]
  · intro P q x hx
    have hq : q = pullback.lift (x ≫ coprod.inr) (q ≫ pullback.snd _ _)
        (by rw [← hx, Category.assoc, Category.assoc, pullback.condition]) :=
      pullback.hom_ext (by rw [pullback.lift_fst, hx]) (by rw [pullback.lift_snd])
    have hxt : x ≫ (K'.smashPow n).p s = (q ≫ pullback.snd _ _) ≫ Γ'.pΓ := by
      have := q ≫= pullback.condition (f := splitStr ((K'.smashPow n).p s)) (g := Γ'.pΓ)
      rw [reassoc_of% hx, inr_splitStr] at this
      rw [this, Category.assoc]
    rw [hq, A'.powAct_inr_assoc _ _ hxt, coprod.inr_map, ← Category.assoc, hA.powActPt,
      lift_pullbackMap_assoc,
      liftEqG (show (x ≫ coprod.inr) ≫ coprod.map b ((F.pow n).φ s) =
        (x ≫ (F.pow n).φ s) ≫ coprod.inr by rw [Category.assoc, coprod.inr_map, Category.assoc]) rfl,
      A.powAct_inr _ _ (by
        rw [Category.assoc, (F.pow n).over, ← Category.assoc, hxt]
        simp only [Category.assoc, hΓp])]
    congr 1
    exact A.powActPt_congr rfl (funext fun j => by
      simp only [Category.assoc, hΓ]) _

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
