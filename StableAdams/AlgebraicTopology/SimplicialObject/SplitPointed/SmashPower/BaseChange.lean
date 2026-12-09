module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.BaseChange
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.Reindexing
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change commutes with the smash-power products and coordinate reindexings

The products
`K^{∧(i+1)} ×_B K^{∧(j+1)} ⟶ K^{∧(i+j+2)}` and all coordinate reindexings commute with the
base-change maps of smash powers.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

namespace SplitSimplicial

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C] {B B' : C}
  {K' : SplitSimplicial B'} {K : SplitSimplicial B} {b : B' ⟶ B} (F : BC K' K b)
  {s : SimplexCategory} {T : C}

/-- The base-change map of a smash power on a lifted point. -/
@[reassoc] lemma BC.liftN_pow {n : ℕ} (x : Fin (n + 1) → (T ⟶ K'.obj' s)) (c : T ⟶ B')
    (hx : ∀ j, x j ≫ K'.p s = c) :
    liftN c n x hx ≫ (F.pow n).φ s =
      liftN (c ≫ b) n (fun j => x j ≫ F.φ s) (fun j => by rw [Category.assoc, F.over, ← Category.assoc, hx]) :=
  prjN_ext n fun j => by
    rw [Category.assoc, BC.pow_prj, ← Category.assoc, liftN_prj, liftN_prj]

lemma BC.catCoord_pow {i j : ℕ} (x : T ⟶ (K'.smashPow i).obj' s) (y : T ⟶ (K'.smashPow j).obj' s)
    (k : Fin (i + j + 1 + 1)) :
    catCoord i j (x ≫ (F.pow i).φ s) (y ≫ (F.pow j).φ s) k = catCoord i j x y k ≫ F.φ s := by
  by_cases hk : k.val < i + 1
  · rw [catCoord_lt _ _ _ hk, catCoord_lt _ _ _ hk, Category.assoc, BC.pow_prj, Category.assoc]
  · rw [catCoord_ge _ _ _ hk, catCoord_ge _ _ _ hk, Category.assoc, BC.pow_prj, Category.assoc]

/-- The smash-power products commute with
base change. -/
theorem BC.prodApp_bc (i j : ℕ) (s : SimplexCategory) :
    pullback.map _ _ _ _ (coprod.map b ((F.pow i).φ s)) (coprod.map b ((F.pow j).φ s)) b
        (splitStr_bc b _ ((F.pow i).over s)).symm (splitStr_bc b _ ((F.pow j).over s)).symm ≫
        prodApp (K := K) i j s =
      prodApp (K := K') i j s ≫ coprod.map b ((F.pow (i + j + 1)).φ s) := by
  apply split_ext2 (pullback.fst (splitStr ((K'.smashPow i).p s))
    (splitStr ((K'.smashPow j).p s))) (pullback.snd _ _)
  intro P q h₁ h₂
  have hq : q = pullback.lift (q ≫ pullback.fst _ _) (q ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, pullback.condition]) :=
    pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd])
  rw [hq, lift_pullbackMap_assoc]
  rcases h₁ with ⟨x₀, hx⟩ | ⟨x, hx⟩
  · rw [prodApp_left _ _ _ (x₀ ≫ b) (by rw [hx, Category.assoc, coprod.inl_map, Category.assoc]),
      prodApp_left_assoc _ _ _ x₀ hx, coprod.inl_map, Category.assoc]
  rcases h₂ with ⟨y₀, hy⟩ | ⟨y, hy⟩
  · rw [prodApp_right _ _ _ (y₀ ≫ b) (by rw [hy, Category.assoc, coprod.inl_map, Category.assoc]),
      prodApp_right_assoc _ _ _ y₀ hy, coprod.inl_map, Category.assoc]
  have hxy : x ≫ (K'.smashPow i).p s = y ≫ (K'.smashPow j).p s := by
    have := q ≫= pullback.condition (f := splitStr ((K'.smashPow i).p s))
      (g := splitStr ((K'.smashPow j).p s))
    rw [← Category.assoc, hx, ← Category.assoc, hy, Category.assoc, Category.assoc, inr_splitStr,
      inr_splitStr] at this
    exact this
  rw [prodApp_inr_assoc _ _ _ x y hx hy hxy, coprod.inr_map,
    prodApp_inr _ _ _ (x ≫ (F.pow i).φ s) (y ≫ (F.pow j).φ s)
      (by rw [hx, Category.assoc, coprod.inr_map, Category.assoc])
      (by rw [hy, Category.assoc, coprod.inr_map, Category.assoc])
      (by rw [Category.assoc, BC.over, ← Category.assoc, hxy, Category.assoc, Category.assoc,
        BC.over]),
    BC.liftN_pow_assoc]
  congr 1
  apply prjN_ext
  intro k
  rw [liftN_prj, liftN_prj, BC.catCoord_pow]

/-- Coordinate reindexing (block symmetries and coordinate permutations) commutes with base change. -/
theorem BC.powRe_bc {m n : ℕ} (e : Fin (m + 1) → Fin (n + 1)) (s : SimplexCategory) :
    coprod.map b ((F.pow n).φ s) ≫ powRe K s e = powRe K' s e ≫ coprod.map b ((F.pow m).φ s) := by
  apply coprod.hom_ext
  · rw [coprod.inl_map_assoc, inl_powRe, inl_powRe_assoc, coprod.inl_map]
  · have e1 := inr_powRe (K := K) (s := s) e ((F.pow n).φ s)
    have e2 := inr_powRe_assoc (K := K') (s := s) e (𝟙 _) (coprod.map b ((F.pow m).φ s))
    rw [Category.id_comp] at e2
    rw [coprod.inr_map_assoc, e1, e2, coprod.inr_map, ← Category.assoc]
    congr 1
    apply prjN_ext
    intro k
    simp only [Category.assoc, reC_prj, BC.pow_prj, reC_prj_assoc, Category.id_comp]

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
