module

public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.FiberPower
public import Mathlib.Tactic.Lemma
public import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of split pointed simplicial objects and their smash powers

A base-change
structure between split simplicial objects over `b : B' ⟶ B` (complement maps forming pullback
squares over `b`, compatible with all simplicial operators) is inherited by represented smashes and
hence by all smash powers.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.AlgebraicPermutativeCategories

variable {C : Type u} [Category.{v} C] [HasPullbacks C] [FinitaryExtensive C]

section smashQ

variable {B B' X Y X' Y' : C} {pX : X ⟶ B} {pY : Y ⟶ B} {pX' : X' ⟶ B'} {pY' : Y' ⟶ B'}
  (b : B' ⟶ B) (φ : X' ⟶ X) (ψ : Y' ⟶ Y) (hφ : φ ≫ pX = pX' ≫ b) (hψ : ψ ≫ pY = pY' ≫ b)

include hφ in
lemma splitStr_bc : coprod.map b φ ≫ splitStr pX = splitStr pX' ≫ b := by
  apply coprod.hom_ext <;> simp [hφ]

include hφ hψ in
/-- The smash quotient commutes with base change. -/
lemma smashQ_bc :
    smashQ pX' pY' ≫ coprod.map b (pullback.map pX' pY' pX pY φ ψ b hφ.symm hψ.symm) =
      pullback.map (splitStr pX') (splitStr pY') (splitStr pX) (splitStr pY) (coprod.map b φ)
        (coprod.map b ψ) b (splitStr_bc b φ hφ).symm (splitStr_bc b ψ hψ).symm ≫ smashQ pX pY := by
  apply split_ext2 (pullback.fst (splitStr pX') (splitStr pY')) (pullback.snd _ _)
  intro P q h₁ h₂
  have hq : q = pullback.lift (q ≫ pullback.fst _ _) (q ≫ pullback.snd _ _)
      (by rw [Category.assoc, Category.assoc, pullback.condition]) :=
    pullback.hom_ext (by rw [pullback.lift_fst]) (by rw [pullback.lift_snd])
  rw [hq, lift_pullbackMap_assoc]
  rcases h₁ with ⟨x₀, hx⟩ | ⟨x, hx⟩
  · rw [lift_smashQ_of_left_assoc _ _ _ x₀ hx, coprod.inl_map,
      lift_smashQ_of_left _ _ _ (x₀ ≫ b) (by rw [hx, Category.assoc, coprod.inl_map,
        Category.assoc]), Category.assoc]
  rcases h₂ with ⟨y₀, hy⟩ | ⟨y, hy⟩
  · rw [lift_smashQ_of_right_assoc _ _ _ y₀ hy, coprod.inl_map,
      lift_smashQ_of_right _ _ _ (y₀ ≫ b) (by rw [hy, Category.assoc, coprod.inl_map,
        Category.assoc]), Category.assoc]
  rw [lift_smashQ_of_inr_assoc _ _ _ x y hx hy, coprod.inr_map,
    lift_smashQ_of_inr _ _ _ (x ≫ φ) (y ≫ ψ) (by rw [hx, Category.assoc, coprod.inr_map,
      Category.assoc]) (by rw [hy, Category.assoc, coprod.inr_map, Category.assoc]),
    ← Category.assoc, lift_pullbackMap]

variable {X₂ Y₂ X₂' Y₂' : C} {pX₂ : X₂ ⟶ B} {pY₂ : Y₂ ⟶ B} {pX₂' : X₂' ⟶ B'} {pY₂' : Y₂' ⟶ B'}
  (φ₂ : X₂' ⟶ X₂) (ψ₂ : Y₂' ⟶ Y₂) (hφ₂ : φ₂ ≫ pX₂ = pX₂' ≫ b) (hψ₂ : ψ₂ ≫ pY₂ = pY₂' ≫ b)
  {f' : SplitHom pX' pX₂'} {g' : SplitHom pY' pY₂'} {f : SplitHom pX pX₂} {g : SplitHom pY pY₂}

include hφ hψ hφ₂ hψ₂ in
/-- The smash of pointed maps commutes with base change. -/
lemma smashMap_bc (hf : f'.hom ≫ coprod.map b φ₂ = coprod.map b φ ≫ f.hom)
    (hg : g'.hom ≫ coprod.map b ψ₂ = coprod.map b ψ ≫ g.hom) :
    smashMap f' g' ≫ coprod.map b (pullback.map pX₂' pY₂' pX₂ pY₂ φ₂ ψ₂ b hφ₂.symm hψ₂.symm) =
      coprod.map b (pullback.map pX' pY' pX pY φ ψ b hφ.symm hψ.symm) ≫ smashMap f g := by
  apply coprod.hom_ext
  · rw [← Category.assoc, smashMap_inl, coprod.inl_map, coprod.inl_map_assoc, smashMap_inl]
  have e1 := inr_smashMap_pt f' g' (𝟙 _)
  have e2 := inr_smashMap_pt f g (pullback.map pX' pY' pX pY φ ψ b hφ.symm hψ.symm)
  simp only [Category.id_comp] at e1
  rw [← Category.assoc, e1, Category.assoc, smashQ_bc b φ₂ ψ₂ hφ₂ hψ₂, coprod.inr_map_assoc, e2,
    ← Category.assoc, lift_pullbackMap]
  congr 1
  apply pullback.hom_ext
  · simp only [pullback.lift_fst, Category.assoc, pbMap_fst_assoc]
    rw [hf, coprod.inr_map_assoc]
  · simp only [pullback.lift_snd, Category.assoc, pbMap_snd_assoc]
    rw [hg, coprod.inr_map_assoc]

end smashQ

namespace SplitSimplicial

variable {B B' : C}

/-- A base-change structure from `K'` over `B'` to `K` over `B` along `b`: complement maps which are
pullback squares over `b` and commute with all simplicial operators. -/
structure BC (K' : SplitSimplicial B') (K : SplitSimplicial B) (b : B' ⟶ B) where
  /-- The complement maps. -/
  φ : ∀ s, K'.obj' s ⟶ K.obj' s
  pb : ∀ s, IsPullback (φ s) (K'.p s) (K.p s) b
  natural : ∀ {r s : SimplexCategory} (α : r ⟶ s),
    (K'.map α).hom ≫ coprod.map b (φ r) = coprod.map b (φ s) ≫ (K.map α).hom

variable {K' L' : SplitSimplicial B'} {K L : SplitSimplicial B} {b : B' ⟶ B}

lemma BC.over (F : BC K' K b) (s : SimplexCategory) : F.φ s ≫ K.p s = K'.p s ≫ b := (F.pb s).w

/-- The degreewise base-change map of the whole simplicial object is a pullback square over `b`. -/
lemma BC.total_pb (F : BC K' K b) (s : SimplexCategory) :
    IsPullback (coprod.map b (F.φ s)) (splitStr (K'.p s)) (splitStr (K.p s)) b :=
  isPullback_coprod (IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩) (F.pb s)

/-- Base change is inherited by represented smashes. -/
noncomputable def BC.smash (F : BC K' K b) (G : BC L' L b) : BC (K'.smash L') (K.smash L) b where
  φ s := pullback.map _ _ _ _ (F.φ s) (G.φ s) b (F.over s).symm (G.over s).symm
  pb s := isPullback_pullbackMap (F.pb s) (G.pb s)
  natural {r s} α := smashMap_bc b (F.φ s) (G.φ s) (F.over s) (G.over s) (F.φ r) (G.φ r)
    (F.over r) (G.over r) (F.natural α) (G.natural α)

/-- Base change is inherited by all smash powers. -/
noncomputable def BC.pow (F : BC K' K b) : (n : ℕ) → BC (K'.smashPow n) (K.smashPow n) b
  | 0 => F
  | n + 1 => (BC.pow F n).smash F

/-- The base-change maps of smash powers act coordinatewise. -/
lemma BC.pow_prj (F : BC K' K b) (s : SimplexCategory) :
    ∀ (n : ℕ) (j : Fin (n + 1)), (F.pow n).φ s ≫ K.prj s n j = K'.prj s n j ≫ F.φ s
  | 0, j => by
    rw [Subsingleton.elim (α := Fin 1) j 0]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  | n + 1, j => by
    induction j using Fin.lastCases with
    | last =>
      rw [prj_last, prj_last]
      exact pbMap_snd _ _ _ _ _ _ b ((F.pow n).over s).symm (F.over s).symm
    | cast i =>
      rw [prj_castSucc, prj_castSucc]
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ K.prj s n i) (pbMap_fst _ _ _ _ _ _ b ((F.pow n).over s).symm (F.over s).symm)).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (F.pow_prj s n i)).trans
        (Category.assoc _ _ _).symm)

end SplitSimplicial

end StableAdams.AlgebraicPermutativeCategories
