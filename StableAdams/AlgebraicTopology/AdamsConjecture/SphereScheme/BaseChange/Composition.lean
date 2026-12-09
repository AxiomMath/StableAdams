module

public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.BaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Composites of changes of base
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' B'' : Scheme.{0}} (b : B' ⟶ B) (b' : B'' ⟶ B') (n : ℕ)

lemma bcA_comp : bcA (b' ≫ b) n = bcA b' n ≫ bcA b n := AffineSpace.map_comp _ _

lemma bcA_id : bcA (𝟙 B) n = 𝟙 _ := AffineSpace.map_id _

lemma bcU_comp : bcU (b' ≫ b) n = bcU b' n ≫ bcU b n := by
  rw [← cancel_mono (puncturedOpens B n).ι, bcU_ι, Category.assoc, bcU_ι, bcU_ι_assoc, bcA_comp]

lemma bcU_id : bcU (𝟙 B) n = 𝟙 _ := by
  rw [← cancel_mono (puncturedOpens B n).ι, bcU_ι, bcA_id, Category.comp_id, Category.id_comp]

lemma bcGL_comp : bcGL (b' ≫ b) n = bcGL b' n ≫ bcGL b n := by
  rw [← cancel_mono (glOpens B n).ι, bcGL_ι, Category.assoc, bcGL_ι, bcGL_ι_assoc]
  exact congrArg _ (AffineSpace.map_comp _ _)

lemma bcGL_id : bcGL (𝟙 B) n = 𝟙 _ := by
  rw [← cancel_mono (glOpens B n).ι, bcGL_ι, Category.id_comp]
  exact (congrArg _ (AffineSpace.map_id _)).trans (Category.comp_id _)

lemma bcTor_comp : bcTor (b' ≫ b) n = bcTor b' n ≫ bcTor b n := by
  rw [← cancel_mono (torOpens B n).ι, bcTor_ι, Category.assoc, bcTor_ι, bcTor_ι_assoc, bcA_comp]

lemma bcN_comp : bcN (b' ≫ b) n = bcN b' n ≫ bcN b n := by
  apply Sigma.hom_ext; intro σ
  rw [Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_map, bcTor_comp, Category.assoc]

section cone

variable {U V U' V' U'' V'' : Scheme.{0}} (gU : U' ⟶ U) (gV : V' ⟶ V) (gU' : U'' ⟶ U')
  (gV' : V'' ⟶ V') (s : SimplexCategory)

lemma coneBcApp_comp :
    coneBcApp (b' ≫ b) (gU' ≫ gU) (gV' ≫ gV) s = coneBcApp b' gU' gV' s ≫ coneBcApp b gU gV s := by
  apply coprod.hom_ext
  · simp [coneBcApp]
  apply coprod.hom_ext
  · simp [coneBcApp]
  · apply Sigma.hom_ext; intro a; simp [coneBcApp]

lemma coneBcApp_id : coneBcApp (𝟙 B) (𝟙 U) (𝟙 V) s = 𝟙 _ := by
  apply coprod.hom_ext
  · simp [coneBcApp]
  apply coprod.hom_ext
  · simp [coneBcApp]
  · apply Sigma.hom_ext; intro a; simp [coneBcApp]

end cone

lemma bcD_comp (s : SimplexCategory) : bcD (b' ≫ b) n s = bcD b' n s ≫ bcD b n s := by
  unfold bcD
  rw [bcA_comp, bcU_comp]
  exact coneBcApp_comp b b' _ _ _ _ s

lemma bcD_id (s : SimplexCategory) : bcD (𝟙 B) n s = 𝟙 _ := by
  unfold bcD
  rw [bcA_id, bcU_id]
  exact coneBcApp_id s

namespace SplitSimplicial

variable {C : Type*} [Category C] [HasPullbacks C] [FinitaryExtensive C] {B₀ B₁ B₂ : C}
  {K₀ : SplitSimplicial B₀} {K₁ : SplitSimplicial B₁} {K₂ : SplitSimplicial B₂} {c₁ : B₁ ⟶ B₀}
  {c₂ : B₂ ⟶ B₁}

/-- Base change of smash powers is compatible with composites of changes of base. -/
lemma BC.pow_comp (F : BC K₁ K₀ c₁) (F' : BC K₂ K₁ c₂) (G : BC K₂ K₀ (c₂ ≫ c₁))
    (hG : ∀ s, G.φ s = F'.φ s ≫ F.φ s) (s : SimplexCategory) :
    ∀ m, (G.pow m).φ s = (F'.pow m).φ s ≫ (F.pow m).φ s
  | 0 => hG s
  | m + 1 => by
    have ih := BC.pow_comp F F' G hG s m
    show pullback.map _ _ _ _ ((G.pow m).φ s) (G.φ s) (c₂ ≫ c₁) ((G.pow m).over s).symm
        (G.over s).symm =
      pullback.map _ _ _ _ ((F'.pow m).φ s) (F'.φ s) c₂ ((F'.pow m).over s).symm (F'.over s).symm ≫
        pullback.map _ _ _ _ ((F.pow m).φ s) (F.φ s) c₁ ((F.pow m).over s).symm (F.over s).symm
    rw [pullback.map_comp]
    simp only [ih, hG]

end SplitSimplicial

lemma bcSsplit_comp (s : SimplexCategory) :
    (bcSsplit (b' ≫ b)).φ s = (bcSsplit b').φ s ≫ (bcSsplit b).φ s := by
  change coprod.map _ _ = coprod.map _ _ ≫ coprod.map _ _
  rw [coprod.map_map, bcU_comp]
  congr 1
  apply Sigma.hom_ext; intro a
  simp only [Sigma.ι_map, Sigma.ι_map_assoc, Category.assoc]

/-- Composites of changes of base: the comparison
maps of `S^{m+1}` compose. -/
lemma bcSn_comp (m : ℕ) (s : SimplexCategory) :
    (bcSn (b' ≫ b) m).φ s = (bcSn b' m).φ s ≫ (bcSn b m).φ s :=
  SplitSimplicial.BC.pow_comp _ _ _ (bcSsplit_comp b b') s m

/-- The canonical map to `Spec ℤ`. -/
noncomputable abbrev toSpecZ (X : Scheme.{0}) : X ⟶ Spec (CommRingCat.of ℤ) :=
  specZIsTerminal.from X

end StableAdams.AlgebraicPermutativeCategories
