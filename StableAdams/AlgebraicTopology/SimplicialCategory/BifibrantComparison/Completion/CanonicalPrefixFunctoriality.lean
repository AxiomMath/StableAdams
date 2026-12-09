module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ConstantCotensorPrefix
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strict functoriality of the canonical strong cotensor prefix

`ConstantCotensorPrefixCompletion.CotPre.canonMap` gives the maps of canonical prefixes along maps of
runs; here they are shown to be strictly functorial:

* `canonMap_id_c`: `canon` sends identity maps of runs to identities levelwise;
* `canonMap_comp_c`: `canon` sends composites to composites levelwise;
* the one-stage versions `pfMap_id`, `pfMap_comp`, `cMap_id_of`, `cMap_comp_of`.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.CanonFun

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.ConstantCotensorPrefixCompletion.CotPre
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix Pf toPf toPf_fst)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

section Stage

variable {A₀ A₁ U : M} {f : tens D A₀ K ⟶ A₁} {u : U ⟶ A₁}

lemma pfMap_id (hf : f ≫ 𝟙 A₁ = tensMap D (𝟙 A₀) K ≫ f) (hγ : 𝟙 U ≫ u = u ≫ 𝟙 A₁) :
    pfMap (𝟙 A₀) (𝟙 A₁) (𝟙 U) hf hγ = 𝟙 _ := by
  apply Pf_ext
  · rw [pfMap, toPf_fst, Category.comp_id, Category.id_comp]
  · rw [pfMap, tens_toPf_ev, Category.comp_id, StrongCotensorPrefixRefinement.Prefix.tensMap_id', Category.id_comp]

lemma cMap_id_of (γ : U ⟶ U) (hγ' : γ = 𝟙 U) (hf : f ≫ 𝟙 A₁ = tensMap D (𝟙 A₀) K ≫ f)
    (hγ : γ ≫ u = u ≫ 𝟙 A₁) : cMap (𝟙 A₀) (𝟙 A₁) γ hf hγ = 𝟙 _ := by
  subst hγ'
  rw [cMap, pfMap_id, CategoryTheory.Functor.map_id]

variable {A₀' A₁' U' A₀'' A₁'' U'' : M} {f' : tens D A₀' K ⟶ A₁'} {u' : U' ⟶ A₁'}
  {f'' : tens D A₀'' K ⟶ A₁''} {u'' : U'' ⟶ A₁''}
  (α₀ : A₀ ⟶ A₀') (α₁ : A₁ ⟶ A₁') (γ : U ⟶ U') (α₀' : A₀' ⟶ A₀'') (α₁' : A₁' ⟶ A₁'')
  (γ' : U' ⟶ U'')

lemma pfMap_comp (hf : f ≫ α₁ = tensMap D α₀ K ≫ f') (hγ : γ ≫ u' = u ≫ α₁)
    (hf' : f' ≫ α₁' = tensMap D α₀' K ≫ f'') (hγ' : γ' ≫ u'' = u' ≫ α₁')
    (hf'' : f ≫ (α₁ ≫ α₁') = tensMap D (α₀ ≫ α₀') K ≫ f'')
    (hγ'' : (γ ≫ γ') ≫ u'' = u ≫ (α₁ ≫ α₁')) :
    pfMap (α₀ ≫ α₀') (α₁ ≫ α₁') (γ ≫ γ') hf'' hγ'' =
      pfMap α₀ α₁ γ hf hγ ≫ pfMap α₀' α₁' γ' hf' hγ' := by
  apply Pf_ext
  · simp only [pfMap, toPf_fst, StrongCotensorPrefixRefinement.Prefix.toPf_fst_assoc, Category.assoc]
  · simp only [pfMap, StrongCotensorPrefixRefinement.Prefix.tensMap_comp', Category.assoc, tens_toPf_ev,
      tens_toPf_ev_assoc]

lemma cMap_comp_of (γ'' : U ⟶ U'') (he : γ'' = γ ≫ γ') (hf : f ≫ α₁ = tensMap D α₀ K ≫ f')
    (hγ : γ ≫ u' = u ≫ α₁) (hf' : f' ≫ α₁' = tensMap D α₀' K ≫ f'')
    (hγ' : γ' ≫ u'' = u' ≫ α₁') (hf'' : f ≫ (α₁ ≫ α₁') = tensMap D (α₀ ≫ α₀') K ≫ f'')
    (hγ'' : γ'' ≫ u'' = u ≫ (α₁ ≫ α₁')) :
    cMap (α₀ ≫ α₀') (α₁ ≫ α₁') γ'' hf'' hγ'' =
      cMap α₀ α₁ γ hf hγ ≫ cMap α₀' α₁' γ' hf' hγ' := by
  subst he
  rw [cMap, cMap, cMap, ← CategoryTheory.Functor.map_comp, pfMap_comp]

end Stage

/-- **The canonical prefix preserves identities.** -/
theorem canonMap_id_c {i : ℕ} (R : Run D K i) (l : ℕ) (h : l ≤ i) :
    (canonMap (Run.Hom.id R)).c l h = 𝟙 _ := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | zero =>
      change cMap (𝟙 _) (𝟙 _) ((canonMap (Run.Hom.id R.tail)).c 0 (Nat.zero_le _)) _ _ = 𝟙 _
      exact cMap_id_of _ (ih R.tail 0 (Nat.zero_le _)) _ _
    | succ l => exact ih R.tail l (Nat.le_of_succ_le_succ h)

/-- **The canonical prefix preserves composites.** -/
theorem canonMap_comp_c {i : ℕ} {R R' R'' : Run D K i} (φ : Run.Hom R R')
    (φ' : Run.Hom R' R'') (l : ℕ) (h : l ≤ i) :
    (canonMap (φ.comp φ')).c l h = (canonMap φ).c l h ≫ (canonMap φ').c l h := by
  induction i generalizing l with
  | zero => rfl
  | succ i ih =>
    cases l with
    | zero =>
      change cMap (φ.α 0 _ ≫ φ'.α 0 _) (φ.α 1 _ ≫ φ'.α 1 _)
          ((canonMap (φ.tail.comp φ'.tail)).c 0 (Nat.zero_le _)) _ _ =
        cMap (φ.α 0 _) (φ.α 1 _) ((canonMap φ.tail).c 0 (Nat.zero_le _)) _ _ ≫
          cMap (φ'.α 0 _) (φ'.α 1 _) ((canonMap φ'.tail).c 0 (Nat.zero_le _)) _ _
      exact cMap_comp_of _ _ _ _ _ _ _ (ih φ.tail φ'.tail 0 (Nat.zero_le _)) _ _ _ _ _ _
    | succ l => exact ih φ.tail φ'.tail l (Nat.le_of_succ_le_succ h)

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.CanonFun
