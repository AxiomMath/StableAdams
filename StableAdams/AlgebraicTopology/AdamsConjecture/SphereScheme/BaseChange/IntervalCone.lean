module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.IntervalCone
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Extensive.CoproductOfPullbacks
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base change of interval cones
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

variable {B B' U V U' V' : Scheme.{0}} {pU : U ⟶ B} {pV : V ⟶ B} {f : U ⟶ V}
  {pU' : U' ⟶ B'} {pV' : V' ⟶ B'} {f' : U' ⟶ V'} (b : B' ⟶ B) (gU : U' ⟶ U) (gV : V' ⟶ V)

/-- The degreewise base-change map of cones: `b` on the basepoint, `gV` on `V`, `gU` on every
mixed `U` summand. -/
noncomputable def coneBcApp (s : SimplexCategory) : coneObj B' U' V' s ⟶ coneObj B U V s :=
  coprod.map b (coprod.map gV (Limits.Sigma.map fun _ : Mixed s => gU))

variable {b gU gV}

/-- In each degree the base-change map of cones is a pullback square over `b`. -/
theorem coneBcApp_isPullback (hU : IsPullback gU pU' pU b) (hV : IsPullback gV pV' pV b)
    (s : SimplexCategory) :
    IsPullback (coneBcApp b gU gV s) (coneStrApp pU' pV' s) (coneStrApp pU pV s) b :=
  isPullback_coprod (IsPullback.of_vert_isIso ⟨by rw [Category.id_comp, Category.comp_id]⟩)
    (isPullback_coprod hV (isPullback_sigma fun _ => hU))

/-- The cone label maps are compatible with base change. -/
lemma coneLabelMap_coneBcApp (hU : gU ≫ pU = pU' ≫ b) (hf : f' ≫ gV = gU ≫ f) {r : SimplexCategory}
    (c : r ⟶ SimplexCategory.mk 1) :
    coneLabelMap pU' f' c ≫ coneBcApp b gU gV r = gU ≫ coneLabelMap pU f c := by
  classical
  unfold coneLabelMap coneBcApp
  split_ifs
  · rw [Category.assoc, coprod.inl_map, ← Category.assoc, ← hU, Category.assoc]
  · rw [Category.assoc, Category.assoc, coprod.inr_map, coprod.inl_map_assoc, ← Category.assoc,
      hf, Category.assoc]
  · rw [Category.assoc, Category.assoc, coprod.inr_map, coprod.inr_map_assoc, Sigma.ι_map_assoc]

/-- The base-change maps of cones commute with every simplicial operator. -/
theorem coneMap_coneBcApp (hU : gU ≫ pU = pU' ≫ b) (hf : f' ≫ gV = gU ≫ f) {r s : SimplexCategory}
    (α : r ⟶ s) :
    coneMap pU' f' α ≫ coneBcApp b gU gV r = coneBcApp b gU gV s ≫ coneMap pU f α := by
  apply coprod.hom_ext
  · rw [inl_coneMap_assoc, coneBcApp, coneBcApp, coprod.inl_map, coprod.inl_map_assoc,
      inl_coneMap]
  apply coprod.hom_ext
  · rw [inr_inl_coneMap_assoc, coneBcApp, coneBcApp, coprod.inr_map, coprod.inl_map_assoc,
      coprod.inr_map_assoc, coprod.inl_map_assoc, inr_inl_coneMap]
  · apply Sigma.hom_ext; intro a
    rw [ι_inr_inr_coneMap_assoc, coneLabelMap_coneBcApp hU hf, coneBcApp, coprod.inr_map_assoc,
      coprod.inr_map_assoc, Sigma.ι_map_assoc, ι_inr_inr_coneMap]

end StableAdams.AlgebraicPermutativeCategories
