module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Basic
public import StableAdams.AlgebraicTopology.SimplicialObject.SplitPointed.SmashPower.ConcatenationNaturality
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `z : D^1 ⟶ S`, its smash powers `E^n ⟶ S^n`, and multiplicativity
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.AlgebraicPermutativeCategories

lemma coneHomApp_coneStrApp {B U V U' V' : Scheme.{u}} {pU : U ⟶ B} {pV : V ⟶ B}
    {pU' : U' ⟶ B} {pV' : V' ⟶ B} (g : U ⟶ U') (h : V ⟶ V') (hg : g ≫ pU' = pU)
    (hh : h ≫ pV' = pV) (s : SimplexCategory) :
    coneHomApp g h s ≫ coneStrApp pU' pV' s = coneStrApp pU pV s := by
  apply coprod.hom_ext
  · rw [coneHomApp, coprod.inl_desc_assoc, coneStrApp, coneStrApp, coprod.inl_desc,
      coprod.inl_desc]
  apply coprod.hom_ext
  · rw [coneHomApp, coprod.inr_desc_assoc, coprod.inl_desc_assoc, coneStrApp, coneStrApp,
      Category.assoc, Category.assoc, coprod.inr_desc, coprod.inl_desc, coprod.inr_desc,
      coprod.inl_desc, hh]
  refine Sigma.hom_ext _ _ fun a => ?_
  rw [coneHomApp, coprod.inr_desc_assoc, coprod.inr_desc_assoc, Sigma.ι_desc_assoc, coneStrApp,
    coneStrApp, Category.assoc, Category.assoc, Category.assoc, coprod.inr_desc, coprod.inr_desc,
    Sigma.ι_desc, coprod.inr_desc, coprod.inr_desc, Sigma.ι_desc, hg]

variable (B : Scheme.{0})

/-- `z : D^1 ⟶ S` as a morphism of split simplicial `B`-schemes. -/
noncomputable def zHom : SplitSimplicial.Hom (sphereSplitD B 1) (sphereSplitS B) where
  app s :=
    { hom := coneHomApp (𝟙 (AffU B 1)) (AffA B 1 ↘ B) s
      base := coprod.inl_desc _ _
      comm := coneHomApp_coneStrApp _ _ (Category.id_comp _) (Category.comp_id _) s }
  naturality α := (sphereZ B).naturality α.op

lemma zHom_toSimplicial : (zHom B).toSimplicial = sphereZ B := rfl

/-- The represented smash powers `z^{∧(n+1)} : E^{n+1} ⟶ S^{n+1}`. -/
noncomputable def zPow (n : ℕ) :
    SplitSimplicial.Hom ((sphereSplitD B 1).smashPow n) ((sphereSplitS B).smashPow n) :=
  SplitSimplicial.smashPowHom (zHom B) n

end StableAdams.AlgebraicPermutativeCategories
