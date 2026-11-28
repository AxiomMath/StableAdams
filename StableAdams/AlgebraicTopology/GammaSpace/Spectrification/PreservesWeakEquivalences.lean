module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.PiZero.UnitHom
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `A ↦ G_A^s` and its unit on the coherent model

* `Lsp : SpecialGamma ⥤ SpecialGamma`, `A ↦ G_A^s` (special by `GAs_isSpecial`), and
  `etaSp : 𝟭 ⟶ Lsp`, the unit `u_A : A → G_A^s` (natural by `unitG_naturality`);
* `nt_Lsp_map`, `nt_etaSp`: their underlying natural transformations are those of `GAsMap` and
  `unitG`.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor

open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma StableAdams.GammaSpaceHomotopyTheory.ParametrizedSpectrification StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition

/-- `A ↦ G_A^s` on special Γ-spaces. -/
@[simps]
def Lsp : SpecialGamma.{u} ⥤ SpecialGamma.{u} where
  obj A := gasSp A.obj A.property
  map f := ObjectProperty.homMk (GAsMap f.hom)
  map_id A := ObjectProperty.hom_ext _ (GAsFunctor.map_id A.obj)
  map_comp f g := ObjectProperty.hom_ext _ (GAsFunctor.map_comp f.hom g.hom)

/-- The unit `u_A : A → G_A^s` as a natural transformation of endofunctors of `SpecialGamma`. -/
@[simps]
def etaSp : 𝟭 SpecialGamma.{u} ⟶ Lsp.{u} where
  app A := unitGSpec A.obj A.property
  naturality _ _ f :=ObjectProperty.hom_ext _ (unitG_naturality f.hom)

lemma nt_Lsp_map {A B : SpecialGamma.{u}} (f : A ⟶ B) : nt (Lsp.map f) = (GAsMap f.hom).hom := rfl

lemma nt_etaSp (A : SpecialGamma.{u}) : nt (etaSp.app A) = (unitG A.obj).hom := rfl

end StableAdams.GammaSpaceHomotopyTheory.GroupCompletionFunctor
