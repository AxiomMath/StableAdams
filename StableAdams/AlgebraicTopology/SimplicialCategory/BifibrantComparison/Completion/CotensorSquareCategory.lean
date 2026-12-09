module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSquare
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The category of cotensor inputs

`cotensorInputCategory`: the cotensor inputs `CotensorInput D K` and their marked input maps form
a category. A map of cotensor inputs is determined by its components `αA`, `αB`, `αB'`
(`CotensorInput.Hom.ext''`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

lemma CotensorInput.Hom.ext'' {X Y : CotensorInput D K} {f g : X.Hom Y} (h1 : f.αA = g.αA)
    (h2 : f.αB = g.αB) (h3 : f.αB' = g.αB') : f = g := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := f
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- Cotensor inputs and marked input maps. -/
instance cotensorInputCategory : Category (CotensorInput D K) where
  Hom X Y := X.Hom Y
  id X := CotensorInput.Hom.id X
  comp f g := f.comp g
  id_comp f := CotensorInput.Hom.ext'' (by simp [CotensorInput.Hom.comp, CotensorInput.Hom.id])
    (by simp [CotensorInput.Hom.comp, CotensorInput.Hom.id])
    (by simp [CotensorInput.Hom.comp, CotensorInput.Hom.id])
  comp_id f := CotensorInput.Hom.ext'' (by simp [CotensorInput.Hom.comp, CotensorInput.Hom.id])
    (by simp [CotensorInput.Hom.comp, CotensorInput.Hom.id])
    (by simp [CotensorInput.Hom.comp, CotensorInput.Hom.id])
  assoc f g h := CotensorInput.Hom.ext'' (by simp [CotensorInput.Hom.comp])
    (by simp [CotensorInput.Hom.comp]) (by simp [CotensorInput.Hom.comp])

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl
