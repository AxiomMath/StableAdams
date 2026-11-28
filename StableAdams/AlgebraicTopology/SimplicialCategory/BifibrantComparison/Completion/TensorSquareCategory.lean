module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.ParameterSquare
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The category of tensor inputs

`tensorInputCategory`: the tensor inputs `TensorInput D K` (a trivial cofibration `i : A ⟶ A'` of
bifibrant objects and a map `f : A ⊗ K ⟶ B` to a bifibrant object) form a category whose arrows
are the maps of inputs `TensorInput.Hom`: weak maps of the three objects commuting with `i` and
`f`. A map of inputs is determined by its three components (`TensorInput.Hom.ext''`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  {D : SimplicialModelData M} {K : SSet.{v}}

/-! ### The input category -/

lemma TensorInput.Hom.ext'' {X Y : TensorInput D K} {f g : X.Hom Y} (h1 : f.αA = g.αA)
    (h2 : f.αA' = g.αA') (h3 : f.αB = g.αB) : f = g := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := f
  obtain ⟨_, _, _, _, _, _, _, _⟩ := g
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

/-- Tensor inputs and marked input maps. -/
instance tensorInputCategory : Category (TensorInput D K) where
  Hom X Y := X.Hom Y
  id X := TensorInput.Hom.id X
  comp f g := f.comp g
  id_comp f := TensorInput.Hom.ext'' (by simp [TensorInput.Hom.comp, TensorInput.Hom.id])
    (by simp [TensorInput.Hom.comp, TensorInput.Hom.id])
    (by simp [TensorInput.Hom.comp, TensorInput.Hom.id])
  comp_id f := TensorInput.Hom.ext'' (by simp [TensorInput.Hom.comp, TensorInput.Hom.id])
    (by simp [TensorInput.Hom.comp, TensorInput.Hom.id])
    (by simp [TensorInput.Hom.comp, TensorInput.Hom.id])
  assoc f g h := TensorInput.Hom.ext'' (by simp [TensorInput.Hom.comp])
    (by simp [TensorInput.Hom.comp]) (by simp [TensorInput.Hom.comp])

end StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.Compl
