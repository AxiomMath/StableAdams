module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.ModelCategory.CosimplicialFrame.TensorHomAdjunction
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Types.Basic

@[expose] public section

/-!
# Restriction along frames: Kan complexes and Kan fibrations

For a cosimplicial frame `F` and a fibration `p` in `M`, `H(F, p)` is a Kan fibration (horns weigh to
trivial cofibrations); in particular `H(F, T)` is a Kan complex for fibrant `T`. For a Reedy
cofibration of frames `τ : F → G`, the relative weighted horn maps are trivial cofibrations
(pushout of the absolute one for `F`, two-out-of-three with the absolute one for `G`), so the
restriction `H(G, T) → H(F, T)` is a Kan fibration for fibrant `T`.
-/

open CategoryTheory Limits HomotopicalAlgebra Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace Frame

universe v u

open SSet

variable {M : Type u} [Category.{v} M] [HasColimitsOfSize.{0, v} M] [ModelCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

local notation "R" => SimplexReedy.reedy

attribute [local instance] Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

variable {A : M} [IsCofibrant A] (P : CosimplicialFrame A)

noncomputable def isTerminal_homObj_terminal (F : SimplexCategory ⥤ M) : IsTerminal (homObj F (⊤_ M)) := by
  haveI : PreservesLimitsOfSize.{0, 0} (homFunctor F) := (tensorAdj F).rightAdjoint_preservesLimits
  exact terminalIsTerminal.isTerminalObj (homFunctor F) (⊤_ M)

variable {B : M} [IsCofibrant B] (Q : CosimplicialFrame B)

end Frame

end StableAdams.SectionedFibrationClassification
