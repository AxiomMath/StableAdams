module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.LatchingObject
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Matching-map computations with the index universe decoupled from `SSet`

The `StableAdams.SectionedFibrationClassification.KanLim` lemmas take the Reedy index `R : Type u` and diagrams in `SSet.{u}` in the same
universe. Here `R : Type` and `SSet.{u}` are independent (the proofs are those of `KanLim`), as needed for diagrams on
`𝓕(𝐧) : Type` with values in `SSet.{u}`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.KanLimU

universe u

open StableAdams.GammaSpaceHomotopyTheory SSet.modelCategoryQuillen

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small
  Reedy.hasPullbacks_of_small

variable {R : Type} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] {r : ReedyStructure W₁ W₂ ℕ}

/-- Matching objects over an empty matching index are terminal. -/
noncomputable def isTerminalMatchF {x : R} [IsEmpty (MatchObj W₁ x)] (F : R ⥤ SSet.{u}) :
    IsTerminal (matchF r F x) :=
  IsTerminal.ofUniqueHom
    (fun Y => limit.lift _
      { pt := Y
        π := { app := fun a => isEmptyElim a, naturality := fun a => isEmptyElim a } })
    (fun _ _ => matching_hom_ext r _ le_rfl fun a => isEmptyElim a)

lemma J_rlp_relMatch_iff_of_isEmpty {x : R} [IsEmpty (MatchObj W₁ x)] {F G : R ⥤ SSet.{u}}
    (f : F ⟶ G) : J.rlp (relMatch r f x) ↔ J.rlp (f.app x) := by
  have : IsIso (matchFMap r f x) :=
    KanLim.isIso_of_isTerminal (isTerminalMatchF F) (isTerminalMatchF G) _
  rw [← KanLim.J_rlp_comp_iso_iff (relMatch r f x) (pullback.fst _ _), relMatch_fst]

end StableAdams.ArithmeticFractureSquare.RigidReedyU.KanLimU
