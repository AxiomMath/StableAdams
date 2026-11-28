module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacementZeroSection
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.RetractionFibration
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid-subset matching helpers

`matchZero`: the retraction to `{0}` as a matching-index object; `reedyFib_of_matchMap`: Reedy fibrancy from Kan
matching maps.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Reedy
  StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

variable {n : ℕ}

/-- The retraction to `{0}` as an object of the matching index of `S ≠ {0}`. -/
def matchZero {S : RS n} (hS : S ≠ zeroRS n) : MatchObj (inverse : MorphismProperty (RS n)) S :=
  ⟨zeroRS n, retr (zeroRS_le n S), rfl, fun hid => hS (by cases hid; rfl)⟩

theorem reedyFib_of_matchMap (F : RS n ⥤ SSet.{u})
    (h : ∀ S, SSet.modelCategoryQuillen.J.rlp (matchMap (rsReedy n) F S)) :
    Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from F) := by
  intro V
  rw [← HomotopicalAlgebra.fibration_iff, SSet.modelCategoryQuillen.fibration_iff]
  have hT : ∀ W, IsTerminal ((⊤_ (RS n ⥤ SSet.{u})).obj W) := fun W =>
    IsTerminal.isTerminalObj ((evaluation (RS n) SSet.{u}).obj W) (⊤_ (RS n ⥤ SSet.{u})) terminalIsTerminal
  have hiso : IsIso (matchMap (rsReedy n) (⊤_ (RS n ⥤ SSet.{u})) V) :=
    KanLim.isIso_of_isTerminal (hT V) (isTerminalMatchF_of hT V) _
  rw [← KanLim.J_rlp_comp_iso_iff _ (pullback.snd _ _), relMatch_snd]
  exact h V

end StableAdams.ArithmeticFractureSquare.RigidReedyU
