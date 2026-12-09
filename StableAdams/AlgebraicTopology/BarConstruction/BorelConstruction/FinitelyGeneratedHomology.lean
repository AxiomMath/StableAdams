module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.IntegralHomology
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.AlgebraicTopology.SerreClass.FinitelyGenerated.CellTrivialization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite integral homology of action bars

* `fgm_actionBar`: for a path-connected group `G` acting on `X`, if `B_sing G` and `Sing X` have finitely
  generated integral homology, so does the action bar `B(G, X)` (cell trivialization `barCellTriv` of
  `B(G, X) ⟶ B_sing G`, fibre `Sing X`).
-/

noncomputable section

open CategoryTheory Limits Simplicial MonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

namespace StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SequentialSpace G] [T2Space G]

/-- **Action bars of path-connected groups.** -/
theorem fgm_actionBar [PathConnectedSpace G] {X : Type} [TopologicalSpace X] (α : ContRightAction X G)
    (hact : Continuous fun p : X × G => α.act p.1 p.2)
    (hG : ∀ p, FGM ((singBar G).homology intCoeff p))
    (hX : ∀ q, FGM ((TopCat.toSSet.obj (TopCat.of X)).homology intCoeff q)) (n : ℕ) :
    FGM (α.actionCat.singNerve.homology intCoeff n) :=
  fgm_total_of_cellTriv (barCellTriv α hact) hG hX n

instance subsingleton_bot : Subsingleton (⊥ : Subgroup G) :=
  ⟨fun a b => Subtype.ext ((Subgroup.mem_bot.1 a.2).trans (Subgroup.mem_bot.1 b.2).symm)⟩

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] [SequentialSpace (G × H)]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [SequentialSpace (X × Y)]

end StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

