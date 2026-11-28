module

public import StableAdams.Topology.Category.CGWH.Smash.Iterated.Flattening
public import Mathlib.Topology.CWComplex.Classical.Basic
import StableAdams.Topology.CWComplex.Classical.CollapseQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Iterated smash products of Hausdorff CW complexes

`STree.AllCW T` says that every leaf of the parenthesization `T` is a Hausdorff CW complex pointed
by a `0`-cell. Then every leaf is compactly generated (`STree.allCG_of_allCW`).
-/

open Topology Set

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash STree

/-! ### Hausdorff CW complexes pointed by `0`-cells -/

/-- Every leaf is a Hausdorff CW complex (structure on `univ`) pointed by a `0`-cell. -/
def STree.AllCW : STree.{u} → Prop
  | .leaf P => T2Space P.X ∧ ∃ _ : Topology.CWComplex (univ : Set P.X),
      ∃ c : Topology.RelCWComplex.cell (univ : Set P.X) 0,
        Topology.RelCWComplex.closedCell 0 c = {P.pt}
  | .node l r => AllCW l ∧ AllCW r

/-- Hausdorff CW complexes are compactly generated. -/
theorem STree.allCG_of_allCW : ∀ T : STree.{u}, T.AllCW → T.AllCG
  | .leaf P, ⟨_, C, _⟩ => by
    have : UCompactlyGeneratedSpace.{u} (univ : Set P.X) :=
      DegreewiseHammockComparison.CWCollapse.uCompactlyGeneratedSpace_complex (C := (univ : Set P.X))
    exact uCompactlyGeneratedSpace_of_coinduced (X := (univ : Set P.X))
      (Homeomorph.Set.univ P.X).continuous (Homeomorph.Set.univ P.X).isQuotientMap.eq_coinduced
  | .node l r, ⟨hl, hr⟩ => ⟨allCG_of_allCW l hl, allCG_of_allCW r hr⟩

end StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh
