module

public import StableAdams.AlgebraicTopology.GammaSpace.Rectification.UniverseZero.Associative
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Grouplike special Γ-spaces have grouplike rectifications

For a special Γ-space `B` (`GammaSpace.{0}`, the universe of the rectification)
which is grouplike
(`SegalSpectrification.CoherentGamma.IsGrouplike`: the commutative monoid `π₀|B(𝟏)|` with multiplication
induced by the fold is a group), every vertex of the strict rectification `A_B = Ψ (XB B)` has a
right inverse in `π₀` (**`rInv_AB`**). The proof transports inverses along the zigzag
`B(𝟏) ← WB(𝟏) → A_B`, using that both maps are `π₀`-bijective, that the coherent fold of `WB`
is carried to `B(fold)` and to the strict multiplication, and the Segal bijection of `B`.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence

open StableAdams.GammaSpaceHomotopyTheory.AssociativeRectification StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.FreeE StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.PowerDiag StableAdams.GammaSpaceHomotopyTheory.PtSSet
 StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal StableAdams.GammaSpaceHomotopyTheory.MonadicBarRectification.Rect

variable (B : GammaSpace.{0}) (hB : B.IsSpecial)

/-- The basepoint vertex of `WB(𝟏)`. -/
abbrev ptW : (toSSet.obj ((WB B).A.obj.obj (P 1))) _⦋0⦌ :=
  (((WB B).A.obj.obj (P 1)).obj (op ⦋0⦌)).point

end StableAdams.GammaSpaceHomotopyTheory.TrivialBundleFiberwiseEquivalence
