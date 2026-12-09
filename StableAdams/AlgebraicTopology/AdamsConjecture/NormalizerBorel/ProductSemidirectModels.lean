module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.ExponentialPullback
import StableAdams.AlgebraicTopology.AdamsConjecture.SuspensionSmash.CellEquivariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bar–Borel product and semidirect models (core)

The Teichmüller character `teichDisc E : Gdisc q →* ℂˣ` on `Gdisc q`, the discrete `\overline{𝔽}_q^×`.
-/

open Set Topology MulOpposite
 StableAdams.ArithmeticFractureSquare.SuspensionSmash
 unitInterval

set_option linter.unusedSectionVars false

noncomputable section

universe u w

namespace StableAdams.ArithmeticFractureSquare.BarBorel

attribute [local instance] smashCoordAction

/-- The Teichmüller character on the discrete group `G_disc = \overline{𝔽}_q^×` (with `⊥`
topology), with values in the analytic `ℂˣ`. -/
def teichDisc {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) : Gdisc q →* ℂˣ := E.teich

theorem teichDisc_apply {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (a : Gdisc q) :
    teichDisc E a = E.teich a := rfl

end StableAdams.ArithmeticFractureSquare.BarBorel
