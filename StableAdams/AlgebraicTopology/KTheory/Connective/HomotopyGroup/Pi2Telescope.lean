module

public import StableAdams.AlgebraicTopology.KTheory.Connective.HomotopyGroup.Pi2SingularTelescope
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization counit on homotopy groups; the telescope basepoint in `T`

* **`counitMulEquiv`**: the realization counit `ε : |Sing Y| → Y`
  (`KanQuillen.isWeakHomotopyEquivalence_counit`) is an isomorphism on every `π_{n+1}` at every point;
* `telTopBase := ε(telBase)` (`telBase`, the realized telescope point of the rank-zero framed object).
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- **The counit `|Sing Y| → Y` is an isomorphism on homotopy groups.** -/
def counitMulEquiv (Y : TopCat.{0}) (n : ℕ) (x : SSet.toTop.obj (TopCat.toSSet.obj Y)) :
    HomotopyGroup (Fin (n + 1)) (SSet.toTop.obj (TopCat.toSSet.obj Y)) x ≃*
      HomotopyGroup (Fin (n + 1)) Y ((sSetTopAdj.counit.app Y).hom x) :=
  MulEquiv.ofBijective (basedHomotopyGroupHom (sSetTopAdj.counit.app Y).hom rfl) (by
    have h := (KanQuillen.isWeakHomotopyEquivalence_counit Y).2 n x
    exact h)

/-- The telescope basepoint in `T`. -/
def telTopBase : Tel := (sSetTopAdj.counit.app (TopCat.of Tel)).hom telBase

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
