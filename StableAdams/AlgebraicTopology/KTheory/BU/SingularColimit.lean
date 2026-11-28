module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import StableAdams.Topology.Grassmannian.DirectSum.SingularCommutativity
public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular stabilization sequence of the stable classifier `BU_st = ⋃_k G∞(k)`

* `singSInf k = Sing(sInf) : Sing G∞(k) ⟶ Sing G∞(k+1)`, the prepend-unit stabilization, and **`buDiag`**, the sequence
  `Sing G∞(0) → Sing G∞(1) → ⋯` (`Functor.ofSequence`, no rank relabelling);
* `stgSC k : C(G∞(k), BU_st)`, the stage inclusion, which is injective (`stgS_injective`, from
  `padS_injective`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial Topology

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- `Sing` of the prepend-unit stabilization. -/
abbrev singSInf (k : ℕ) : SG k ⟶ SG (k + 1) := TopCat.toSSet.map (TopCat.ofHom ⟨sInf, continuous_sInf⟩)

/-- **The stabilization sequence** `Sing G∞(0) → Sing G∞(1) → ⋯`. -/
abbrev buDiag : ℕ ⥤ SSet.{0} := Functor.ofSequence singSInf

/-- The stage inclusion `G∞(k) → BU_st`. -/
def stgSC (k : ℕ) : C(Ginf k, BUst) := ⟨stgS k, Union.continuous_stg _ k⟩

theorem stgS_injective (k : ℕ) : Function.Injective (stgS k) := fun _ _ h =>
  padS_injective k (congrArg Subtype.val h)

end StableAdams.ConnectiveComplexKTheory.KGeom
