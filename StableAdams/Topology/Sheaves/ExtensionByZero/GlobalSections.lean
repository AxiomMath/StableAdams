/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.ExtensionByZero.OpenClosedSequence
import Mathlib.Algebra.Category.Grp.EpiMono
import StableAdams.Topology.Sheaves.DirectImage.InverseImageStalk
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The unit `F ⟶ i_* i^* F` on stalks

For `i : Z ⟶ Y` and a sheaf `F` of abelian groups on `Y`, the unit `F ⟶ i_* i^* F` (`cUnit`) is injective on
the stalk at every point `i x` (`stalk_cUnit_injective`).
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {Z Y : TopCat.{0}} (i : Z ⟶ Y) (F : OSh Y)

/-- **The unit is injective on the stalks at the points of `Z`.** -/
theorem stalk_cUnit_injective (x : Z) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).map (cUnit i F).hom) := by
  let s := (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).map (cUnit i F).hom
  let sp : (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} (i x)).obj ((oPush i).obj ((oPull i).obj F)).obj ⟶
      TopCat.Presheaf.stalk ((oPull i).obj F).obj x :=
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{0} i ((oPull i).obj F).obj x
  have hiso : IsIso (s ≫ sp) := isIso_uStalkTop i F x
  have : Mono s := mono_of_mono s sp
  exact (AddCommGrpCat.mono_iff_injective s).1 this

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
