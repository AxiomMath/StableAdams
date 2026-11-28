/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.LocalAcyclicityOfEffacement
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.DimensionInduction
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher killing holds

`higherKill_affine` proves `RDom.HigherKilling` (`rdom_higherKilling_holds`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.HigherKilling
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType.ConstCoh StableAdams.EtaleHomotopyType.AnalyticLocal
 StableAdams.EtaleHomotopyType.SheafCech
 StableAdams.EtaleHomotopyType.RDom

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **`RDom.HigherKilling` holds.** -/
theorem rdom_higherKilling_holds : RDom.HigherKilling :=
  fun p _ Z _ _ q c => higherKill_affine p Z q c

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
