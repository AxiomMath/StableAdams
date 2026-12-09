module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Adjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rectification.CounitHomotopyEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak units and counits of ordinary comma rectification

`L_B` and `R_B` are relative functors between `(sSet/N B, W_L)` and strict diagrams with objectwise weak maps;
the actual unit lies in `W_L` and the actual counit is objectwise weak. An ordinary functorial objectwise Kan
replacement `Y → Y^f` (one exists: the functorial anodyne/fibration factorization of `X → ∗`) gives
`R_B Y → R_B Y^f` in `W_L` with target a left fibration, and `E → R_B (L_B E)^f` in `W_L`.
-/

open CategoryTheory Limits Simplicial MorphismProperty HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve StableAdams.GammaSpaceHomotopyTheory

variable {B : Type u} [SmallCategory B]

/-- The counit is objectwise weak. -/
lemma counit_weak (Y : B ⥤ SSet.{u}) (b : B) : SSetW.IsWeakEquivalence ((adj.counit.app Y).app b) :=
  ((relative_nerve_rectification_counit_contraction Y).2.1 b).choose_spec.2.2

/-! ### An ordinary functorial objectwise Kan replacement -/

end CommaRect

end StableAdams.SectionedFibrationClassification
