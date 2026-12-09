module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.MapIntoOmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Cofibre sequences and `W_Ω`

Let `i : P ⟶ E` be a level monomorphism, `T` a terminal (zero) spectrum and
`C = E ⊔_P T` with `j : E ⟶ C`, `c : T ⟶ C`. Together with `WOmega_of_cofiber`
(`j ∈ W_Ω ⇒ (P ⟶ T) ∈ W_Ω`):

* **`WOmega_cofiberMap_of_WOmega`**: `(P ⟶ T) ∈ W_Ω ⇒ j ∈ W_Ω`: `Map(j, Z)` is the pullback of the
  Kan fibration `Map(i, Z)` along the weak equivalence `Map(t, Z)` (right properness
  `isWeakEquivalence_of_isPullback_fibration`).

These are the cofibre-sequence rules of the stable homotopy theory, with no cofibrancy, connectivity
or semistability hypothesis.
-/

open CategoryTheory Limits Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

variable {P E T C : SymmetricSpectrum} {i : P ⟶ E} {t : P ⟶ T} {j : E ⟶ C} {c : T ⟶ C}

/-- **Gluing along a stably trivial subobject is a stable equivalence.** -/
theorem WOmega_cofiberMap_of_WOmega (hi : levelMono i) (h : IsPushout i t j c) (ht : WOmega t) :
    WOmega j := fun Z hZ hK hΩ => by
  have hpb := CofRed.isPullback_mapPre h Z
  have := CofRed.fibration_mapPre i hi Z hZ
  have htw : SSetW.IsWeakEquivalence ((MapG.map t.op).app Z).right := ht Z hZ hK hΩ
  show SSetW.IsWeakEquivalence ((MapG.map j.op).app Z).right
  exact PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration hpb htw

end

end StableAdams.ConnectiveComplexKTheory.SymStab
