module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantDegreeMapLocal
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.LevelEquivalence
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.CircleEvaluation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The scalar comparison on the levels of a level-Kan `Ω`-spectrum, without hypotheses

* `mapG_op_quiver`, **`weak_mapG_of_mapPre`**: a generic morphism-level identification. Weakness of
  `Map(f, Z) = mapPre f Z` transfers to the `MapG` form whose opposite morphism is built from the
  category's own quiver (the form of the enriched free adjunction `mapPre_freeMap_weak_iff`). It is
  proved once for arbitrary `f : A ⟶ B` by rewriting with the generic equation `mapG_op_quiver`, so
  no free-spectrum object is ever unfolded.
* **`aPoly_pre_weak`**: for a level-Kan `Ω`-spectrum `Z`, the realized precomposition
  `|Map_*(a_s, Z_n)|` is a weak homotopy equivalence (`aComparison_weak`, the generic transfer,
  and the enriched free adjunction).
* **`dPoly_pre_eq_aPoly_pre_pow_level`**: on every `π_{k+1}(|Map_*(C, Z_n)|)`,
  `|Map_*(d_s, Z_n)|_* a = |Map_*(a_s, Z_n)|_* (a ^ s)`, with no weakness hypothesis on `A`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

/-- The opposite of a morphism of symmetric spectra, built from the reflexive-quiver instance or from
the category's own quiver, has the same image under `MapG`. -/
theorem mapG_op_quiver {A B : SymmetricSpectrum} (f : A ⟶ B) :
    MapG.map (@Quiver.Hom.op SymmetricSpectrum (@ReflQuiver.toQuiver _ catToReflQuiver) A B f) =
      MapG.map (@Quiver.Hom.op SymmetricSpectrum CategoryStruct.toQuiver A B f) :=
  rfl

/-- **Generic transfer** from `Map(f, Z)` to the category-quiver `MapG` form. -/
theorem weak_mapG_of_mapPre {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum)
    (h : SSetW.IsWeakEquivalence (mapPre f Z).right) :
    SSetW.IsWeakEquivalence
      ((MapG.map (@Quiver.Hom.op SymmetricSpectrum CategoryStruct.toQuiver A B f)).app Z).right := by
  have h' : SSetW.IsWeakEquivalence
      ((MapG.map (@Quiver.Hom.op SymmetricSpectrum (@ReflQuiver.toQuiver _ catToReflQuiver) A B f)).app
        Z).right := h
  rw [mapG_op_quiver] at h'
  exact h'

/-- **`|Map_*(a_s, Z_n)|` is a weak homotopy equivalence** for a level-Kan `Ω`-spectrum `Z`. -/
theorem aPoly_pre_weak (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) :
    IsWeakHomotopyEquivalence (preC (aPoly s hs) ((evSpectrum n).obj Z)) :=
  (mapPre_freeMap_weak_iff (aPoly s hs) Z n).1
    (weak_mapG_of_mapPre ((freeSpectrum n).map (aPoly s hs)) Z (aComparison_weak n s hs hK hΩ))

/-- **`A_*⁻¹ D_* = (·)^s`** on every `π_{k+1}(|Map_*(C, Z_n)|)`, for a level-Kan `Ω`-spectrum `Z`. -/
theorem dPoly_pre_eq_aPoly_pre_pow_level (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum}
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) (k : ℕ)
    (a : HomotopyGroup (Fin (k + 1))
      |((ihom PointedSSet.circle).obj ((evSpectrum n).obj Z)).right| (rbase _)) :
    hgMap (preC (dPoly s hs) _) (preC_base _ _) a =
      hgMap (preC (aPoly s hs) _) (preC_base _ _) (a ^ s) := by
  have : SSet.KanComplex ((evSpectrum n).obj Z).right := kanComplex_of_isLevelKan hK n
  exact dPoly_pre_eq_aPoly_pre_pow s hs _ (aPoly_pre_weak n s hs hK hΩ) k a

end

end StableAdams.ConnectiveComplexKTheory.SymStab
