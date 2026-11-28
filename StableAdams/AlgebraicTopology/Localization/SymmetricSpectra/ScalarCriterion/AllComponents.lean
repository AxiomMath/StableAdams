module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.LevelComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.CircleEvaluation
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# All components: `|Map_*(d_s, Z_n)|` is weak iff the uniform `s`-fold loop map on `Ω|Z_n|` is

This file treats every path
component of `|Map_*(C, Z_n)|`, including `π₀`, not only the homotopy groups at the basepoint.

* **`isWeakHomotopyEquivalence_reparamC`**: an endpoint-fixing reparametrization of loops is freely
  homotopic to the identity (straight-line parameter homotopy), hence a weak homotopy equivalence
  (`IsWeakHomotopyEquivalence.of_homotopic`);
* **`isWeakHomotopyEquivalence_polyLoop`**: for a level-Kan `Ω`-spectrum `Z`, the polygon evaluation loop
  `|Map_*(C_s, Z_n)| → Ω|Z_n|` is a weak homotopy equivalence, by two-out-of-three from
  `polyLoop ∘ |Map_*(a_s)| = reparam ∘ circLoop`, `A` weak and `circLoop` weak;
* **`dPoly_pre_weak_iff_mulLoop`**: `|Map_*(d_s, Z_n)|` is a weak homotopy equivalence (on all
  components, all degrees) iff the uniform `s`-fold loop map `mulLoopC s : Ω|Z_n| → Ω|Z_n|` is, by
  `polyLoop ∘ |Map_*(d_s)| = mulLoop_s ∘ circLoop` with the two outer maps weak.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial Topology unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.PolygonCircle

noncomputable section

/-- **Endpoint-fixing reparametrization of loops is a weak homotopy equivalence.** -/
theorem isWeakHomotopyEquivalence_reparamC {Y : Type} [TopologicalSpace Y] (y : Y) (f : C(I, I))
    (h0 : f 0 = 0) (h1 : f 1 = 1) : IsWeakHomotopyEquivalence (reparamC y f h0 h1) := by
  let F : C(I × Path y y, Path y y) :=
    ⟨fun p => p.2.reparam (fun t => paramLine f (p.1, t)) (by fun_prop) (paramLine_zero f h0 p.1)
      (paramLine_one f h1 p.1), by
      rw [← Path.continuous_uncurry_iff]
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
        ((paramLine f).continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
  have H : (reparamC y f h0 h1).Homotopic (ContinuousMap.id _) :=
    ⟨{ toContinuousMap := F
       map_zero_left := fun γ => by ext t; simp [F, reparamC, paramLine]
       map_one_left := fun γ => by ext t; simp [F, paramLine] }⟩
  exact IsWeakHomotopyEquivalence.of_homotopic H.symm IsWeakHomotopyEquivalence.id

/-- **The polygon evaluation loop is a weak homotopy equivalence** on the levels of a level-Kan
`Ω`-spectrum. -/
theorem isWeakHomotopyEquivalence_polyLoop (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum}
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    IsWeakHomotopyEquivalence (polyLoop s hs ((evSpectrum n).obj Z)) := by
  have : SSet.KanComplex ((evSpectrum n).obj Z).right := kanComplex_of_isLevelKan hK n
  have e : (polyLoop s hs ((evSpectrum n).obj Z)).comp (preC (aPoly s hs) _) =
      (reparamC _ (collapseI s) (collapseI_zero s) (collapseI_one s hs)).comp (circLoop _) :=
    ContinuousMap.ext fun z => polyLoop_pre_aPoly s hs _ z
  have hR := ((isWeakHomotopyEquivalence_reparamC (rbase ((evSpectrum n).obj Z)) (collapseI s)
    (collapseI_zero s) (collapseI_one s hs)).comp
    (isWeakHomotopyEquivalence_circLoop ((evSpectrum n).obj Z)))
  rw [← e] at hR
  exact IsWeakHomotopyEquivalence.of_comp_right (aPoly_pre_weak n s hs hK hΩ) hR

/-- **All components**: `|Map_*(d_s, Z_n)|` is a weak homotopy equivalence iff the uniform `s`-fold
loop map on `Ω|Z_n|` is. -/
theorem dPoly_pre_weak_iff_mulLoop (n s : ℕ) (hs : 0 < s) {Z : SymmetricSpectrum}
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    IsWeakHomotopyEquivalence (preC (dPoly s hs) ((evSpectrum n).obj Z)) ↔
      IsWeakHomotopyEquivalence (mulLoopC (rbase ((evSpectrum n).obj Z)) s) := by
  have : SSet.KanComplex ((evSpectrum n).obj Z).right := kanComplex_of_isLevelKan hK n
  have e : (polyLoop s hs ((evSpectrum n).obj Z)).comp (preC (dPoly s hs) _) =
      (mulLoopC _ s).comp (circLoop _) :=
    ContinuousMap.ext fun z => polyLoop_pre_dPoly s hs _ z
  rw [← IsWeakHomotopyEquivalence.comp_iff_left (isWeakHomotopyEquivalence_polyLoop n s hs hK hΩ), e,
    IsWeakHomotopyEquivalence.comp_iff_right (isWeakHomotopyEquivalence_circLoop _)]

end

end StableAdams.ConnectiveComplexKTheory.SymStab
