module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.ProjectiveCornerMap

@[expose] public section

/-!
# `J`-injective objects

* `hc_iff_of_weak_right` (generic simplicial calculus): if the bottom map `b` of a square is a weak
  equivalence, the square is homotopy cartesian iff the top map `pa` is weak.
* `isLevelKan_terminal`: the terminal spectrum is level Kan.
* **`rlp_genJ_terminal_iff_simplicialOmega`**: `E ⟶ *` is `J`-injective iff `E` is level Kan and
  every simplicial adjoint structure map `adjStruct E n : E_n → Ωs E_{n+1} = Map_*(C, E_{n+1})` is a
  Kan–Quillen weak equivalence.

The comparison of the simplicial condition with the realized `IsOmegaSpectrum` (realized
adjoints `|E_n| → Ω|E_{n+1}|` of `U E`) for level-Kan `E` is not proved here; see `adjStruct_weak_iff_realAdjoint`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra MonoidalCategory

set_option linter.style.haveILetI false

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

section

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- If `b` is weak, a square is homotopy cartesian iff `pa` is weak. -/
theorem hc_iff_of_weak_right {A B D P : SSet.{0}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (hb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence b) :
    IsHomotopyCartesian sSetFact a b pa pb w ↔ StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence pa := by
  have hj : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibRepI sSetFact b) :=
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff _).1 inferInstance
  have hpF : SSet.modelCategoryQuillen.J.rlp (fibRepP sSetFact b) := by
    have := fibration_fibRepP sSetFact b
    rwa [SSet.modelCategoryQuillen.fibrations_eq] at this
  have hpW : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibRepP sSetFact b) :=
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_right hj (by rw [fibRep_fac]; exact hb)
  have hpI : SSet.modelCategoryQuillen.I.rlp (fibRepP sSetFact b) :=
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration _ hpF hpW
  have hfst : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pullback.fst a (fibRepP sSetFact b)) :=
    StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _
      (SSet.modelCategoryQuillen.I.rlp.of_isPullback (IsPullback.of_hasPullback a _).flip hpI)
  rw [sSetIsHomotopyCartesian_iff]
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (comparison sSetFact a b pa pb w) ↔ _
  have e : comparison sSetFact a b pa pb w ≫ pullback.fst a (fibRepP sSetFact b) = pa :=
    comparison_fst sSetFact a b pa pb w
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← e]
    exact h.comp hfst
  · refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hfst ?_
    rw [e]
    exact h

end

noncomputable def isTerminal_lev_terminal (n : ℕ) :
    IsTerminal ((evSpectrum n).obj (⊤_ SymmetricSpectrum)).right := by
  haveI := (freeSpectrumAdj n).rightAdjoint_preservesLimits
  haveI := Inj.plusAdj.rightAdjoint_preservesLimits
  exact IsTerminal.isTerminalObj (evSpectrum n ⋙ CategoryTheory.Under.forget (Δ[0] : SSet.{0}))
    (⊤_ SymmetricSpectrum) terminalIsTerminal

noncomputable def isTerminal_Ωs_lev_terminal (n : ℕ) :
    IsTerminal (Ωs.obj ((evSpectrum n).obj (⊤_ SymmetricSpectrum))).right := by
  haveI := (freeSpectrumAdj n).rightAdjoint_preservesLimits
  haveI := Inj.plusAdj.rightAdjoint_preservesLimits
  haveI := (ihom.adjunction PointedSSet.circle).rightAdjoint_preservesLimits
  exact IsTerminal.isTerminalObj
    (evSpectrum n ⋙ Ωs ⋙ CategoryTheory.Under.forget (Δ[0] : SSet.{0}))
    (⊤_ SymmetricSpectrum) terminalIsTerminal

/-- The terminal spectrum is level Kan. -/
lemma isLevelKan_terminal : IsLevelKan (⊤_ SymmetricSpectrum) := by
  intro n
  have e : terminal.from (⊤_ SymmetricSpectrum) = 𝟙 _ := terminal.hom_ext _ _
  rw [e]
  exact SSet.modelCategoryQuillen.J.rlp_of_isIso _

/-- **`J`-injective objects**: `E ⟶ *` lifts against `J` iff `E` is level Kan and every simplicial
adjoint structure map `E_n → Map_*(C, E_{n+1})` is a Kan–Quillen weak equivalence. -/
theorem rlp_genJ_terminal_iff_simplicialOmega (E : SymmetricSpectrum) :
    J.rlp (terminal.from E) ↔
      IsLevelKan E ∧ ∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (adjStruct E n).right := by
  rw [rlp_genJ_iff_hc_of_levelKan _ isLevelKan_terminal]
  refine and_congr Iff.rfl (forall_congr' fun n => ?_)
  haveI : IsIso (adjStruct (⊤_ SymmetricSpectrum) n).right :=
    isIso_of_isTerminal (isTerminal_lev_terminal n) (isTerminal_Ωs_lev_terminal (n + 1)) _
  exact hc_iff_of_weak_right _ _ _ _ _ (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)

end StableAdams.SectionedFibrationClassification.SymStab
