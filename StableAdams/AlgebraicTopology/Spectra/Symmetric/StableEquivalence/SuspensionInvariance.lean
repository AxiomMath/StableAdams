module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.PathFibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.LevelKanTarget
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whiskering by `F₀K` and admissible test objects

* `weak_whiskerLeft_iff`: `Map(A ◁ g, Z)` is a weak equivalence iff `Map(g, [A, Z])` is (the
  internal-hom adjunction).
* `cot_valid`: for based `K` and an injective-fibrant level-Kan `Ω`-spectrum `Z`, the internal hom
  `[F₀K, Z]` is again injective-fibrant, level-Kan and an `Ω`-spectrum.
-/

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymSp.Inj
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.CotPath
open StableAdams.GammaSpaceHomotopyTheory.SSetW

noncomputable section

/-- `Map(A ◁ g, Z)` is weak iff `Map(g, [A, Z])` is (the internal-hom adjunction). -/
theorem weak_whiskerLeft_iff (A : SymmetricSpectrum) {X X' : SymmetricSpectrum} (g : X' ⟶ X)
    (Z : SymmetricSpectrum) :
    IsWeakEquivalence (mapPre (A ◁ g) Z).right ↔ IsWeakEquivalence (mapPre g ((ihom A).obj Z)).right := by
  have e := congrArg (fun φ => ((evSpectrum 0).map φ).right) (IhomComp.phi_pre_right g A Z)
  simp only [Functor.map_comp, Under.comp_right] at e
  haveI : IsIso ((evSpectrum 0).map (IhomComp.phi A X' Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (IhomComp.phi A X' Z))
  haveI : IsIso ((evSpectrum 0).map (IhomComp.phi A X Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (IhomComp.phi A X Z))
  constructor
  · intro h
    have h1 := weak_pre_of_mapPre h
    refine mapPre_weak_of_pre ?_
    have h2 := (isWeakEquivalence_of_isIso ((evSpectrum 0).map (IhomComp.phi A X Z)).right).comp h1
    rw [← e] at h2
    exact IsWeakEquivalence.of_comp_left
      (isWeakEquivalence_of_isIso ((evSpectrum 0).map (IhomComp.phi A X' Z)).right) h2
  · intro h
    have h1 := weak_pre_of_mapPre h
    have h2 := h1.comp (isWeakEquivalence_of_isIso ((evSpectrum 0).map (IhomComp.phi A X' Z)).right)
    rw [e] at h2
    exact mapPre_weak_of_pre (IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso ((evSpectrum 0).map (IhomComp.phi A X Z)).right) h2)

/-- `[F₀K, Z]` of an admissible test object is admissible. -/
theorem cot_valid (K : PointedSSet.{0}) {Z : SymmetricSpectrum} (hZ : IsInjectiveFibrant Z)
    (hK : IsLevelKan Z) (hΩ : IsOmegaSpectrum Z) :
    IsInjectiveFibrant ((ihom ((freeSpectrum 0).obj K)).obj Z) ∧
      IsLevelKan ((ihom ((freeSpectrum 0).obj K)).obj Z) ∧
      IsOmegaSpectrum ((ihom ((freeSpectrum 0).obj K)).obj Z) := by
  have hI : IsInjectiveFibrant ((ihom ((freeSpectrum 0).obj K)).obj Z) := cot_isInjectiveFibrant K hZ
  have hJ := rlp_J_ihom_of_cof (free_cof_initial 0 K) ((rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩)
  exact ⟨hI, hI.isLevelKan, ((rlp_genJ_terminal_iff_omega _).1 hJ).2⟩

end

end StableAdams.ConnectiveComplexKTheory.SymStab
