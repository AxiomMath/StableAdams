module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.CofibrantSource
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.StablePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.CofibrantDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-local: detection of `W_{J_p}` between cofibrant spectra and smashing with a cofibrant spectrum

* **`WJp_iff_of_cof`**: for a map between projectively cofibrant spectra, `f ∈ W_{J_p}` iff `Map(f, Z)` is
  weak for every `J_p`-fibrant `Z` (no injective fibrancy), using the injective replacement,
  `rlp_genJp_terminal_iff_of_levelW` and Ken Brown's lemma.
* `rlp_Jp_ihom_of_cof`: `[A, -]` preserves `J_p`-fibrant objects for cofibrant `A` (`whiskerLeft_llp_genJp`).
* **`whiskerLeft_WJp_of_cof`**, **`whiskerRight_WJp_of_cof`**: smashing with a cofibrant spectrum preserves
  `p`-local stable equivalences between cofibrant spectra.
-/

open CategoryTheory MonoidalCategory Limits Opposite MorphismProperty MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- **`W_{J_p}` between cofibrant spectra is detected by `J_p`-fibrant objects.** -/
theorem WJp_iff_of_cof (p : ℕ) {A B : SymmetricSpectrum} (f : A ⟶ B)
    (hA : genI.rlp.llp (initial.to A)) (hB : genI.rlp.llp (initial.to B)) :
    WJp p f ↔ ∀ Z : SymmetricSpectrum, (Jp p).rlp (terminal.from Z) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f Z).right := by
  constructor
  · intro hw Z hZ
    have hK : IsLevelKan Z := ((rlp_genJ_terminal_iff_omega Z).1 (rlp_J_of_rlp_Jp p hZ)).1
    obtain ⟨R, e, -, he, hR⟩ := StableAdams.SectionedFibrationClassification.SymSp.Inj.injLevel_replacement Z
    have hRi : IsInjectiveFibrant R := hR
    have hRK : IsLevelKan R := hRi.isLevelKan
    have hRp : (Jp p).rlp (terminal.from R) :=
      (rlp_genJp_terminal_iff_of_levelW p e he hK hRK).1 hZ
    have sq := congrArg Under.Hom.right ((MapG.map f.op).naturality e)
    simp only [Under.comp_right] at sq
    have wB := weak_mapObj_of_levelW hB e hK hRK he
    have wA := weak_mapObj_of_levelW hA e hK hRK he
    have wf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f R).right := hw R hRi hRp
    have h2 := wB.comp wf
    erw [sq] at h2
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left wA h2
  · intro h Z _ hZp
    exact h Z hZp

/-- `[A, -]` preserves `J_p`-injective maps for cofibrant `A`. -/
theorem rlp_Jp_ihomMap_of_cof (p : ℕ) {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : (Jp p).rlp q) : (Jp p).rlp ((ihom A).map q) :=
  fun _ _ j hj => ((ihom.adjunction A).hasLiftingProperty_iff j q).1
    (whiskerLeft_llp_genJp p hA j (MorphismProperty.le_llp_rlp _ _ hj) _ hq)

/-- `[A, Z]` is `J_p`-fibrant for cofibrant `A` and `J_p`-fibrant `Z`. -/
theorem rlp_Jp_ihom_of_cof (p : ℕ) {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {Z : SymmetricSpectrum} (hZ : (Jp p).rlp (terminal.from Z)) :
    (Jp p).rlp (terminal.from ((ihom A).obj Z)) := by
  haveI := (ihom.adjunction A).rightAdjoint_preservesLimits
  have hT : IsTerminal ((ihom A).obj (⊤_ SymmetricSpectrum)) :=
    terminalIsTerminal.isTerminalObj (ihom A) _
  have e : terminal.from ((ihom A).obj Z) =
      (ihom A).map (terminal.from Z) ≫ terminal.from ((ihom A).obj (⊤_ SymmetricSpectrum)) :=
    terminal.hom_ext _ _
  haveI : IsIso (terminal.from ((ihom A).obj (⊤_ SymmetricSpectrum))) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  rw [e]
  exact (Jp p).rlp.comp_mem _ _ (rlp_Jp_ihomMap_of_cof p hA _ hZ) (MorphismProperty.rlp_of_isIso _ _)

open StableAdams.GammaSpaceHomotopyTheory.SSetW in
/-- **Smashing with a cofibrant spectrum preserves `p`-local stable equivalences between cofibrant
spectra.** -/
theorem whiskerLeft_WJp_of_cof (p : ℕ) {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {X X' : SymmetricSpectrum} (g : X' ⟶ X) (hX' : genI.rlp.llp (initial.to X'))
    (hX : genI.rlp.llp (initial.to X)) (hg : WJp p g) : WJp p (A ◁ g) := by
  intro Z _ hZp
  have h1 := weak_pre_of_mapPre
    ((WJp_iff_of_cof p g hX' hX).1 hg ((ihom A).obj Z) (rlp_Jp_ihom_of_cof p hA hZp))
  have e := congrArg (fun φ => ((evSpectrum 0).map φ).right) (IhomComp.phi_pre_right g A Z)
  simp only [Functor.map_comp, Under.comp_right] at e
  haveI : IsIso ((evSpectrum 0).map (IhomComp.phi A X' Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (IhomComp.phi A X' Z))
  haveI : IsIso ((evSpectrum 0).map (IhomComp.phi A X Z)).right :=
    (CategoryTheory.Under.forget _).map_isIso ((evSpectrum 0).map (IhomComp.phi A X Z))
  have h2 := h1.comp (isWeakEquivalence_of_isIso ((evSpectrum 0).map (IhomComp.phi A X' Z)).right)
  rw [e] at h2
  exact mapPre_weak_of_pre (IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_of_isIso ((evSpectrum 0).map (IhomComp.phi A X Z)).right) h2)

/-- The right-hand version, by the braiding. -/
theorem whiskerRight_WJp_of_cof (p : ℕ) {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {X X' : SymmetricSpectrum} (g : X' ⟶ X) (hX' : genI.rlp.llp (initial.to X'))
    (hX : genI.rlp.llp (initial.to X)) (hg : WJp p g) : WJp p (g ▷ A) := by
  have h := whiskerLeft_WJp_of_cof p hA g hX' hX hg
  have e : CategoryTheory.Arrow.mk (g ▷ A) ≅ CategoryTheory.Arrow.mk (A ◁ g) :=
    CategoryTheory.Arrow.isoMk (β_ X' A) (β_ X A) (BraidedCategory.braiding_naturality_left g A).symm
  exact (MorphismProperty.arrow_mk_iso_iff (WJp p) e).2 h

end StableAdams.ConnectiveComplexKTheory.SymStab
