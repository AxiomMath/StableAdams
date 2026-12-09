module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.CategoryTheory.Monoidal.Closed.InternalHomTensor
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.CofibrantSource
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Unit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Factorization
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.InjectiveLevelModel.ModelStructure
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Detecting `W_Ω` between cofibrant spectra by `J`-fibrant objects; smashing with a cofibrant spectrum

* **`WOmega_iff_of_cof`**: for a map `f` between projectively cofibrant spectra, `f ∈ W_Ω` iff `Map(f, Z)`
  is weak for every `J`-fibrant (= level-Kan `Ω`) `Z`, with no injective fibrancy (injective
  replacement `injLevel_replacement`, `isOmegaSpectrum_iff_of_levelW`, and Ken Brown
  `weak_mapObj_of_levelW`).
* `IhomComp.phi_pre_right` (generic): naturality of `φ : [X, [A, Z]] ≅ [A ⊗ X, Z]` in `X`.
* `rlp_J_ihom_of_cof`: `[A, -]` preserves `J`-fibrant objects for cofibrant `A` (`whiskerLeft_llp_genJ` by adjunction).
* **`whiskerLeft_WOmega_of_cof`**: for cofibrant `A` and `g ∈ W_Ω` between cofibrant spectra,
  `A ◁ g ∈ W_Ω` (smashing with a cofibrant spectrum preserves stable equivalences between cofibrant
  spectra); `whiskerRight_WOmega_of_cof` by the braiding.
-/

open CategoryTheory MonoidalCategory Limits Opposite MorphismProperty MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

namespace IhomComp

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- Naturality of `phi` in `X` along `pre` (generic). -/
theorem phi_pre_right {X X' : C} (g : X' ⟶ X) (A Z : C) :
    (pre g).app ((ihom A).obj Z) ≫ phi A X' Z = phi A X Z ≫ (pre (A ◁ g)).app Z := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_pre_app, uncurry_phi, uncurry_phi,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    id_tensor_pre_app_comp_ev, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_naturality_middle_assoc]

end IhomComp

/-- **`W_Ω` between cofibrant spectra is detected by `J`-fibrant objects.** -/
theorem WOmega_iff_of_cof {A B : SymmetricSpectrum} (f : A ⟶ B) (hA : genI.rlp.llp (initial.to A))
    (hB : genI.rlp.llp (initial.to B)) :
    WOmega f ↔ ∀ Z : SymmetricSpectrum, J.rlp (terminal.from Z) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f Z).right := by
  constructor
  · intro hw Z hZ
    obtain ⟨hK, hΩ⟩ := (rlp_genJ_terminal_iff_omega Z).1 hZ
    obtain ⟨R, e, -, he, hR⟩ := StableAdams.SectionedFibrationClassification.SymSp.Inj.injLevel_replacement Z
    have hRi : IsInjectiveFibrant R := hR
    have hRK : IsLevelKan R := hRi.isLevelKan
    have hRΩ : IsOmegaSpectrum R := (isOmegaSpectrum_iff_of_levelW e he hK hRK).1 hΩ
    have sq := congrArg Under.Hom.right ((MapG.map f.op).naturality e)
    simp only [Under.comp_right] at sq
    have wB := weak_mapObj_of_levelW hB e hK hRK he
    have wA := weak_mapObj_of_levelW hA e hK hRK he
    have wf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre f R).right := hw R hRi hRK hRΩ
    have h2 := wB.comp wf
    erw [sq] at h2
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left wA h2
  · intro h Z _ hK hΩ
    exact h Z ((rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩)

/-- `[A, -]` preserves `J`-injective maps for cofibrant `A`. -/
theorem rlp_J_ihomMap_of_cof {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q) : J.rlp ((ihom A).map q) := fun _ _ j hj =>
  ((ihom.adjunction A).hasLiftingProperty_iff j q).1
    (whiskerLeft_llp_genJ hA j (MorphismProperty.le_llp_rlp _ _ hj) _ hq)

/-- `[A, Z]` is `J`-fibrant for cofibrant `A` and `J`-fibrant `Z`. -/
theorem rlp_J_ihom_of_cof {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {Z : SymmetricSpectrum} (hZ : J.rlp (terminal.from Z)) :
    J.rlp (terminal.from ((ihom A).obj Z)) := by
  haveI := (ihom.adjunction A).rightAdjoint_preservesLimits
  have hT : IsTerminal ((ihom A).obj (⊤_ SymmetricSpectrum)) :=
    terminalIsTerminal.isTerminalObj (ihom A) _
  have e : terminal.from ((ihom A).obj Z) =
      (ihom A).map (terminal.from Z) ≫ terminal.from ((ihom A).obj (⊤_ SymmetricSpectrum)) :=
    terminal.hom_ext _ _
  haveI : IsIso (terminal.from ((ihom A).obj (⊤_ SymmetricSpectrum))) :=
    isIso_of_isTerminal hT terminalIsTerminal _
  rw [e]
  exact J.rlp.comp_mem _ _ (rlp_J_ihomMap_of_cof hA _ hZ) (MorphismProperty.rlp_of_isIso _ _)

/-- Transport of weakness from the `mapPre` vocabulary to `ev₀ (pre g)`. -/
lemma weak_pre_of_mapPre {A B : SymmetricSpectrum} {g : A ⟶ B} {W : SymmetricSpectrum}
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre g W).right) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evSpectrum 0).map ((pre g).app W)).right := by
  have h' := weak_of_bifunctor_eq MapG_eq_mapR g W h
  rwa [mapR_map_app] at h'

/-- Transport of weakness from `ev₀ (pre g)` to the `mapPre` vocabulary. -/
lemma mapPre_weak_of_pre {A B : SymmetricSpectrum} {g : A ⟶ B} {W : SymmetricSpectrum}
    (h : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((evSpectrum 0).map ((pre g).app W)).right) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre g W).right := by
  rw [← mapR_map_app] at h
  exact weak_of_bifunctor_eq MapG_eq_mapR.symm g W h

open StableAdams.GammaSpaceHomotopyTheory.SSetW in
/-- **Smashing with a cofibrant spectrum preserves stable equivalences between cofibrant spectra.** -/
theorem whiskerLeft_WOmega_of_cof {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {X X' : SymmetricSpectrum} (g : X' ⟶ X) (hX' : genI.rlp.llp (initial.to X'))
    (hX : genI.rlp.llp (initial.to X)) (hg : WOmega g) : WOmega (A ◁ g) := by
  intro Z hZ hK hΩ
  have hZJ : J.rlp (terminal.from Z) := (rlp_genJ_terminal_iff_omega Z).2 ⟨hK, hΩ⟩
  have h1 := weak_pre_of_mapPre
    ((WOmega_iff_of_cof g hX' hX).1 hg ((ihom A).obj Z) (rlp_J_ihom_of_cof hA hZJ))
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
theorem whiskerRight_WOmega_of_cof {A : SymmetricSpectrum} (hA : genI.rlp.llp (initial.to A))
    {X X' : SymmetricSpectrum} (g : X' ⟶ X) (hX' : genI.rlp.llp (initial.to X'))
    (hX : genI.rlp.llp (initial.to X)) (hg : WOmega g) : WOmega (g ▷ A) := by
  have h := whiskerLeft_WOmega_of_cof hA g hX' hX hg
  have e : g ▷ A = (β_ X' A).hom ≫ (A ◁ g) ≫ (β_ X A).inv := by
    rw [← Category.assoc, ← BraidedCategory.braiding_naturality_left, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [e]
  exact WOmega.comp_mem _ _ (WOmega.of_iso _) (WOmega.comp_mem _ _ h (WOmega.of_iso (β_ X A).symm))

end StableAdams.ConnectiveComplexKTheory.SymStab
