module

public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.ArbitraryTarget
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.FiberDetection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.Whitehead
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level trivial fibrations, projectivity of `J`-cofibrations and the `J`-factorization

* `hc_of_weak_left_right`: a strict square of simplicial sets with both vertical legs weak is
  homotopy cartesian (right properness).
* `rlp_genJ_of_levelT`: level trivial fibrations are `J`-injective (general-target
  `rlp_genJ_iff_hc`, with `Ωs` of a level trivial fibration trivial by `Ωs_map_rlp_I`).
* `llp_rlp_genJ_le_llp_rlp_genI`: every `J`-cofibration is a projective cofibration.
* `exists_J_factorization`: every map factors (functorial small object argument for `J`) as a
  projective `J`-cofibration in `W_Ω` followed by a `J`-injective map.

* `WOmega.of_iso`.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

/-- Isomorphisms lie in `W_Ω`. -/
theorem WOmega.of_iso {X Y : SymmetricSpectrum} (e : X ≅ Y) : WOmega e.hom :=
  levelW_le_WOmega _ (levelW_iso e)

/-! ### Level trivial fibrations are `J`-injective; `J`-cofibrations are projective -/

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory in
/-- A strict square with both vertical legs weak is homotopy cartesian. -/
theorem hc_of_weak_left_right {A B D P : SSet.{0}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (ha : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a)
    (hpb : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence pb) :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact a b pa pb w := by
  have hj : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.fibRepI StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact b) :=
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff _).1 inferInstance
  have hsnd : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (pullback.snd a (StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.fibRepP StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact b)) :=
    StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration (IsPullback.of_hasPullback _ _) ha
  rw [StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetIsHomotopyCartesian_iff]
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.comparison StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact a b pa pb w)
  have e : StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.comparison StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact a b pa pb w ≫
      pullback.snd a (StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.fibRepP StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact b) =
      pb ≫ StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.fibRepI StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact b :=
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.comparison_snd StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact a b pa pb w
  refine StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hsnd ?_
  rw [e]
  exact hpb.comp hj

/-- **Level trivial fibrations are `J`-injective.** -/
theorem rlp_genJ_of_levelT {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : levelT q) : J.rlp q := by
  have hF : levelF q := fun n => StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_rlp_J _ (hq n)
  refine (rlp_genJ_iff_hc q).2 ⟨hF, fun n => ?_⟩
  have hfib : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (terminal.from
      (pullback ((evSpectrum (n + 1)).obj B).hom ((evSpectrum (n + 1)).map q).right)) := by
    have h1 : SSet.modelCategoryQuillen.I.rlp
        (pullback.fst ((evSpectrum (n + 1)).obj B).hom ((evSpectrum (n + 1)).map q).right) :=
      SSet.modelCategoryQuillen.I.rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip (hq (n + 1))
    have h2 : terminal.from (pullback ((evSpectrum (n + 1)).obj B).hom
        ((evSpectrum (n + 1)).map q).right) = pullback.fst _ _ ≫ terminal.from _ :=
      terminal.hom_ext _ _
    rw [h2]
    haveI : IsIso (terminal.from (Δ[0] : SSet.{0})) :=
      isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀ terminalIsTerminal _
    exact (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ h1).comp
      (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)
  have hΩ := Ωs_map_rlp_I ((evSpectrum (n + 1)).map q) (hF (n + 1)) hfib
  exact hc_of_weak_left_right _ _ _ _ _ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ hΩ)
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ (hq n))

/-- **Every `J`-cofibration is a projective cofibration.** -/
theorem llp_rlp_genJ_le_llp_rlp_genI : J.rlp.llp ≤ genI.rlp.llp :=
  MorphismProperty.antitone_llp fun _ _ q hq => rlp_genJ_of_levelT q ((rlp_genI_iff q).1 hq)

/-! ### The small-object factorization -/

/-- **Every map factors as a `J`-cofibration in `W_Ω` (and a projective cofibration) followed by a
`J`-injective map** (functorial small object argument). -/
theorem exists_J_factorization {X Y : SymmetricSpectrum} (f : X ⟶ Y) :
    ∃ (Z : SymmetricSpectrum) (i : X ⟶ Z) (p : Z ⟶ Y), i ≫ p = f ∧ J.rlp.llp i ∧
      genI.rlp.llp i ∧ WOmega i ∧ J.rlp p := by
  let h := factorizationData (genJ.rlp.llp) (genJ.rlp) f
  exact ⟨h.Z, h.i, h.p, h.fac, h.hi, llp_rlp_genJ_le_llp_rlp_genI _ h.hi,
    llp_rlp_genJ_le_WOmega _ h.hi, h.hp⟩

end StableAdams.ConnectiveComplexKTheory.SymStab
