module

public import Mathlib.CategoryTheory.Sites.LocalSite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LevelQuillenAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.DerivedMappingSpace
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Factorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.PrecompositionNaturality
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjointCofibrant
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.Invariance
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ken Brown for `V`: stable weak maps of cofibrant sequential spectra go to `W_Ω`

All on the Bousfield–Friedlander stable model `SequentialStableModelStructure.stableModelCategory` on
`SpQ = QLoc stableData` (cofibrations: strict cofibrations; weak equivalences: stable weak
equivalences, `StableDerivedMappingSpace.stable_weak_iff`; fibrant objects: levelwise Kan `Ω`-spectra,
`SequentialStableModelStructure.isFibrant_stable_iff`) with its simplicial model data `SequentialStableModelStructure.stableSimplicialModelData`
(`sHom = Spectrum.mapSSet`):

* **`mapSSetMapLeft_weak_of_stable`**: for a stable weak equivalence `f : X ⟶ X'` of strictly cofibrant
  sequential spectra and a levelwise Kan `Ω`-spectrum `Y`, `Map(f, Y) : Map(X', Y) ⟶ Map(X, Y)` is a
  weak equivalence (the contravariant Ken Brown lemma
  `PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_comap`, by SM7 and Brown factorizations);
* `isKanOmegaSpectrum_forgetSeq`: `U Z` is a levelwise Kan `Ω`-spectrum for a level-Kan `Ω`-spectrum `Z`;
* `seqLevelT_llp_of_isStrictCofibration`: strict cofibrations lift against sequential level trivial
  fibrations (`StrictSequentialSpectrumModel` latching reduction, pointed reduction, `SSet.rlp_monomorphisms`);
* **`V_map_WOmega_of_stable`**: `V f ∈ W_Ω` (`WOmega_V_map_iff`);
* **`derivedUnit_iff_of_stable`**: the derived unit `η_X ≫ U j` of `V ⊣ U` is a stable weak equivalence
  iff `η_{X'} ≫ U j'` is, for any stable weak `f` of strictly cofibrant spectra and stable fibrant
  replacements `j ∈ J.rlp.llp ∩ W_Ω`, `j' ∈ W_Ω` (`derivedUnit_iff_of_square`, the comparison
  from `fibrantReplacement_map_exists`);
* `V_cof_initial_of_strict`: `V` of a strictly cofibrant spectrum is `I`-cofibrant.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

section
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel stableModelCategory stableSimplicialCategory

/-- **Ken Brown for `Map(-, Y)`** on the stable model of sequential spectra. -/
theorem mapSSetMapLeft_weak_of_stable {X X' : Spectrum.{0}} (f : X ⟶ X')
    (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hX' : Spectrum.IsStrictCofibration (initial.to X'))
    (hf : Spectrum.IsStableWeakEquivalence f) (Y : Spectrum.{0}) (hY : Y.IsKanOmegaSpectrum) :
    SSetW.IsWeakEquivalence (Spectrum.mapSSetMapLeft (F := Y) f) := by
  let A : SpQ.{0} := X
  let A' : SpQ.{0} := X'
  let B : SpQ.{0} := Y
  let g : A ⟶ A' := f
  have : IsCofibrant A := by
    rw [isCofibrant_iff, cofibration_iff]; exact (stableModelCategory_clauses.1 _).2 hX
  have : IsCofibrant A' := by
    rw [isCofibrant_iff, cofibration_iff]; exact (stableModelCategory_clauses.1 _).2 hX'
  have : IsFibrant B := (isFibrant_stable_iff B).2 hY
  have : WeakEquivalence g := by rw [weakEquivalence_iff]; exact (stable_weak_iff g).2 hf
  exact PuncturedCellRetraction.SimplicialModelData.isWeakEquivalence_sHom_comap stableSimplicialModelData B g

end

/-- `U Z` is a levelwise Kan `Ω`-spectrum for a level-Kan `Ω`-spectrum `Z`. -/
theorem isKanOmegaSpectrum_forgetSeq {Z : SymmetricSpectrum} (hK : IsLevelKan Z)
    (hΩ : IsOmegaSpectrum Z) : (forgetSeq.obj Z).IsKanOmegaSpectrum :=
  ⟨hΩ, fun n => kanComplex_of_isLevelKan hK n⟩

/-- Strict cofibrations lift against sequential level trivial fibrations. -/
theorem seqLevelT_llp_of_isStrictCofibration {A B : Spectrum.{0}} (i : A ⟶ B)
    (hi : Spectrum.IsStrictCofibration i) : seqLevelT.llp i := by
  intro X Y q hq
  refine StrictSequentialSpectrumModel.StrictModel.hasLiftingProperty_of_lam i q fun n =>
    PointedSimplicialSetModel.PointedModel.hasLiftingProperty_of _ _ ?_
  have hc := (StrictSequentialSpectrumModel.StrictModel.cof_lam_iff i).1 hi n
  have hm : Mono (PtSSet.toSSet.map (DegreewiseHammockComparison.StrictDet.lam i n).hom) :=
    (PointedSimplicialSetModel.PointedModel.cofP_iff _).1 hc
  have hr : (monomorphisms SSet.{0}).rlp (PtSSet.toSSet.map (q.f n)) := by
    rw [SSet.rlp_monomorphisms]; exact hq n
  exact hr _ (monomorphisms.infer_property _)

/-- **Ken Brown for `V`**: `V` sends stable weak equivalences of strictly cofibrant sequential spectra
into `W_Ω`. -/
theorem V_map_WOmega_of_stable {X X' : Spectrum.{0}} (f : X ⟶ X')
    (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hX' : Spectrum.IsStrictCofibration (initial.to X'))
    (hf : Spectrum.IsStableWeakEquivalence f) : WOmega (forgetSeqLeft.map f) :=
  (WOmega_V_map_iff f).2 fun _ _ hK hΩ =>
    mapSSetMapLeft_weak_of_stable f hX hX' hf _ (isKanOmegaSpectrum_forgetSeq hK hΩ)

/-- **Invariance of the derived unit of `V ⊣ U`** along stable weak equivalences of strictly cofibrant
sequential spectra. -/
theorem derivedUnit_iff_of_stable {X X' : Spectrum.{0}} (f : X ⟶ X')
    (hX : Spectrum.IsStrictCofibration (initial.to X))
    (hX' : Spectrum.IsStrictCofibration (initial.to X'))
    (hf : Spectrum.IsStableWeakEquivalence f)
    {L L' : SymmetricSpectrum} (hL : J.rlp (terminal.from L)) (hL' : J.rlp (terminal.from L'))
    (j : forgetSeqLeft.obj X ⟶ L) (j' : forgetSeqLeft.obj X' ⟶ L') (hjc : J.rlp.llp j)
    (hj : WOmega j) (hj' : WOmega j') :
    Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X ≫ forgetSeq.map j) ↔
      Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app X' ≫ forgetSeq.map j') := by
  obtain ⟨g, hg⟩ := fibrantReplacement_map_exists f hL' j hjc j'
  exact derivedUnit_iff_of_square f hf (V_map_WOmega_of_stable f hX hX' hf) hL hL' j j' hj hj' g hg

/-- `V` of a strictly cofibrant sequential spectrum is `I`-cofibrant. -/
theorem V_cof_initial_of_strict {X : Spectrum.{0}} (hX : Spectrum.IsStrictCofibration (initial.to X)) :
    genI.rlp.llp (initial.to (forgetSeqLeft.obj X)) :=
  V_cof_initial (seqLevelT_llp_of_isStrictCofibration _ hX)

end

end StableAdams.ConnectiveComplexKTheory.SymStab
