module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Basic
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.CentralReplacement
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.HomotopyCartesianSquare
import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.LevelFibration
import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.Pullback
import StableAdams.AlgebraicTopology.Spectra.Sequential.UniverseLift.StableHomotopyGroup
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace
open StableAdams.AlgebraicPermutativeCategories.RankLocal StableAdams.ConnectiveComplexKTheory.HZ.Postnikov StableAdams.ArithmeticFractureSquare.ModP

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

abbrev rankStableFactUL : FunctorialFactorizationData
    (trivialCofibrations SpQ.{1}) (fibrations SpQ.{1}) :=
  qLocFactTrivCof stableData stableData_A4 stableData_A5 stableData_A6

abbrev centralReplacementUL (p : ℕ) [Fact p.Prime] : SpQ.{1} :=
  spQ (spectrumUL.obj (kSup p : Spectrum.{0}))

abbrev centralRankUL (p : ℕ) [Fact p.Prime] :
    centralReplacementUL p ⟶ spQ (spectrumUL.obj (Hp p)) :=
  spQMap (spectrumUL.map (aSup p : (kSup p : Spectrum.{0}) ⟶ Hp p))

abbrev eSupUL (p : ℕ) [Fact p.Prime] :
    spQ (spectrumUL.obj (kuLoc (pUFunctor p))) ⟶ centralReplacementUL p :=
  spQMap (spectrumUL.map (eSup p : kuLoc (pUFunctor p) ⟶ (kSup p : Spectrum.{0})))

abbrev rankUL (p : ℕ) [Fact p.Prime] :
    spQ (spectrumUL.obj (kuLoc (pUFunctor p))) ⟶ spQ (spectrumUL.obj StableAdams.ConnectiveComplexKTheory.KGeom.HZ) :=
  spQMap (spectrumUL.map (kuLocToHZ (pUFunctor p)))

abbrev coefficientUL (p : ℕ) [Fact p.Prime] :
    spQ (spectrumUL.obj StableAdams.ConnectiveComplexKTheory.KGeom.HZ) ⟶ spQ (spectrumUL.obj (Hp p)) :=
  spQMap (spectrumUL.map (coefMap (coefP p)))

theorem supplierRankSquareUL (p : ℕ) [Fact p.Prime] :
    eSupUL p ≫ centralRankUL p = rankUL p ≫ coefficientUL p :=
  spectrumUL_supplier_rank p

theorem supplierRankCartesianUL (p : ℕ) [Fact p.Prime] :
    ProperModelDerivedPullback.IsHomotopyCartesian rankStableFactUL (centralRankUL p) (coefficientUL p)
      (eSupUL p) (rankUL p) (supplierRankSquareUL p) := by
  let b := coefQ (coefP p)
  let Z : SpQ.{0} := ProperModelDerivedPullback.fibRep (C := SpQ.{0}) stF b
  let j : spQ StableAdams.ConnectiveComplexKTheory.KGeom.HZ ⟶ Z := ProperModelDerivedPullback.fibRepI (C := SpQ.{0}) stF b
  let t : Z ⟶ spQ (Hp p) := ProperModelDerivedPullback.fibRepP (C := SpQ.{0}) stF b
  let jU := spQMap (spectrumUL.map (j :
    (spQ StableAdams.ConnectiveComplexKTheory.KGeom.HZ : Spectrum.{0}) ⟶ (Z : Spectrum.{0})))
  let tU := spQMap (spectrumUL.map (t : (Z : Spectrum.{0}) ⟶ Hp p))
  have hjt : j ≫ t = b := ProperModelDerivedPullback.fibRep_fac (C := SpQ.{0}) stF b
  have hw : jU ≫ tU = coefficientUL p := by
    change spectrumUL.map (j : (spQ StableAdams.ConnectiveComplexKTheory.KGeom.HZ : Spectrum.{0}) ⟶
        (Z : Spectrum.{0})) ≫ spectrumUL.map
          (t : (Z : Spectrum.{0}) ⟶ Hp p) =
      spectrumUL.map (coefMap (coefP p))
    have e : (j : StableAdams.ConnectiveComplexKTheory.KGeom.HZ ⟶ (Z : Spectrum.{0})) ≫
        (t : (Z : Spectrum.{0}) ⟶ Hp p) = coefMap (coefP p) := hjt
    exact (spectrumUL.map_comp _ _).symm.trans
      (congrArg (fun f : StableAdams.ConnectiveComplexKTheory.KGeom.HZ ⟶ Hp p => spectrumUL.map f) e)
  have hj : Spectrum.IsStableWeakEquivalence
      (j : StableAdams.ConnectiveComplexKTheory.KGeom.HZ ⟶ (Z : Spectrum.{0})) :=
    (StablePushoutMayerVietoris.wQ_iff _).1 (ProperModelDerivedPullback.trivialCofibration_fibRepI (C := SpQ.{0}) stF b).2
  have ht : Spectrum.IsLevelFibration (t : (Z : Spectrum.{0}) ⟶ Hp p) :=
    StablePushoutMayerVietoris.fibQ_le_fibrations _ (ProperModelDerivedPullback.fibration_fibRepP (C := SpQ.{0}) stF b)
  refine isHomotopyCartesian_of_levelFactorization rankStableFactUL _ _ _ _
    (supplierRankSquareUL p) jU tU hw (spectrumUL_stableWeak _ hj)
    (spectrumUL_levelFibration _ ht) ?_
  let a₀ : (kSup p : Spectrum.{0}) ⟶ Hp p := aSup p
  let t₀ : (Z : Spectrum.{0}) ⟶ Hp p := t
  let j₀ : StableAdams.ConnectiveComplexKTheory.KGeom.HZ ⟶ (Z : Spectrum.{0}) := j
  let e₀ : kuLoc (pUFunctor p) ⟶ (kSup p : Spectrum.{0}) := eSup p
  let r₀ : kuLoc (pUFunctor p) ⟶ StableAdams.ConnectiveComplexKTheory.KGeom.HZ := kuLocToHZ (pUFunctor p)
  let c : kuLoc (pUFunctor p) ⟶ pullback a₀ t₀ :=
    rankPbCmp (coefP p) (aSup p) (eSup p) (eSup_aSup p)
  have hc : Spectrum.IsStableWeakEquivalence c :=
    (isRankCartesian_iff _ _ _ _).1 (isRankCartesian_sup p)
  let a₁ := spectrumUL.map a₀
  let t₁ := spectrumUL.map t₀
  let j₁ := spectrumUL.map j₀
  let e₁ := spectrumUL.map e₀
  let r₁ := spectrumUL.map r₀
  have hpb := spectrumUL_isPullback (IsPullback.of_hasPullback a₀ t₀)
  let i : spectrumUL.obj (pullback a₀ t₀) ≅ pullback a₁ t₁ := hpb.isoPullback
  have hU : e₁ ≫ a₁ = (r₁ ≫ j₁) ≫ t₁ :=
    (supplierRankSquareUL p).trans ((congrArg (fun f => rankUL p ≫ f) hw.symm).trans
      (Category.assoc _ _ _).symm)
  let cU : spectrumUL.obj (kuLoc (pUFunctor p)) ⟶ pullback a₁ t₁ :=
    pullback.lift e₁ (r₁ ≫ j₁) hU
  let fc := spectrumUL.map c
  have hfst : c ≫ pullback.fst a₀ t₀ = e₀ :=
    rankPbCmp_fst (coefP p) (aSup p) (eSup p) (eSup_aSup p)
  have hsnd : c ≫ pullback.snd a₀ t₀ = r₀ ≫ j₀ :=
    ProperModelDerivedPullback.comparison_snd (C := SpQ.{0}) stF (aSup p) b (eSup p)
      (rankQ (pUFunctor p)) (eSup_aSup p)
  have hifst : i.hom ≫ pullback.fst a₁ t₁ = spectrumUL.map (pullback.fst a₀ t₀) :=
    hpb.isoPullback_hom_fst
  have hisnd : i.hom ≫ pullback.snd a₁ t₁ = spectrumUL.map (pullback.snd a₀ t₀) :=
    hpb.isoPullback_hom_snd
  have he : fc ≫ i.hom = cU := by
    apply pullback.hom_ext
    · calc
        (fc ≫ i.hom) ≫ pullback.fst a₁ t₁ =
            fc ≫ (i.hom ≫ pullback.fst a₁ t₁) := Category.assoc _ _ _
        _ = fc ≫ spectrumUL.map (pullback.fst a₀ t₀) := congrArg (fun f => fc ≫ f) hifst
        _ = spectrumUL.map (c ≫ pullback.fst a₀ t₀) := (spectrumUL.map_comp _ _).symm
        _ = e₁ := congrArg (fun f => spectrumUL.map f) hfst
        _ = cU ≫ pullback.fst a₁ t₁ := (pullback.lift_fst _ _ _).symm
    · calc
        (fc ≫ i.hom) ≫ pullback.snd a₁ t₁ =
            fc ≫ (i.hom ≫ pullback.snd a₁ t₁) := Category.assoc _ _ _
        _ = fc ≫ spectrumUL.map (pullback.snd a₀ t₀) := congrArg (fun f => fc ≫ f) hisnd
        _ = spectrumUL.map (c ≫ pullback.snd a₀ t₀) := (spectrumUL.map_comp _ _).symm
        _ = spectrumUL.map (r₀ ≫ j₀) := congrArg (fun f => spectrumUL.map f) hsnd
        _ = r₁ ≫ j₁ := spectrumUL.map_comp _ _
        _ = cU ≫ pullback.snd a₁ t₁ := (pullback.lift_snd _ _ _).symm
  change Spectrum.IsStableWeakEquivalence cU
  exact (congrArg (fun f => Spectrum.IsStableWeakEquivalence f) he).mp
    ((spectrumUL_stableWeak _ hc).comp (@StablePushoutMayerVietoris.isStableWeak_of_isIso _ _ i.hom i.isIso_hom))

end StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift
