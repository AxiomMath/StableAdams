module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedBlock
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal CategoryTheory.eHomEquiv

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {ι κ : Type}

theorem nativeIndexedFlat_spectrum (A : ι → PtSSet.{0}) (B : κ → List ι) (l : List κ) :
    (flatIso (asCofSpectrum ∘ A) B l).hom ≫
        mapFam (fun j ↦ indexedSpectrumChart A (B j)) l ≫ indexedSpectrumChart (indexedBlock A B) l =
      indexedSpectrumChart A (l.flatMap B) ≫ asCofSpectrumMap (indexedPointedFlat A B l) := by
  induction l with
  | nil =>
    have hm : asCofSpectrumMap (𝟙 (ptS0 : PtSSet.{0})) = 𝟙 _ :=
      (StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension).map_id _
    let c : (𝟙_ CofSp) ⟶ asCofSpectrum ptS0 := (orderedSpectrumIso []).hom
    have h₁ : 𝟙 (𝟙_ CofSp) ≫ 𝟙 (𝟙_ CofSp) ≫ indexedSpectrumChart (indexedBlock A B) [] = c :=
      (Category.id_comp _).trans ((Category.id_comp _).trans (indexedSpectrumChart_nil (indexedBlock A B)))
    have h₂ : indexedSpectrumChart A [] ≫ asCofSpectrumMap (𝟙 (ptS0 : PtSSet.{0})) = c :=
      (congrArg₂ (· ≫ ·) (indexedSpectrumChart_nil A) hm).trans (Category.comp_id c)
    exact h₁.trans h₂.symm
  | cons j l ih =>
    let W := indexedBlock A B
    let m := (appIso (asCofSpectrum ∘ A) (B j) (l.flatMap B)).hom
    let v := (flatIso (asCofSpectrum ∘ A) B l).hom
    let i := indexedSpectrumChart A (B j)
    let k := indexedSpectrumChart W l
    let φ := mapFam (fun x ↦ indexedSpectrumChart A (B x)) l
    let c := indexedSpectrumChart A (l.flatMap B)
    let p := indexedPointedFlat A B l
    have h : (flatIso (asCofSpectrum ∘ A) B (j :: l)).hom ≫
        mapFam (fun x ↦ indexedSpectrumChart A (B x)) (j :: l) ≫
          indexedSpectrumChart W (j :: l) =
      (flatIso (asCofSpectrum ∘ A) B (j :: l)).hom ≫
        mapFam (fun x ↦ indexedSpectrumChart A (B x)) (j :: l) ≫
          asCofSpectrum (W j) ◁ k ≫ (asCofSpectrumSmash (W j) (orderedTensor (l.map W))).hom :=
      congrArg (fun d ↦ (flatIso (asCofSpectrum ∘ A) B (j :: l)).hom ≫
        mapFam (fun x ↦ indexedSpectrumChart A (B x)) (j :: l) ≫ d)
        (indexedSpectrumChart_cons W j l)
    refine h.trans ?_
    exact indexed_flat_step (W j) (orderedTensor ((l.flatMap B).map A)) (orderedTensor (l.map W))
      (orderedTensor ((B j ++ l.flatMap B).map A)) m i v φ k c p
      (indexedPointedAppend A (B j) (l.flatMap B)) (indexedSpectrumChart A (B j ++ l.flatMap B))
      ih (indexedSpectrumIso_append A (B j) (l.flatMap B))

end StableAdams.EvenPicardSpectrum.MayRectification
