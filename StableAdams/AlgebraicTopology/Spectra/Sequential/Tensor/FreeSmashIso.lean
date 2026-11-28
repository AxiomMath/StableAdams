module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.Tensor.Basic
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.FreeSummandSquares
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.EnrichedAdjunctionNaturality

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed
attribute [-instance] CategoryTheory.catToReflQuiver
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.VEnr
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

abbrev pointP (K : PtSSet.{0}) : PointedSSet.{0} :=
  PointedSSet.fromSimplicialPointed.obj K

noncomputable def pKap (m : ℕ) (A : PtSSet.{0}) (K : PtSSet.{0}) :
    (Lfree m).obj A ⊗ (freeSpectrum 0).obj (pointP K) ≅
      (Lfree m).obj (PtSSet.smash A (K)) :=
  freeSmashIso m (PointedSSet.fromSimplicialPointed.obj A) (pointP K) ≪≫
    (freeSpectrum m).mapIso (sCmp A (K)).symm

lemma pKap_natural (m : ℕ) {A A' : PtSSet.{0}} (f : A ⟶ A') {K K' : PtSSet.{0}} (j : K ⟶ K') :
    ((Lfree m).map f ⊗ₘ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map
        (j))) ≫ (pKap m A' K').hom =
      (pKap m A K).hom ≫ (Lfree m).map (PtSSet.smashMap f (j)) := by
  have h1 := freeSmashIso_natural m (PointedSSet.fromSimplicialPointed.map f)
    (PointedSSet.fromSimplicialPointed.map (j))
  have h2 := congrArg (freeSpectrum m).map (sCmp_inv_natural f (j))
  rw [Functor.map_comp, Functor.map_comp] at h2
  simp only [pKap, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Lfree_map]
  rw [reassoc_of% h1, h2, Category.assoc]

lemma pKap_natural_left (m : ℕ) {A A' : PtSSet.{0}} (f : A ⟶ A') (K : PtSSet.{0}) :
    ((Lfree m).map f ▷ (freeSpectrum 0).obj (pointP K)) ≫ (pKap m A' K).hom =
      (pKap m A K).hom ≫ (Lfree m).map (PtSSet.smashMap f (𝟙 _)) := by
  have h := pKap_natural m f (𝟙 K)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, tensorHom_id] at h
  exact h

lemma pKap_natural_right (m : ℕ) (A : PtSSet.{0}) {K K' : PtSSet.{0}} (j : K ⟶ K') :
    ((Lfree m).obj A ◁ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map
        (j))) ≫ (pKap m A K').hom =
      (pKap m A K).hom ≫ (Lfree m).map (PtSSet.smashMap (𝟙 _) (j)) := by
  have h := pKap_natural m (𝟙 A) j
  rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
  exact h

lemma point_adapter (A : PtSSet.{0}) (K : PtSSet.{0}) :
    (psiA A ▷ pointP K) ≫ (α_ (Sph 1) (PointedSSet.fromSimplicialPointed.obj A) (pointP K)).hom ≫
        (Sph 1 ◁ (sCmp A (K)).inv) =
      (sCmp (PtSSet.smash ptCircle A) (K)).inv ≫
        PointedSSet.fromSimplicialPointed.map (assocIso ptCircle A (K)).hom ≫
          psiA (PtSSet.smash A (K)) := by
  refine PointedSSet.tensor_ext fun d x p => ?_
  obtain ⟨c, a, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_surjective (X := ptCircle.obj d) (Y := A.obj d) x
  exact rfl

def pKap' (n : ℕ) (A : PtSSet.{0}) (K : PtSSet.{0}) :
    (Lfree (n + 1)).obj (PtSSet.smash ptCircle A) ⊗ (freeSpectrum 0).obj (pointP K) ≅
      (Lfree (n + 1)).obj (PtSSet.smash ptCircle (PtSSet.smash A K)) :=
  pKap (n + 1) (PtSSet.smash ptCircle A) K ≪≫
    (Lfree (n + 1)).mapIso (assocIso ptCircle A K)

lemma pKap_hom (m : ℕ) (A : PtSSet.{0}) (K : PtSSet.{0}) :
    (pKap m A K).hom = (freeSmashIso m (PointedSSet.fromSimplicialPointed.obj A) (pointP K)).hom ≫
      (freeSpectrum m).map (sCmp A (K)).inv := rfl

lemma pKap'_hom (n : ℕ) (A : PtSSet.{0}) (K : PtSSet.{0}) :
    (pKap' n A K).hom = (pKap (n + 1) (PtSSet.smash ptCircle A) K).hom ≫
      (freeSpectrum (n + 1)).map (PointedSSet.fromSimplicialPointed.map
        (assocIso ptCircle A (K)).hom) := rfl

theorem pKap_shift (n : ℕ) (A : PtSSet.{0}) (K : PtSSet.{0}) :
    (shiftA n A ▷ (freeSpectrum 0).obj (pointP K)) ≫ (pKap n A K).hom =
      (pKap' n A K).hom ≫ shiftA n (PtSSet.smash A (K)) := by
  rw [shiftA_eq, shiftA_eq, pKap_hom, pKap'_hom, pKap_hom, comp_whiskerRight, Category.assoc,
    reassoc_of% shP_freeSmashIso, ← reassoc_of% freeSmashIso_whiskerRight, shP_natural]
  simp only [Category.assoc]
  congr 1
  simp only [← Functor.map_comp_assoc]
  rw [point_adapter]

theorem pKap_sigma (X : Spectrum.{0}) (n : ℕ) (K : PtSSet.{0}) :
    ((Lfree (n + 1)).map (X.σ n) ▷ (freeSpectrum 0).obj (pointP K)) ≫
        (pKap (n + 1) (X.E (n + 1)) K).hom =
      (pKap' n (X.E n) K).hom ≫ (Lfree (n + 1)).map ((tensor X K).σ n) := by
  rw [pKap_natural_left, pKap'_hom, Category.assoc]
  congr 1
  have e : PtSSet.smashMap (X.σ n) (𝟙 (K)) =
      (assocIso ptCircle (X.E n) (K)).hom ≫ (tensor X K).σ n :=
    NatTrans.ext <| funext fun _ => StableAdams.GammaSpaceHomotopyTheory.PointedSmash.hom_ext_left fun _ _ _ => rfl
  rw [e]
  exact (Lfree (n + 1)).map_comp _ _

end StableAdams.SequentialSpectrumTensor.SequentialToSymmetricSmash
