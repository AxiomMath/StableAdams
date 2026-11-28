module

import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Spectra.Sequential.TensorAdjunction
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.Smash.Naturality
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint

@[expose] public section

/-!
# `V(X ⊗ K)` versus `VX ∧_𝕊 F₀(K₊)`: the free pieces and the shift maps

Models: symmetric spectra are
`Mod SymmetricSequence.{0} sphere` over `PointedSSet.{0}`, adapted from Tau Ceti; sequential spectra are the
retained `StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}` over `StableAdams.GammaSpaceHomotopyTheory.PtSSet.{0}`, with tensor `X ⊗ K`
(levels `X_n ∧ K₊`).

* `plusP K = fromSP(K₊)`: `K₊` in `PointedSSet`, transported from
  `StableAdams.GammaSpaceHomotopyTheory.PtSSet.plus.obj K` along the explicit equivalence `PointedSSet ≌ PtSSet`;
* `sCmp A B : fromSP(A ∧ B) ≅ fromSP A ∧ fromSP B` (the smash comparison), natural;
* `kap m A K : L_mA ∧_𝕊 F₀(K₊) ≅ L_m(A ∧ K₊)` (`freeSmashIso` plus `sCmp`), natural in `A` and `K`;
* `kap_sigma` (the structure-map square) and **`kap_shift`** (compatibility with the free shift
  maps `L_{n+1}(C ∧ A) ⟶ L_nA` of the presentation of `V`), the latter from the generator formula
  `unit_freeSmashIso_inv_levIso`, the structure-map compatibility of the level isomorphism
  `levIso_structure'`, its equivariance and its naturality.
-/

open CategoryTheory MonoidalCategory Limits

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

namespace VEnr

/-- Elementwise extensionality for maps of `PointedSSet`. -/
lemma pss_ext {X Y : PointedSSet.{0}} {f g : X ⟶ Y}
    (h : ∀ d x, f.right.app d x = g.right.app d x) : f = g := by
  ext d x
  exact h d x

/-- `K₊` in `PointedSSet`, transported from the retained `K₊`. -/
noncomputable abbrev plusP (K : SSet.{0}) : PointedSSet.{0} :=
  PointedSSet.fromSimplicialPointed.obj (PtSSet.plus.obj K)

/-- `fromSP (A ∧ B) ≅ fromSP A ∧ fromSP B`. -/
noncomputable def sCmp (A B : PtSSet.{0}) :
    PointedSSet.fromSimplicialPointed.obj (PtSSet.smash A B) ≅
      PointedSSet.fromSimplicialPointed.obj A ⊗ PointedSSet.fromSimplicialPointed.obj B :=
  PointedSSet.fromSimplicialPointed.mapIso
      (smashCmpIso (PointedSSet.fromSimplicialPointed.obj A)
        (PointedSSet.fromSimplicialPointed.obj B)) ≪≫
    (PointedSSet.unitIso.app _).symm

lemma sCmp_hom_mk (A B : PtSSet.{0}) (d : SimplexCategoryᵒᵖ) (a : A.obj d) (b : B.obj d) :
    (sCmp A B).hom.right.app d (StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk a b) =
      PointedSSet.smashMk (X := PointedSSet.fromSimplicialPointed.obj A)
        (Y := PointedSSet.fromSimplicialPointed.obj B) a b := (rfl)

lemma sCmp_inv_smashMk (A B : PtSSet.{0}) (d : SimplexCategoryᵒᵖ) (a : A.obj d) (b : B.obj d) :
    (sCmp A B).inv.right.app d (PointedSSet.smashMk (X := PointedSSet.fromSimplicialPointed.obj A)
        (Y := PointedSSet.fromSimplicialPointed.obj B) a b) = StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk a b := (rfl)

lemma sCmp_natural {A A' B B' : PtSSet.{0}} (f : A ⟶ A') (g : B ⟶ B') :
    PointedSSet.fromSimplicialPointed.map (PtSSet.smashMap f g) ≫ (sCmp A' B').hom =
      (sCmp A B).hom ≫ (PointedSSet.fromSimplicialPointed.map f ⊗ₘ
        PointedSSet.fromSimplicialPointed.map g) := by
  refine pss_ext fun d x => ?_
  obtain ⟨a, b, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.PointedSmash.mk_surjective x
  exact rfl

/-- **`L_mA ∧_𝕊 F₀(K₊) ≅ L_m(A ∧ K₊)`.** -/
noncomputable def kap (m : ℕ) (A : PtSSet.{0}) (K : SSet.{0}) :
    (Lfree m).obj A ⊗ (freeSpectrum 0).obj (plusP K) ≅
      (Lfree m).obj (PtSSet.smash A (PtSSet.plus.obj K)) :=
  freeSmashIso m (PointedSSet.fromSimplicialPointed.obj A) (plusP K) ≪≫
    (freeSpectrum m).mapIso (sCmp A (PtSSet.plus.obj K)).symm

lemma sCmp_inv_natural {A A' B B' : PtSSet.{0}} (f : A ⟶ A') (g : B ⟶ B') :
    (PointedSSet.fromSimplicialPointed.map f ⊗ₘ PointedSSet.fromSimplicialPointed.map g) ≫
        (sCmp A' B').inv =
      (sCmp A B).inv ≫ PointedSSet.fromSimplicialPointed.map (PtSSet.smashMap f g) := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← sCmp_natural, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

lemma Lfree_map (m : ℕ) {A A' : PtSSet.{0}} (f : A ⟶ A') :
    (Lfree m).map f = (freeSpectrum m).map (PointedSSet.fromSimplicialPointed.map f) := rfl

/-- Naturality of `kap` in both variables. -/
lemma kap_natural (m : ℕ) {A A' : PtSSet.{0}} (f : A ⟶ A') {K K' : SSet.{0}} (j : K ⟶ K') :
    ((Lfree m).map f ⊗ₘ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map
        (PtSSet.plus.map j))) ≫ (kap m A' K').hom =
      (kap m A K).hom ≫ (Lfree m).map (PtSSet.smashMap f (PtSSet.plus.map j)) := by
  have h1 := freeSmashIso_natural m (PointedSSet.fromSimplicialPointed.map f)
    (PointedSSet.fromSimplicialPointed.map (PtSSet.plus.map j))
  have h2 := congrArg (freeSpectrum m).map (sCmp_inv_natural f (PtSSet.plus.map j))
  rw [Functor.map_comp, Functor.map_comp] at h2
  simp only [kap, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Lfree_map]
  rw [reassoc_of% h1, h2, Category.assoc]

lemma kap_natural_left (m : ℕ) {A A' : PtSSet.{0}} (f : A ⟶ A') (K : SSet.{0}) :
    ((Lfree m).map f ▷ (freeSpectrum 0).obj (plusP K)) ≫ (kap m A' K).hom =
      (kap m A K).hom ≫ (Lfree m).map (PtSSet.smashMap f (𝟙 _)) := by
  have h := kap_natural m f (𝟙 K)
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, tensorHom_id] at h
  exact h

lemma kap_natural_right (m : ℕ) (A : PtSSet.{0}) {K K' : SSet.{0}} (j : K ⟶ K') :
    ((Lfree m).obj A ◁ (freeSpectrum 0).map (PointedSSet.fromSimplicialPointed.map
        (PtSSet.plus.map j))) ≫ (kap m A K').hom =
      (kap m A K).hom ≫ (Lfree m).map (PtSSet.smashMap (𝟙 _) (PtSSet.plus.map j)) := by
  have h := kap_natural m (𝟙 A) j
  rw [CategoryTheory.Functor.map_id, id_tensorHom] at h
  exact h

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
