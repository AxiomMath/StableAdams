module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.TensorHomEquiv
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicially enriched adjunction `V ⊣ U`

Models: `V = forgetSeqLeft`,
`U = forgetSeq` between the retained strict sequential spectra `StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}` and the
symmetric spectra `SymmetricSpectrum` adapted from Tau Ceti; `Map(E, D) = F_𝕊(E, D)_0` (`spMap`, an object of
`PointedSSet`) and `Map(X, Y)` the mapping simplicial set of sequential spectra
(`StableAdams.GammaSpaceHomotopyTheory.Spectrum.mapSSet`).

* `mapChainV X Z K : (K ⟶ Map(VX, Z)) ≃ (K ⟶ Map(X, UZ))`, the composite of
  `Hom(K, P) ≃ Hom_*(K₊, P)`, `VX ∧_𝕊 F₀(-) ⊣ Map(VX, -)`, `vTensorEquiv` and
  `Hom(X ⊗ K, Y) ≃ Hom(K, Map(X, Y))`, natural in `K` (`mapChainV_natural_left`);
* **`forgetSeqMapIso X Z : Map(VX, Z).right ≅ Map(X, UZ)`**, an isomorphism of simplicial sets
  (Yoneda), characterized by `φ ≫ hom = mapChainV φ` for every `K`-family `φ`
  (`comp_forgetSeqMapIso_hom`).
-/

open CategoryTheory MonoidalCategory Limits MonoidalClosed

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra ProjLevel
open StableAdams.GammaSpaceHomotopyTheory (Spectrum ptCircle PtSSet)

namespace VEnr

/-- `fromSP ⊣ toSP`. -/
noncomputable def adjF : PointedSSet.fromSimplicialPointed ⊣ PointedSSet.toSimplicialPointed :=
  PointedSSet.simplicialPointedEquivalence.symm.toAdjunction

/-- `Hom(K, P.right) ≃ Hom_*(K₊, P)` for `K₊ = fromSP(K₊)` in `PointedSSet`. -/
noncomputable def plusPEquiv (K : SSet.{0}) (P : PointedSSet.{0}) :
    (K ⟶ P.right) ≃ (plusP K ⟶ P) :=
  (PtSSet.plusEquiv (X := PointedSSet.toSimplicialPointed.obj P)).symm.trans
    (adjF.homEquiv _ _).symm

lemma plusPEquiv_natural_left {K K' : SSet.{0}} (j : K' ⟶ K) (P : PointedSSet.{0})
    (φ : K ⟶ P.right) :
    plusPEquiv K' P (j ≫ φ) = plusPMap j ≫ plusPEquiv K P φ := by
  have h : (PtSSet.plusEquiv (X := PointedSSet.toSimplicialPointed.obj P)).symm (j ≫ φ) =
      PtSSet.plus.map j ≫ (PtSSet.plusEquiv (X := PointedSSet.toSimplicialPointed.obj P)).symm φ := by
    rw [Equiv.symm_apply_eq, SeqFreeEnr.plusEquiv_naturality_left]
    erw [Equiv.apply_symm_apply]
  change (adjF.homEquiv _ _).symm (PtSSet.plusEquiv.symm (j ≫ φ)) = _
  erw [h, Adjunction.homEquiv_naturality_left_symm]
  rfl

lemma plusPEquiv_natural_right (K : SSet.{0}) {P P' : PointedSSet.{0}} (φ : K ⟶ P.right)
    (q : P ⟶ P') : plusPEquiv K P' (φ ≫ q.right) = plusPEquiv K P φ ≫ q := by
  change (adjF.homEquiv _ _).symm (PtSSet.plusEquiv.symm (φ ≫ q.right)) =
    (adjF.homEquiv _ _).symm (PtSSet.plusEquiv.symm φ) ≫ q
  rw [← Adjunction.homEquiv_naturality_right_symm]
  congr 1
  rw [Equiv.symm_apply_eq]
  erw [SeqFreeEnr.plusEquiv_naturality_right, Equiv.apply_symm_apply]
  rfl

lemma spTensorK_map (E : SymmetricSpectrum) {K K' : PointedSSet.{0}} (f : K ⟶ K') :
    (spTensorK E).map f = E ◁ (freeSpectrum 0).map f := rfl

lemma vTensorEquiv_natK' (X : Spectrum.{0}) {K K' : SSet.{0}} (j : K ⟶ K') (Z : SymmetricSpectrum)
    (g : (spTensorK (forgetSeqLeft.obj X)).obj (plusP K') ⟶ Z) :
    vTensorEquiv X K Z (CategoryStruct.comp (X := (spTensorK (forgetSeqLeft.obj X)).obj (plusP K))
      (Y := (spTensorK (forgetSeqLeft.obj X)).obj (plusP K'))
      (forgetSeqLeft.obj X ◁ (freeSpectrum 0).map (plusPMap j)) g) =
      Spectrum.tensorMapRight X j ≫ vTensorEquiv X K' Z g :=
  vTensorEquiv_natK X j Z g

lemma vTensorEquiv_natX' {X X' : Spectrum.{0}} (e : X' ⟶ X) (K : SSet.{0}) (Z : SymmetricSpectrum)
    (g : (spTensorK (forgetSeqLeft.obj X)).obj (plusP K) ⟶ Z) :
    vTensorEquiv X' K Z (CategoryStruct.comp (X := forgetSeqLeft.obj X' ⊗ (freeSpectrum 0).obj (plusP K))
      (Y := forgetSeqLeft.obj X ⊗ (freeSpectrum 0).obj (plusP K))
      (forgetSeqLeft.map e ▷ (freeSpectrum 0).obj (plusP K)) g) =
      Spectrum.tensorMapLeft e K ≫ vTensorEquiv X K Z g :=
  vTensorEquiv_natX e K Z g

/-- **The bijection on `K`-families**: `(K ⟶ Map(VX, Z)) ≃ (K ⟶ Map(X, UZ))`. -/
noncomputable def mapChainV (X : Spectrum.{0}) (Z : SymmetricSpectrum) (K : SSet.{0}) :
    (K ⟶ ((spMap (forgetSeqLeft.obj X)).obj Z).right) ≃
      (K ⟶ Spectrum.mapSSet X (forgetSeq.obj Z)) :=
  (plusPEquiv K _).trans (((spTensorMapAdj (forgetSeqLeft.obj X)).homEquiv _ _).symm.trans
    ((vTensorEquiv X K Z).trans Spectrum.homEquiv))

lemma mapChainV_apply (X : Spectrum.{0}) (Z : SymmetricSpectrum) (K : SSet.{0})
    (φ : K ⟶ ((spMap (forgetSeqLeft.obj X)).obj Z).right) :
    mapChainV X Z K φ = Spectrum.homEquiv (vTensorEquiv X K Z
      (((spTensorMapAdj (forgetSeqLeft.obj X)).homEquiv _ _).symm (plusPEquiv K _ φ))) := rfl

lemma mapChainV_natural_left (X : Spectrum.{0}) (Z : SymmetricSpectrum) {K K' : SSet.{0}}
    (j : K' ⟶ K) (φ : K ⟶ ((spMap (forgetSeqLeft.obj X)).obj Z).right) :
    mapChainV X Z K' (j ≫ φ) = j ≫ mapChainV X Z K φ := by
  rw [mapChainV_apply, mapChainV_apply, plusPEquiv_natural_left,
    Adjunction.homEquiv_naturality_left_symm, spTensorK_map, vTensorEquiv_natK',
    Spectrum.homEquiv_naturality_left]

/-! ### The enriched adjunction -/

lemma mapChainV_symm_natural_left (X : Spectrum.{0}) (Z : SymmetricSpectrum) {K K' : SSet.{0}}
    (j : K' ⟶ K) (ψ : K ⟶ Spectrum.mapSSet X (forgetSeq.obj Z)) :
    (mapChainV X Z K').symm (j ≫ ψ) = j ≫ (mapChainV X Z K).symm ψ := by
  rw [Equiv.symm_apply_eq, mapChainV_natural_left, Equiv.apply_symm_apply]

/-- **The simplicially enriched `V ⊣ U`**: `Map(VX, Z) ≅ Map(X, UZ)` as simplicial sets. -/
noncomputable def forgetSeqMapIso (X : Spectrum.{0}) (Z : SymmetricSpectrum) :
    ((spMap (forgetSeqLeft.obj X)).obj Z).right ≅ Spectrum.mapSSet X (forgetSeq.obj Z) where
  hom := mapChainV X Z _ (𝟙 _)
  inv := (mapChainV X Z _).symm (𝟙 _)
  hom_inv_id := by
    rw [← mapChainV_symm_natural_left, Category.comp_id, Equiv.symm_apply_apply]
  inv_hom_id := by
    rw [← mapChainV_natural_left, Category.comp_id, Equiv.apply_symm_apply]

lemma forgetSeqMapIso_hom (X : Spectrum.{0}) (Z : SymmetricSpectrum) :
    (forgetSeqMapIso X Z).hom = mapChainV X Z _ (𝟙 _) := rfl

/-- Characterization: precomposing the enriched iso is the bijection on `K`-families. -/
lemma comp_forgetSeqMapIso_hom (X : Spectrum.{0}) (Z : SymmetricSpectrum) {K : SSet.{0}}
    (φ : K ⟶ ((spMap (forgetSeqLeft.obj X)).obj Z).right) :
    φ ≫ (forgetSeqMapIso X Z).hom = mapChainV X Z K φ := by
  rw [forgetSeqMapIso_hom, ← mapChainV_natural_left, Category.comp_id]

end VEnr

end StableAdams.SectionedFibrationClassification.SymSp
