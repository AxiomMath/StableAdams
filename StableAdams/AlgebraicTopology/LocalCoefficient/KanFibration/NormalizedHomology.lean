module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.Naturality
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.HomologyZero
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.UnderlyingKanComplex
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.NormalizedMooreComplex
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Surjection
import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.PathModule
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.Hurewicz.Relative.HomologyConnectivityPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibres, normalized homology and pullback squares

Generic tools for the degree-three argument:

* `isIso_nH_of_isIso_homologyMap'`, `surjective_hcMap_of_epi`,
  `mono_homologyMap_of_injective_hcMap`:
  degreewise transfer between Mathlib's simplicial homology, normalized homology `NH` and the
  concrete homology `Hc` of the normalized chains;
* **`nH_vanish_of_connected`**: a Kan complex with trivial `π₀`, `π₁`, `π₂` (at every vertex) has
  invertible normalized augmentation and `H_1 = H_2 = 0` (adopted relative Hurewicz,
  `piToHomologyConnectivity`);
* **`isIso_fibreMapOverBase_of_isPullback`**: in a pullback square the fibre maps are
  isomorphisms.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSS

variable (R : Type u) [CommRing R]

/-! ### Degreewise transfer -/

section Transfer

lemma toN_nH {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ) :
    HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) b ≫
        nH R b f =
      SSet.homologyMap f (ModuleCat.of R R) b ≫
        HomologicalComplex.homologyMap (W.toNormalizedChainComplex (ModuleCat.of R R)) b := by
  rw [nH, ← HomologicalComplex.homologyMap_comp, SSet.homologyMap,
    ← HomologicalComplex.homologyMap_comp, toNormalizedChainComplex_normalizedChainComplexMap]

instance isIso_toN (Z : SSet.{u}) (b : ℕ) :
    IsIso (HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) b) :=
  (quasiIsoAt_iff_isIso_homologyMap _ b).1 inferInstance

lemma nH_eq_conj {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ) :
    nH R b f = inv (HomologicalComplex.homologyMap
      (Z.toNormalizedChainComplex (ModuleCat.of R R)) b) ≫
        SSet.homologyMap f (ModuleCat.of R R) b ≫
          HomologicalComplex.homologyMap (W.toNormalizedChainComplex (ModuleCat.of R R)) b := by
  rw [← toN_nH, IsIso.inv_hom_id_assoc]

lemma isIso_nH_of_isIso_homologyMap' {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ)
    (h : IsIso (SSet.homologyMap f (ModuleCat.of R R) b)) : IsIso (nH R b f) := by
  rw [nH_eq_conj]; infer_instance

lemma epi_nH_of_epi {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ)
    (h : Epi (SSet.homologyMap f (ModuleCat.of R R) b)) : Epi (nH R b f) := by
  rw [nH_eq_conj]; infer_instance

lemma mono_homologyMap_of_mono_nH {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ)
    (h : Mono (nH R b f)) : Mono (SSet.homologyMap f (ModuleCat.of R R) b) := by
  have e : SSet.homologyMap f (ModuleCat.of R R) b =
      HomologicalComplex.homologyMap (Z.toNormalizedChainComplex (ModuleCat.of R R)) b ≫
        nH R b f ≫ inv (HomologicalComplex.homologyMap
          (W.toNormalizedChainComplex (ModuleCat.of R R)) b) := by
    rw [← Category.assoc, toN_nH, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]; infer_instance

/-- `nH` versus the concrete homology `Hc` of the normalized chains. -/
lemma hcMap_eq_nH {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ)
    (h : Hc (Z.normalizedChainComplex (ModuleCat.of R R)) b) :
    hcEquivHomology _ b (hcMap (normalizedChainComplexMap f (ModuleCat.of R R)) b h) =
      (nH R b f).hom (hcEquivHomology _ b h) :=
  hcEquivHomology_naturality _ b h

lemma surjective_hcMap_of_epi {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ)
    (h : Epi (SSet.homologyMap f (ModuleCat.of R R) b)) :
    Function.Surjective (hcMap (normalizedChainComplexMap f (ModuleCat.of R R)) b) := by
  have he := epi_nH_of_epi R f b h
  have hs : Function.Surjective (nH R b f).hom := (ModuleCat.epi_iff_surjective _).1 he
  intro y
  obtain ⟨x, hx⟩ := hs (hcEquivHomology _ b y)
  refine ⟨(hcEquivHomology _ b).symm x, (hcEquivHomology _ b).injective ?_⟩
  rw [hcMap_eq_nH, LinearEquiv.apply_symm_apply, hx]

lemma mono_homologyMap_of_injective_hcMap {Z W : SSet.{u}} (f : Z ⟶ W) (b : ℕ)
    (h : Function.Injective (hcMap (normalizedChainComplexMap f (ModuleCat.of R R)) b)) :
    Mono (SSet.homologyMap f (ModuleCat.of R R) b) := by
  apply mono_homologyMap_of_mono_nH
  rw [ModuleCat.mono_iff_injective]
  intro x y hxy
  apply (hcEquivHomology _ b).symm.injective
  apply h
  apply (hcEquivHomology _ b).injective
  rw [hcMap_eq_nH, hcMap_eq_nH, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hxy]

lemma subsingleton_Hc_of_NH {Z : SSet.{u}} (b : ℕ) (h : Subsingleton (NH R b Z)) :
    Subsingleton (Hc (Z.normalizedChainComplex (ModuleCat.of R R)) b) :=
  (hcEquivHomology _ b).toEquiv.subsingleton

end Transfer

/-! ### Connected Kan complexes -/

section Connected

/-- **Low-degree homology of an `(n-1)`-connected Kan complex**: invertible augmentation, and
`H_b = 0` for `0 < b < n`. -/
theorem nH_vanish_of_connected (n : ℕ) (K : SSet.{u}) [KanComplex K] (k₀ : K _⦋0⦌)
    (h0 : Subsingleton K.π₀) (hk : ∀ k, k + 1 < n → ∀ v, Subsingleton (KanCx.π K (k + 1) v)) :
    IsIso (εN R K) ∧ ∀ b, 0 < b → b < n → Subsingleton (NH R b K) := by
  have hconn : K.IsConnected := ⟨⟨k₀⟩⟩
  refine ⟨inferInstance, fun b hb hbn => ?_⟩
  let f := stdSimplex.isTerminalObj₀.from K
  have hpt : ∀ (m : ℕ) (v : (Δ[0] : SSet.{u}) _⦋0⦌), Subsingleton (KanCx.π (Δ[0] : SSet.{u}) m v) :=
    fun m v => BKCompleteness.subsingleton_π_stdSimplex_zero m v
  have hc : BKCompleteness.IsConnectedMap n f :=
    { surjective_π₀ := fun _ => ⟨π₀.mk k₀, by
        have := hpt 0 (f.app _ k₀)
        exact (Milnor.π0Equiv (f.app _ k₀)).symm.injective.subsingleton.elim _ _⟩
      injective_π₀ := fun _ _ _ _ => Subsingleton.elim _ _
      bijective_π := fun k x hkn => by
        have := hpt (k + 1) (f.app _ x)
        have := hk k hkn x
        exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
      surjective_π := fun k x _ => by
        have := hpt (k + 1) (f.app _ x)
        exact fun _ => ⟨1, Subsingleton.elim _ _⟩ }
  have hH := StableAdams.ConnectiveComplexKTheory.Connectivity.ConnectedMapHomologyConnectivity.piToHomologyConnectivity R n f hc
  have hiso := isIso_nH_of_isIso_homologyMap' R f b (hH.isIso b hbn)
  have := subsingleton_NH_stdSimplex_zero R b hb
  exact (asIso (nH R b f)).toLinearEquiv.toEquiv.subsingleton

/-- The same for the underlying simplicial set of a simplicial module, from Moore homology. -/
theorem nH_vanish_of_moore (n : ℕ) (G : SimplicialObject (ModuleCat.{u} R))
    (hG : ∀ k, k < n → Subsingleton ((moore G).homology k)) (hG0 : Subsingleton ((moore G).homology 0)) :
    IsIso (εN R (SimplicialModel.U G)) ∧
      ∀ b, 0 < b → b < n → Subsingleton (NH R b (SimplicialModel.U G)) := by
  refine nH_vanish_of_connected R n _ (zeroV G) ?_ ?_
  · exact (piZeroEquiv G).subsingleton
  · intro k hk v
    have := hG (k + 1) (by omega)
    exact (vertexEquiv G k v).subsingleton

/-- Transport along an isomorphism of simplicial sets. -/
theorem nH_vanish_of_iso (n : ℕ) {K K' : SSet.{u}} (e : K ≅ K')
    (h : IsIso (εN R K) ∧ ∀ b, 0 < b → b < n → Subsingleton (NH R b K)) :
    IsIso (εN R K') ∧ ∀ b, 0 < b → b < n → Subsingleton (NH R b K') := by
  obtain ⟨hε, hb⟩ := h
  refine ⟨?_, fun b h1 h2 => ?_⟩
  · have := isIso_nH_of_isIso (R := R) 0 e.hom
    exact isIso_εN_of_iso R (asIso (nH R 0 e.hom)) (nH_εN R e.hom)
  · have := hb b h1 h2
    have := isIso_nH_of_isIso (R := R) b e.hom
    exact (asIso (nH R b e.hom)).symm.toLinearEquiv.toEquiv.subsingleton

end Connected

/-! ### Pullback squares -/

section Pullback

variable {P E B C : SSet.{u}} {t : P ⟶ E} {p : P ⟶ B} {r : E ⟶ C} {b : B ⟶ C}

/-- **Fibre maps of a pullback square are isomorphisms.** -/
theorem isIso_fibreMapOverBase_of_isPullback [Fibration p] [Fibration r]
    (h : IsPullback t p r b) (y : B _⦋0⦌) (y' : C _⦋0⦌) (hy : b.app _ y = y') :
    IsIso (fibreMapOverBase p r t b h.w y y' hy) := by
  subst hy
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  have hn := (Types.isPullback_iff _ _ _ _).1 (h.app n)
  refine ⟨fun x₁ x₂ hx => ?_, fun x => ?_⟩
  · apply Subtype.ext
    refine hn.2.1 x₁.1 x₂.1 ⟨congrArg Subtype.val hx, ?_⟩
    rw [(mem_fibre_iff y x₁.1).1 x₁.2, (mem_fibre_iff y x₂.1).1 x₂.2]
    rfl
  · have hx := (mem_fibre_iff (b.app _ y) x.1).1 x.2
    have hb : r.app n x.1 = b.app n ((SSet.const y : E ⟶ B).app n x.1) := by
      rw [hx]
      exact (sset_naturality_apply b _ y).symm
    obtain ⟨z, hz₁, hz₂⟩ := hn.2.2 x.1 _ hb
    refine ⟨⟨z, (mem_fibre_iff y z).2 (hz₂.trans rfl)⟩, Subtype.ext hz₁⟩

end Pullback

end StableAdams.ArithmeticFractureSquare.BKCompleteness.ProConvergence
