module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.EnrichedAdjunction.MappingSpaceIso
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.EnrichedAdjunctionNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The enriched `V ⊣ U` isomorphism is natural for `Map(V e, Z) = mapPre (V e) Z`

The `W_Ω` vocabulary uses `mapPre (V e) Z = (MapG.map (V e).op).app Z`. The `RelSmash.relMonoidal`
instance used there and the one of `VEnr` differ only in two `Prop` arguments (`IsCommMonObj sphere`
and `HasColimitsOfShape WalkingParallelPair`, syntactically identical types), and `mapPre` builds
`(V e).op` through `catToReflQuiver`. This file proves the naturality of the enriched isomorphism
`forgetSeqMapIso` in the `mapPre` vocabulary:

* `mapG_reflQuiver_op`, `mapPre_eq_mapG_app`: the reflexive-quiver opposite has the same `MapG` image
  (a `MapG.map`-level `rfl`, transported to components by `congrArg`);
* `preS f : spMap B ⟶ spMap A`, the whiskering `pre f ⋙ ev₀` typed by `spMap`, and **`mapG_eq_preS`**:
  `MapG.map f.op = preS f` (proof irrelevance of the two `Prop` instance arguments via `congr`);
* **`mapPre_eq_preS_app`**: `mapPre f Z = (preS f).app Z`, for every `f : A ⟶ B`;
* `homEquiv_symm_preS`, `mapChainV_natural_mapPre` and **`forgetSeqMapIso_natural_mapPre`**:
  `(mapPre (V e) Z).right ≫ (forgetSeqMapIso X' Z).hom = (forgetSeqMapIso X Z).hom ≫ mapSSetMapLeft e`,
  derived from the generic `comp_ihom_homEquiv_symm_pre'`;
* **`weak_mapPre_V_iff`**, **`WOmega_V_map_iff`**: `Map(V e, Z)` is weak iff `Map(e, U Z)` is, and
  hence `V e ∈ W_Ω` iff `Map(e, U Z)` is weak for every injective-fibrant level-Kan `Ω`-spectrum `Z`.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab

noncomputable section

/-- The reflexive-quiver and category-quiver opposites of `f` have the same image under `MapG`. -/
theorem mapG_reflQuiver_op {A B : SymmetricSpectrum} (f : A ⟶ B) :
    MapG.map (@Quiver.Hom.op SymmetricSpectrum (@ReflQuiver.toQuiver _ catToReflQuiver) A B f) =
      MapG.map (@Quiver.Hom.op SymmetricSpectrum CategoryStruct.toQuiver A B f) :=
  rfl

/-- `mapPre f Z` unfolded: the reflexive-quiver `MapG` component. -/
theorem mapPre_eq_mapG_refl_app {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) :
    mapPre f Z =
      (MapG.map (@Quiver.Hom.op SymmetricSpectrum (@ReflQuiver.toQuiver _ catToReflQuiver) A B f)).app Z :=
  rfl

/-- `mapPre f Z` is the category-quiver `MapG` component. -/
theorem mapPre_eq_mapG_app {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) :
    mapPre f Z = (MapG.map (@Quiver.Hom.op SymmetricSpectrum CategoryStruct.toQuiver A B f)).app Z :=
  (mapPre_eq_mapG_refl_app f Z).trans (congrArg (fun t => NatTrans.app t Z) (mapG_reflQuiver_op f))

attribute [-instance] CategoryTheory.catToReflQuiver

/-- `Map(f, -) = ev₀ ∘ pre f` as a map of `spMap`s. -/
def preS {A B : SymmetricSpectrum} (f : A ⟶ B) : spMap B ⟶ spMap A :=
  Functor.whiskerRight (pre f) (evSpectrum 0)

/-- **`MapG.map f.op = preS f`.** -/
theorem mapG_eq_preS {A B : SymmetricSpectrum} (f : A ⟶ B) :
    @Eq (spMap B ⟶ spMap A) (MapG.map f.op) (preS f) := by
  simp only [preS, Functor.comp_map, MonoidalClosed.internalHom_map, Quiver.Hom.unop_op]
  congr 1

theorem mapG_app_eq_preS_app {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) :
    (MapG.map f.op : spMap B ⟶ spMap A).app Z = (preS f).app Z :=
  congrArg (fun t : spMap B ⟶ spMap A => t.app Z) (mapG_eq_preS f)

/-- **`mapPre f Z = (preS f).app Z`.** -/
theorem mapPre_eq_preS_app {A B : SymmetricSpectrum} (f : A ⟶ B) (Z : SymmetricSpectrum) :
    mapPre f Z = (preS f).app Z :=
  (mapPre_eq_mapG_app f Z).trans (mapG_app_eq_preS_app f Z)

open VEnr

/-- Restriction along `V e` on the tensor side of `V X ⊗ F₀(-) ⊣ Map(V X, -)`. -/
theorem homEquiv_symm_preS {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (e : X' ⟶ X) {K : PointedSSet.{0}}
    (Z : SymmetricSpectrum) (g : K ⟶ (spMap (forgetSeqLeft.obj X)).obj Z) :
    ((spTensorMapAdj (forgetSeqLeft.obj X')).homEquiv K Z).symm
        (g ≫ (preS (forgetSeqLeft.map e)).app Z) =
      forgetSeqLeft.map e ▷ (freeSpectrum 0).obj K ≫
        ((spTensorMapAdj (forgetSeqLeft.obj X)).homEquiv K Z).symm g :=
  comp_ihom_homEquiv_symm_pre' (L := freeSpectrum 0) (R := evSpectrum 0)
    (X := forgetSeqLeft.obj X) (X' := forgetSeqLeft.obj X') (K := K) (E := Z)
    (freeSpectrumAdj 0) (forgetSeqLeft.map e)
    (spTensorMapAdj (forgetSeqLeft.obj X)) (spTensorMapAdj (forgetSeqLeft.obj X'))
    (preS (forgetSeqLeft.map e)) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl
    (forgetSeqLeft.map e ▷ (freeSpectrum 0).obj K) HEq.rfl g

/-- Naturality of the `K`-family bijection `mapChainV` along `Map(V e, Z)`. -/
theorem mapChainV_natural_mapPre {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (e : X' ⟶ X)
    (Z : SymmetricSpectrum) {K : SSet.{0}} (φ : K ⟶ ((spMap (forgetSeqLeft.obj X)).obj Z).right) :
    mapChainV X' Z K (φ ≫ (mapPre (forgetSeqLeft.map e) Z).right) =
      mapChainV X Z K φ ≫ StableAdams.GammaSpaceHomotopyTheory.Spectrum.mapSSetMapLeft e := by
  rw [mapPre_eq_preS_app, mapChainV_apply, mapChainV_apply, plusPEquiv_natural_right,
    homEquiv_symm_preS, vTensorEquiv_natX', StableAdams.GammaSpaceHomotopyTheory.Spectrum.homEquiv_naturality_spectrum]

/-- **Naturality of `Map(V X, Z) ≅ Map(X, U Z)` in `X`, in the `mapPre` vocabulary.** -/
theorem forgetSeqMapIso_natural_mapPre {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (e : X' ⟶ X)
    (Z : SymmetricSpectrum) :
    (mapPre (forgetSeqLeft.map e) Z).right ≫ (forgetSeqMapIso X' Z).hom =
      (forgetSeqMapIso X Z).hom ≫ StableAdams.GammaSpaceHomotopyTheory.Spectrum.mapSSetMapLeft e := by
  rw [comp_forgetSeqMapIso_hom, ← Category.id_comp (mapPre (forgetSeqLeft.map e) Z).right,
    mapChainV_natural_mapPre, ← comp_forgetSeqMapIso_hom, Category.id_comp]

/-- **`Map(V e, Z)` is weak iff `Map(e, U Z)` is.** -/
theorem weak_mapPre_V_iff {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (e : X' ⟶ X) (Z : SymmetricSpectrum) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (mapPre (forgetSeqLeft.map e) Z).right ↔
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
        (StableAdams.GammaSpaceHomotopyTheory.Spectrum.mapSSetMapLeft (F := forgetSeq.obj Z) e) := by
  have hsq := forgetSeqMapIso_natural_mapPre e Z
  have hi := StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (forgetSeqMapIso X Z).hom
  have hi' := StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (forgetSeqMapIso X' Z).hom
  have hinv := StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso (forgetSeqMapIso X Z).inv
  constructor
  · intro h
    have h1 : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
        ((forgetSeqMapIso X Z).hom ≫ StableAdams.GammaSpaceHomotopyTheory.Spectrum.mapSSetMapLeft e) := hsq ▸ h.comp hi'
    have h2 := hinv.comp h1
    rwa [Iso.inv_hom_id_assoc] at h2
  · intro h
    exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hi' (hsq ▸ hi.comp h)

/-- **`V e ∈ W_Ω` iff `Map(e, U Z)` is weak for every injective-fibrant level-Kan `Ω`-spectrum `Z`.** -/
theorem WOmega_V_map_iff {X X' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{0}} (e : X' ⟶ X) :
    WOmega (forgetSeqLeft.map e) ↔
      ∀ Z : SymmetricSpectrum, IsInjectiveFibrant Z → IsLevelKan Z → IsOmegaSpectrum Z →
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
          (StableAdams.GammaSpaceHomotopyTheory.Spectrum.mapSSetMapLeft (F := forgetSeq.obj Z) e) :=
  forall_congr' fun Z => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    weak_mapPre_V_iff e Z

end

end StableAdams.ConnectiveComplexKTheory.SymStab
