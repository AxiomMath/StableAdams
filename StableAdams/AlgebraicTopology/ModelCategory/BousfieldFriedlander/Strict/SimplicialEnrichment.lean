module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TensorCotensor
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict model of sequential spectra as a simplicial model category

The strict model of sequential spectra, packaged in the simplicial model
convention `SimplicialModelFunctionComplex.SimplicialModelData`:

* `spectrumSimplicial`: the `SSet`-enriched ordinary category structure on sequential spectra with
  hom objects `Map(E, F)` (`Spectrum.mapSSet`), composition `Spectrum.comp` and identities
  `Spectrum.idMap`; arrows are the `0`-simplices (`Spectrum.unitHomEquiv`);
* `sHomFunctor_obj_map`, `sHomFunctor_map_app`: its hom bifunctor is `mapSSetBifunctor`;
* `tensorSHomAdj : tensorBif ⊣₂ sHomFunctor`, the SM7 statement `mappingArrow'` and the unit
  isomorphism `tensorUnitIso : E ⊗ Δ[0] ≅ E`: the inputs of the
  `SimplicialModelFunctionComplex.SimplicialModelData` of the strict model (`simplicialModelData`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite MonoidalCategory
  SimplicialCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial

open PtSSet Spectrum

/-- The `SSet`-enrichment of sequential spectra by `Map(E, F)`. -/
@[instance_reducible]
def spectrumEnriched : EnrichedCategory SSet.{u} Spectrum.{u} where
  Hom E F := mapSSet E F
  id E := idMap E
  comp E F G := comp E F G
  id_comp E F := Spectrum.id_comp E F
  comp_id E F := Spectrum.comp_id E F
  assoc E F G H := comp_assoc E F G H

/-- **The simplicial category of sequential spectra.** -/
@[instance_reducible]
noncomputable def spectrumSimplicial : SimplicialCategory Spectrum.{u} where
  toEnrichedCategory := spectrumEnriched
  homEquiv {E F} := (unitHomEquiv E F).symm
  homEquiv_id E := rfl
  homEquiv_comp f g := by
    apply (unitHomEquiv _ _).injective
    have h : (λ_ (𝟙_ SSet.{u})).inv ≫ ((unitHomEquiv _ _).symm f ⊗ₘ (unitHomEquiv _ _).symm g) =
        CartesianMonoidalCategory.lift ((unitHomEquiv _ _).symm f) ((unitHomEquiv _ _).symm g) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Equiv.apply_symm_apply, ← Category.assoc, h]
    refine Eq.trans ?_ (unitHomEquiv_comp _ _ _ _ _).symm
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

attribute [local instance] spectrumSimplicial

lemma sHom_eq (E F : Spectrum.{u}) : sHom E F = mapSSet E F := rfl

/-- The hom bifunctor's covariant action is postcomposition. -/
lemma sHomFunctor_obj_map (E : Spectrum.{u}) {F F' : Spectrum.{u}} (h : F ⟶ F') :
    ((sHomFunctor Spectrum.{u}).obj (op E)).map h = mapSSetMapRight h := by
  ext m φ
  apply Subtype.ext
  funext n
  apply MapFam.ext
  funext k α
  rfl

/-- The hom bifunctor's contravariant action is precomposition. -/
lemma sHomFunctor_map_app {E E' : Spectrum.{u}} (e : E' ⟶ E) (F : Spectrum.{u}) :
    ((sHomFunctor Spectrum.{u}).map e.op).app F = mapSSetMapLeft e := by
  ext m φ
  apply Subtype.ext
  funext n
  apply MapFam.ext
  funext k α
  rfl

/-! ### The parametrized adjunction with the hom bifunctor -/

/-- `E ⊗ - ⊣ sHom(E, -)`. -/
noncomputable def tensorSHomAdj₁ (E : Spectrum.{u}) :
    tensorRight E ⊣ (sHomFunctor Spectrum.{u}).obj (op E) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ => homEquiv
      homEquiv_naturality_left_symm := fun h g => RelativeCategoryHammocks.SpEnr.homEquiv_symm_naturality h g
      homEquiv_naturality_right := fun f h => by
        rw [sHomFunctor_obj_map]; exact homEquiv_naturality_right f h }

/-- **The tensor/enrichment parametrized adjunction** for the simplicial category structure. -/
noncomputable def tensorSHomAdj : tensorBif.{u} ⊣₂ sHomFunctor Spectrum.{u} :=
  ParametrizedAdjunction.mk' tensorSHomAdj₁ (fun {_ _} e {_ _} g => by
    simp only [tensorSHomAdj₁, Adjunction.mkOfHomEquiv_homEquiv]
    rw [sHomFunctor_map_app]; exact homEquiv_naturality_spectrum e g)

section Model

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.categoryWithWeakEquivalences
  StrictSequentialSpectrumModel.StrictModel.categoryWithFibrations StrictSequentialSpectrumModel.StrictModel.categoryWithCofibrations

attribute [local instance] KanQuillen.modelCategory

/-- The mapping-complex axiom for any bifunctor `G` with a parametrized adjunction
`tensorBif ⊣₂ G`: for a strict cofibration `i` and a level fibration `p`, the mapping-complex
arrow is a Kan fibration, and a weak equivalence if `i` or `p` is level weak. -/
theorem mappingArrow' {G : Spectrum.{u}ᵒᵖ ⥤ Spectrum.{u} ⥤ SSet.{u}} (adj : tensorBif.{u} ⊣₂ G)
    {E F X Y : Spectrum.{u}} (i : E ⟶ F) (hi : IsStrictCofibration i)
    (p : X ⟶ Y) (hp : IsLevelFibration p) (sq : G.PullbackObjObj i p) :
    SimplicialModelFunctionComplex.IsKanFibration sq.π ∧
      (IsLevelWeakEquivalence i ∨ IsLevelWeakEquivalence p → SSetW.IsWeakEquivalence sq.π) := by
  have lift : ∀ {A B : SSet.{u}} (m : A ⟶ B), HasLiftingProperty m sq.π ↔
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout tensorBif i m).ι p :=
    fun m => (adj.hasLiftingProperty_iff _ sq).symm
  constructor
  · have : fibrations SSet.{u} sq.π := by
      rw [← rlp_eq_of_wfs (trivialCofibrations SSet.{u}) (fibrations SSet.{u})]
      intro A B m hm
      obtain ⟨hm1, hm2⟩ := (mem_trivialCofibrations_iff m).1 hm
      have : Mono m := (SSet.modelCategoryQuillen.cofibration_iff m).1 hm1
      rw [lift]
      obtain ⟨h1, h2⟩ := pushoutProduct i hi m (Functor.PushoutObjObj.ofHasPushout tensorBif i m)
      exact StrictSequentialSpectrumModel.StrictModel.lift_trivCof_fib _ p
        ⟨h1, h2 (Or.inr ((KanQuillen.weakEquivalence_iff m).1 hm2))⟩ hp
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 ((HomotopicalAlgebra.fibration_iff _).2 this)
  · intro hw
    have : trivialFibrations SSet.{u} sq.π := by
      rw [← rlp_eq_of_wfs (cofibrations SSet.{u}) (trivialFibrations SSet.{u})]
      intro A B m hm
      have : Cofibration m := (HomotopicalAlgebra.cofibration_iff m).2 hm
      have : Mono m := (SSet.modelCategoryQuillen.cofibration_iff m).1 this
      rw [lift]
      obtain ⟨h1, h2⟩ := pushoutProduct i hi m (Functor.PushoutObjObj.ofHasPushout tensorBif i m)
      rcases hw with hw | hw
      · exact StrictSequentialSpectrumModel.StrictModel.lift_trivCof_fib _ p ⟨h1, h2 (Or.inl hw)⟩ hp
      · exact StrictSequentialSpectrumModel.StrictModel.lift_cof_trivFib _ p h1 ⟨hp, hw⟩
    obtain ⟨-, h⟩ := (mem_trivialFibrations_iff _).1 this
    exact (KanQuillen.weakEquivalence_iff _).1 h

end Model

/-! ### The unit isomorphism `E ⊗ Δ[0] ≅ E` -/

lemma unitHomEquiv_comp_right {E F F' : Spectrum.{u}} (g : 𝟙_ SSet.{u} ⟶ mapSSet E F)
    (h : F ⟶ F') : unitHomEquiv E F' (g ≫ mapSSetMapRight h) = unitHomEquiv E F g ≫ h := rfl

lemma unitHomEquiv_comp_left {E E' F : Spectrum.{u}} (g : 𝟙_ SSet.{u} ⟶ mapSSet E F)
    (e : E' ⟶ E) : unitHomEquiv E' F (g ≫ mapSSetMapLeft e) = e ≫ unitHomEquiv E F g := rfl

/-- `Hom(E ⊗ Δ[0], F) ≃ Hom(E, F)`. -/
noncomputable def unitEquiv (E F : Spectrum.{u}) : (tensor E (𝟙_ SSet.{u}) ⟶ F) ≃ (E ⟶ F) :=
  homEquiv.trans (unitHomEquiv E F)

lemma unitEquiv_comp {E F F' : Spectrum.{u}} (f : tensor E (𝟙_ SSet.{u}) ⟶ F) (h : F ⟶ F') :
    unitEquiv E F' (f ≫ h) = unitEquiv E F f ≫ h := by
  simp only [unitEquiv, Equiv.trans_apply, homEquiv_naturality_right, unitHomEquiv_comp_right]

lemma unitEquiv_tensorMapLeft {E E' F : Spectrum.{u}} (e : E' ⟶ E)
    (f : tensor E (𝟙_ SSet.{u}) ⟶ F) :
    unitEquiv E' F (tensorMapLeft e _ ≫ f) = e ≫ unitEquiv E F f := by
  simp only [unitEquiv, Equiv.trans_apply, homEquiv_naturality_spectrum, unitHomEquiv_comp_left]

/-- **The unit isomorphism** `E ⊗ Δ[0] ≅ E`. -/
noncomputable def tensorUnitIso (E : Spectrum.{u}) : tensor E (𝟙_ SSet.{u}) ≅ E where
  hom := (unitEquiv E E).symm (𝟙 E)
  inv := unitEquiv E _ (𝟙 _)
  hom_inv_id := by
    apply (unitEquiv E _).injective
    rw [unitEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← unitEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

lemma tensorUnitIso_naturality {E E' : Spectrum.{u}} (e : E ⟶ E') :
    tensorMapLeft e _ ≫ (tensorUnitIso E').hom = (tensorUnitIso E).hom ≫ e := by
  apply (unitEquiv E _).injective
  rw [unitEquiv_tensorMapLeft, unitEquiv_comp]
  simp [tensorUnitIso]

end StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial
