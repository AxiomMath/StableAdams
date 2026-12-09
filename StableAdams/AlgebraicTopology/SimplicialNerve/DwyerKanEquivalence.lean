module

public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.PathFactorization
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.EnrichedHomComparison
import StableAdams.AlgebraicTopology.SimplicialNerve.EquivalenceEdgeComponentIso
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FullyFaithfulEssSurj
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Locally Kan Dwyer–Kan maps give categorical equivalences of coherent nerves

Let `F : C → D` be an enriched functor between locally Kan simplicial categories (Mathlib
`SimplicialCategory`, objects and homs in one universe `u`), weak on every actual hom complex and
essentially surjective on component categories (`(HammockEnrichmentDwyerKan.DK.pi0Map F).EssSurj`). With
`X = N_hc C = SimplicialNerve C`, `Y = N_hc D` (quasicategories, `CoherentHorn.simplicialNerve_quasicategory`)
and `f = N_hc F` the actual postcomposition map (`DiscreteHc.hcMap F`):

* the specified natural comparison `κ : C(x, y) → Map^R_X(x, y)` is weak and strictly natural for `F`,
  so `f` is weak on every actual right mapping space (both conventions);
* component-isomorphism vertices are exactly the equivalence edges (`isIso_mk0_iff_isEquivEdge`:
  forward via the two actual inverse triangles of `StandardLocalizationComparison.CohNerve.tri_of_edge`, backward via the
  actual edge `σ({0,2} ⊆ {0,1,2})` of every triangle `σ`), so `h₂ f` is essentially surjective;
* the literal path factorization `f = i ≫ p` has `p` an actual trivial Kan fibration (the
  higher-boundary obstruction is the proved `endpoint_boundary_extension_weak`; no premise is assumed);
* there is `g : Y → X` with actual `J`-homotopies `g f ≃ 1`, `f g ≃ 1`; for every quasicategory `D'`
  precomposition `f^* : D'^Y → D'^X` has inverse `g^*` up to actual `J`-homotopies of the full functor
  `∞`-categories (compatible with postcomposition), `f` is a categorical equivalence
  (`JInv.IsCatEquivJ`), and satisfies all four functor-core tests (`CET.T1`–`CET.T4`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.JInv
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK SSet

/-- **Locally Kan Dwyer–Kan recognition** (`locally-kan-dk-coherent-nerve-recognition`). -/
theorem locally_kan_dk_coherent_nerve_recognition {C D : Type u} [Category.{u} C] [SimplicialCategory C]
    [Category.{u} D] [SimplicialCategory D]
    [∀ a b : C, KanComplex (sHom a b : SSet.{u})] [∀ a b : D, KanComplex (sHom a b : SSet.{u})]
    (F : EnrichedFunctor SSet.{u} C D)
    (hw : ∀ a b : C, SSetW.IsWeakEquivalence (F.map a b)) (hes : (pi0Map F).EssSurj) :
    -- the specified comparison `κ`: weak and strictly natural, hence `N_hc F` weak on `Map^R`
    (∀ x y : (SimplicialNerve C) _⦋0⦌,
      SSetW.IsWeakEquivalence (Univ.CoherentCmpU.kappa (O := C) x y) ∧
      F.map (CoherentMapRes.vo x) (CoherentMapRes.vo y) ≫
          Univ.CoherentCmpU.kappa (O := D) (CoherentMapRes.Hv F x) (CoherentMapRes.Hv F y) =
        Univ.CoherentCmpU.kappa (O := C) x y ≫ CoherentMapRes.rmapPost (hcF F) x y ∧
      SSetW.IsWeakEquivalence (CoherentMapRes.rmapPost (hcF F) x y) ∧
      SSetW.IsWeakEquivalence (OrdJoin.mapR (hcF F) x y)) ∧
    -- component-isomorphism vertices are exactly the equivalence edges (both categories)
    (∀ {a b : C} (v : (sHom a b : SSet.{u}) _⦋0⦌), IsIso (mk0 v) ↔
      IsEquivEdge (E ((homEquiv' a b).symm v))) ∧
    (∀ {a b : D} (v : (sHom a b : SSet.{u}) _⦋0⦌), IsIso (mk0 v) ↔
      IsEquivEdge (E ((homEquiv' a b).symm v))) ∧
    -- essential surjectivity of `h₂ (N_hc F)`
    (∀ y : (SimplicialNerve D) _⦋0⦌, ∃ x : (SimplicialNerve C) _⦋0⦌,
      Nonempty ((Truncated.HomotopyCategory₂.mk ((hcF F).app _ x) : h2 (SimplicialNerve D)) ≅
        Truncated.HomotopyCategory₂.mk y)) ∧
    -- the literal path factorization: `p` is an actual trivial Kan fibration, `i ≫ p = N_hc F`
    ((MorphismProperty.monomorphisms SSet.{u}).rlp (pp (hcF F)) ∧
      SSet.modelCategoryQuillen.J.rlp (pp (hcF F)) ∧ SSetW.IsWeakEquivalence (pp (hcF F))) ∧
    pi (hcF F) ≫ pp (hcF F) = hcF F ∧
    -- the actual `J`-inverse and the full functor `∞`-category consequence
    (∃ (g : SimplicialNerve D ⟶ SimplicialNerve C) (A : JHomotopy (g ≫ hcF F) (𝟙 _))
        (B : JHomotopy (hcF F ≫ g) (𝟙 _)),
      ∀ (D' : SSet.{u}) [D'.Quasicategory],
        (Fun (SimplicialNerve D) D').Quasicategory ∧ (Fun (SimplicialNerve C) D').Quasicategory ∧
        Nonempty (JHomotopy (pre D' (hcF F) ≫ pre D' g) (𝟙 (Fun (SimplicialNerve D) D'))) ∧
        Nonempty (JHomotopy (pre D' g ≫ pre D' (hcF F)) (𝟙 (Fun (SimplicialNerve C) D'))) ∧
        ∀ {D'' : SSet.{u}} (φ : D' ⟶ D''),
          (post φ (SimplicialNerve D) ▷ J.{u}) ≫ tr D'' A.H = tr D' A.H ≫ post φ (SimplicialNerve D) ∧
          (post φ (SimplicialNerve C) ▷ J.{u}) ≫ tr D'' B.H = tr D' B.H ≫ post φ (SimplicialNerve C)) ∧
    IsCatEquivJ (hcF F) ∧ CET.T1 (hcF F) ∧ CET.T2 (hcF F) ∧ CET.T3 (hcF F) ∧ CET.T4 (hcF F) := by
  have hW : ∀ x y : (SimplicialNerve C) _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR (hcF F) x y) :=
    fun x y => (mapR_hcMap_weak F hw x y).2
  have hE := hcMap_essSurj F hes
  obtain ⟨hp, -, -, -, hpi⟩ := qcat_ff_es_jInverse (hcF F) hW hE
  refine ⟨fun x y => ⟨Univ.CoherentCmpU.kappa_weq (O := C) x y,
      Univ.CoherentCmpU.kappa_natural (O := C) x y F, mapR_hcMap_weak F hw x y⟩,
    fun v => isIso_mk0_iff_isEquivEdge v, fun v => isIso_mk0_iff_isEquivEdge v, hE, hp, hpi,
    qcat_ff_es_categorical_equivalence (hcF F) hW hE⟩

/-- **Dwyer–Kan form**: a Dwyer–Kan equivalence (`HammockEnrichmentDwyerKan.DK.IsDKEquivalence`) between locally Kan
simplicial categories induces a categorical equivalence of coherent nerves, with the full functor
`∞`-category consequence. -/
theorem isCatEquivJ_hcMap_of_isDKEquivalence {C D : Type u} [Category.{u} C] [SimplicialCategory C]
    [Category.{u} D] [SimplicialCategory D]
    [∀ a b : C, KanComplex (sHom a b : SSet.{u})] [∀ a b : D, KanComplex (sHom a b : SSet.{u})]
    (F : EnrichedFunctor SSet.{u} C D) (hF : IsDKEquivalence F) :
    IsCatEquivJ (hcF F) ∧ CET.T2 (hcF F) :=
  let h := locally_kan_dk_coherent_nerve_recognition F hF.1 hF.2.2.2
  ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveDwyerKanRecognition
