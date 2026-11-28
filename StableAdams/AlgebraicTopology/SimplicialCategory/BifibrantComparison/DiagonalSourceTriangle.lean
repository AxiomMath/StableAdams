module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.ReplacementArrows
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.PiZeroMapVertex
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HomEquivDegeneracy
public import StableAdams.AlgebraicTopology.SimplicialNerve.OrdinaryNerveMapNaturality
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.MappingSpace.StringPrismComposition

@[expose] public section

/-!
# The `D`-side source triangle under `𝓜_cf`

For a simplicial model category `M` (`M : Type (u + 1)`, `Category.{u} M`), with `𝓜_cf = McfS M`
and its universe lift `UF M`:

* `uOf : 𝓜_cf ⥤ UF M`, the identity on objects, lifting the vertices of the mapping complexes
  (`uPt`);
* `a_e_points`: `a` and `e` agree on the points of ordinary arrows;
* `d_functor_eq`: the two ordinary functors `𝓜_cf ⥤ Q D(𝓜_cf, W)`, through `H(𝓜_cf, W)` and
  through `UF M`, are equal;
* `d_source_triangle`: `ℓ_cf ≫ N_hc(Q a) = N(uOf) ≫ (N UF → N_hc UF) ≫ N_hc(η) ≫ N_hc(Q e)`, an
  equality of simplicial maps.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SimplicialCategory HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0
  StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

section NoData

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M]

variable [SimplicialCategory M]

/-! ### The `D`-side source triangle -/

lemma eHomEquiv_natural {X Y : McfS M} (f : X ⟶ Y) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (sHom X Y).map θ ((eHomEquiv SSet.{u} f).app n PUnit.unit) =
      (eHomEquiv SSet.{u} f).app m PUnit.unit :=
  (ConcreteCategory.congr_hom ((eHomEquiv SSet.{u} f).naturality θ) PUnit.unit).symm

/-- A vertex `f ∈ 𝓜(X, Y)` as a point of the lifted hom `ULift 𝓜(X, Y)`. -/
def uPt {X Y : McfS M} (f : X ⟶ Y) :
    𝟙_ SSet.{u + 1} ⟶ SSet.uliftFunctor.{u + 1, u}.obj (sHom X Y) where
  app n := TypeCat.ofHom fun _ => ULift.up ((eHomEquiv SSet.{u} f).app n PUnit.unit)
  naturality n m θ := by
    ext x
    exact congrArg ULift.up (eHomEquiv_natural f θ).symm

variable (M) in
/-- **The ordinary functor `𝓜_cf ⥤ ULiftEnr 𝓜_cf`** (identity on objects, vertices lifted). -/
def uOf : McfS M ⥤ UF M where
  obj X := ForgetEnrichment.of _ (show ULiftEnr (McfS M) from X)
  map {X Y} f := ForgetEnrichment.homOf _ (uPt f)
  map_id X := by
    rw [← ForgetEnrichment.homOf_eId]
    congr 1
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change ULift.up ((eHomEquiv SSet.{u} (𝟙 X)).app n PUnit.unit) =
      ULift.up ((eId SSet.{u} X).app n PUnit.unit)
    rw [eHomEquiv_id]
  map_comp {X Y Z} f g := by
    refine Eq.trans ?_ (ForgetEnrichment.homOf_comp (W := SSet.{u + 1})
      (X := show ULiftEnr (McfS M) from X) (Y := show ULiftEnr (McfS M) from Y)
      (Z := show ULiftEnr (McfS M) from Z) (uPt f) (uPt g)).symm
    congr 1
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change ULift.up ((eHomEquiv SSet.{u} (f ≫ g)).app n PUnit.unit) =
      ULift.up ((eComp SSet.{u} X Y Z).app n
        ((eHomEquiv SSet.{u} f).app n PUnit.unit, (eHomEquiv SSet.{u} g).app n PUnit.unit))
    rw [eHomEquiv_comp]
    rfl

/-- `N(F)` for an ordinary functor from `𝓜_cf`. -/
def nerveG {B : Type (u + 1)} [Category.{u + 1} B] (F : McfS M ⥤ B) : nerve (McfS M) ⟶ nerve B where
  app _ := TypeCat.ofHom fun x => x ⋙ F
  naturality _ _ _ := rfl

lemma eHomEquiv_app' {X Y : McfS M} (f : X ⟶ Y) (n : ℕ) :
    (eHomEquiv SSet.{u} f).app (op ⦋n⦌) PUnit.unit = (degF n).map f := by
  rw [degF_map]
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{u} f) (toZeroD n).op PUnit.unit
  exact h

/-- **`a` and `e` agree on the points of ordinary arrows.** -/
lemma a_e_points {X Y : McfS M} (f : X ⟶ Y) :
    eHomEquiv SSet.{u + 1} ((toH0 (Wc M)).map f) ≫ aHom (Wc M) X Y =
      uPt f ≫ eHom (Wc M) X Y := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  obtain ⟨⟨n⟩⟩ := n
  change aApp (Wc M) n ((eHomEquiv SSet.{u + 1} ((toH0 (Wc M)).map f)).app (op ⦋n⦌) x) =
    eApp (Wc M) n ((eHomEquiv SSet.{u} f).app (op ⦋n⦌) PUnit.unit)
  rw [NerveToCoherentNaturality.eHomEquiv_app, eHomEquiv_app']
  refine Eq.trans ?_ (a_e_agree (Wc M) n f)
  congr 1
  change RWord.restrict (toZeroD n) _ = _
  congr 1
  exact MappingComplexComponents.HammockDK.vert_hCat (W := Wc M) ((toH0 (Wc M)).map f)

variable (M) in
/-- **The two ordinary functors `𝓜_cf ⥤ Q D(𝓜_cf, W)` agree**: `Q a ∘ η ∘ toH0 = Q e ∘ η ∘ uOf`. -/
theorem d_functor_eq :
    toH0 (Wc M) ⋙ NerveToCoherentNaturality.underlying (unit (HC M)) ⋙ NerveToCoherentNaturality.underlying (qaF M) =
      uOf M ⋙ NerveToCoherentNaturality.underlying (unitU M) ⋙ NerveToCoherentNaturality.underlying (qeF M) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun X Y f => ?_
  refine Eq.trans ?_ (show (uOf M ⋙ NerveToCoherentNaturality.underlying (unitU M) ⋙ NerveToCoherentNaturality.underlying (qeF M)).map f =
    𝟙 _ ≫ (uOf M ⋙ NerveToCoherentNaturality.underlying (unitU M) ⋙ NerveToCoherentNaturality.underlying (qeF M)).map f ≫ 𝟙 _ by
      rw [Category.id_comp, Category.comp_id])
  apply (eHomEquiv SSet.{u + 1}).injective
  change eHomEquiv SSet.{u + 1} ((NerveToCoherentNaturality.underlying (qaF M)).map
      ((NerveToCoherentNaturality.underlying (unit (HC M))).map ((toH0 (Wc M)).map f))) =
    eHomEquiv SSet.{u + 1} ((NerveToCoherentNaturality.underlying (qeF M)).map
      ((NerveToCoherentNaturality.underlying (unitU M)).map ((uOf M).map f)))
  rw [NerveToCoherentNaturality.eHomEquiv_underlying, NerveToCoherentNaturality.eHomEquiv_underlying, NerveToCoherentNaturality.eHomEquiv_underlying,
    NerveToCoherentNaturality.eHomEquiv_underlying]
  change (eHomEquiv SSet.{u + 1} ((toH0 (Wc M)).map f) ≫ η.app _) ≫ ProperModelDerivedPullback.Qo.map (aHom (Wc M) X Y) =
    (uPt f ≫ η.app _) ≫ ProperModelDerivedPullback.Qo.map (eHom (Wc M) X Y)
  have e1 := η.naturality (aHom (Wc M) X Y)
  have e2 := η.naturality (eHom (Wc M) X Y)
  have e3 := a_e_points f
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have k1 := congrArg (fun φ => φ.app n ((eHomEquiv SSet.{u + 1} ((toH0 (Wc M)).map f)).app n x)) e1
  have k2 := congrArg (fun φ => φ.app n ((uPt f).app n x)) e2
  have k3 := congrArg (fun φ => (η.app (dHom (Wc M) X Y)).app n (φ.app n x)) e3
  exact k1.symm.trans (k3.trans k2)

variable (M) in
/-- **The `D`-side source triangle under `𝓜_cf` commutes strictly**:
`ℓ_cf ≫ N_hc(Q a) = N(uOf) ≫ (N UF → N_hc UF) ≫ N_hc(η) ≫ N_hc(Q e)`. -/
theorem d_source_triangle :
    ellC M ≫ CoherentNerveDwyerKanRecognition.hcF (qaF M) =
      nerveG (uOf M) ≫ MappingComplexComponents.nerveToCoherent (UF M) ≫ CoherentNerveDwyerKanRecognition.hcF (unitU M) ≫ CoherentNerveDwyerKanRecognition.hcF (qeF M) := by
  have h1 := NerveToCoherentNaturality.nerveToCoherent_natural (unit (HC M))
  have h2 := NerveToCoherentNaturality.nerveToCoherent_natural (qaF M)
  have h3 := NerveToCoherentNaturality.nerveToCoherent_natural (unitU M)
  have h4 := NerveToCoherentNaturality.nerveToCoherent_natural (qeF M)
  change nerveG (toH0 (Wc M)) ≫ (MappingComplexComponents.nerveToCoherent (HC M) ≫ CoherentNerveDwyerKanRecognition.hcF (unit (HC M))) ≫
    CoherentNerveDwyerKanRecognition.hcF (qaF M) = _
  rw [← h1, Category.assoc, ← h2, ← reassoc_of% h3, ← h4]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
  congr 1
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change x ⋙ (toH0 (Wc M) ⋙ NerveToCoherentNaturality.underlying (unit (HC M)) ⋙ NerveToCoherentNaturality.underlying (qaF M)) =
    x ⋙ (uOf M ⋙ NerveToCoherentNaturality.underlying (unitU M) ⋙ NerveToCoherentNaturality.underlying (qeF M))
  rw [d_functor_eq]

/-- The vertex `w(f) = η(e(f))` of `Q D(𝓜_cf, W)(X, Y)`. -/
abbrev wv {X Y : McfS M} (f : (sHom X Y : SSet.{u}) _⦋0⦌) :
    (ProperModelDerivedPullback.Qo.obj (dHom (Wc M) X Y)) _⦋0⦌ :=
  (η.app _).app _ ((eHom (Wc M) X Y).app _ (ULift.up f))

end NoData

section Data

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelFunctionComplex.SimplicialModelData M)

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
lemma pi0Map_mk0 {O P : Type (u + 1)} [EnrichedCategory SSet.{u + 1} O] [EnrichedCategory SSet.{u + 1} P]
    (F : EnrichedFunctor SSet.{u + 1} O P) {a b : O} (v : (EnrichedCategory.Hom a b : SSet.{u + 1}) _⦋0⦌) :
    (pi0Map F).map (mk0 v) = mk0 ((F.map a b).app _ v) := rfl

open StableAdams.SectionedFibrationClassification.StrPrism StableAdams.SectionedFibrationClassification.FreeChain StableAdams.SectionedFibrationClassification.Univ.CohCmpU
  StableAdams.SectionedFibrationClassification.Univ.CoherentCmpU

end Data

end StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison
