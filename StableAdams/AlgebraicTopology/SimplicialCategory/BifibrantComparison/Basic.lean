module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMapNaturality
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.SourceMap
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.HammockEnrichment
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.ReplacementWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.FrameMappingSpace
import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLift
import StableAdams.AlgebraicTopology.SimplicialNerve.UniverseLiftLocallyKan
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The bifibrant localization comparison for a general simplicial model category

The bifibrant localization comparison, for an arbitrary
`M : Type (u + 1)`, `[Category.{u} M]`, `[ModelCategory M]`, `[SimplicialCategory M]` (hom objects
in `SSet.{u}`), with the simplicial model data `D : SimplicialModelFunctionComplex.SimplicialModelData M`.

The hammock comparison `UniverseGeneralHammockComparison.HamEnrU.simplicial_model_hammock_enrichment_weak_comparison_univ2`
is used directly (at the factorizations `D.factCof`, `D.factTrivCof` of `D`); it carries
the hypotheses `[HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]`, which are
therefore hypotheses of every declaration below that uses it (the weakness of `a` and the
hammock comparison of `𝓜_cf ⊆ M`). They are not consequences of `SimplicialModelData`.

Local Kan-ness of `𝓜_cf` uses SM7 of `D`
through `MappingComplexComponents.locallyKan_McfS D`.

* `HM M = H(M, W)`, `LM M = N_hc Q H(M, W)`, `ellM M = ℓ` (the ordinary source map, `LocalizationSourceMap.ell`),
  `ellv M X = ℓ X`;
* `qIota M = Q H(I)`, `qIota_isDK`, `locI_catEquiv`, `Cx`, `isoCx` (through the original `q`, `j`);
* `aF`, `eF`, `qaF`, `qeF`, `unitU` and their Dwyer–Kan property, `bifibrant_localization_zigzag`;
* `qa`, `qaInv D`, `qi`, `cmpTail`, `cmpBif D`, `cmpBif_weak D`;
* `source_triangle`: `N(I) ≫ ℓ = ℓ_cf ≫ N_hc(Q H(I))` (strict).
-/

open CategoryTheory Limits MonoidalCategory Simplicial Opposite SimplicialCategory
  HomotopicalAlgebra MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0 StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK
  StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.MappingSpace StableAdams.SectionedFibrationClassification.CoherentMapRes

section Defs

variable (M : Type (u + 1)) [Category.{u} M] [ModelCategory M]

/-- The original weak maps of `M`. -/
abbrev WM : MorphismProperty M := weakEquivalences M

/-- `H(M, W)`. -/
abbrev HM := HCat (WM M)

/-- **`L = N_hc Q H(M, W)`.** -/
abbrev LM : SSet.{u + 1} := SimplicialNerve (QCat (HM M))

instance qLM : (LM M).Quasicategory := StandardLocalizationComparison.StdLocEq.qcat_quasicategory (HM M)

instance hcQM : (Binerve.hcNerve (QCat (HM M))).Quasicategory :=
  StandardLocalizationComparison.StdLocEq.qcat_quasicategory (HM M)

/-- **The ordinary source map `ℓ : N(M) ⟶ N_hc Q H(M, W)`.** -/
abbrev ellM : nerve M ⟶ LM M := LocalizationSourceMap.ell.{u, u + 1} (WM M)

variable {M} in
/-- The vertex `ℓ X`. -/
abbrev ellv (X : M) : (LM M) _⦋0⦌ := (ellM M).app (op ⦋0⦌) (nerveEquiv.symm X)

variable {M} in
/-- The edge `ℓ f`. -/
abbrev edL {A B : M} (f : A ⟶ B) : (LM M).Edge (ellv A) (ellv B) := (nerve.edgeMk f).map (ellM M)

variable [SimplicialCategory M]

/-- `H(𝓜_cf, W)`. -/
abbrev HC := HCat (Wc M)

instance qLC : (SimplicialNerve (QCat (HC M))).Quasicategory :=
  StandardLocalizationComparison.StdLocEq.qcat_quasicategory (HC M)

/-- The ordinary source map of `𝓜_cf`: `N(𝓜_cf) ⟶ N_hc Q H(𝓜_cf, W)`. -/
abbrev ellC : nerve (McfS M) ⟶ SimplicialNerve (QCat (HC M)) := LocalizationSourceMap.ell.{u, u + 1} (Wc M)

/-- `N(I) : N(𝓜_cf) ⟶ N(M)`. -/
abbrev nerveI : nerve (McfS M) ⟶ nerve M := LocalizedFunctorJHomotopy.nerveF.{u, u + 1} (cfι M)

/-- **`Q H(I) : Q H(𝓜_cf, W) ⥤ Q H(M, W)`.** -/
abbrev qIota : EnrichedFunctor SSet.{u + 1} (QCat (HC M)) (QCat (HM M)) :=
  qMap (enrichedMap (cfι M) rel_cfι)

omit [SimplicialCategory M] in
/-- **The source triangle commutes strictly**: `N(I) ≫ ℓ = ℓ_cf ≫ N_hc(Q H(I))`. -/
theorem source_triangle : nerveI M ≫ ellM M = ellC M ≫ CoherentNerveDwyerKanRecognition.hcF (qIota M) :=
  LocalizedFunctorJHomotopy.ell_natural (cfι M) rel_cfι

/-- `D(𝓜_cf, W)` as a Mathlib simplicial category. -/
abbrev DF := ForgetEnrichment SSet.{u + 1} (DCat (Wc M))

/-- `𝓜_cf` with its enrichment lifted to `SSet.{u + 1}`, as a Mathlib simplicial category. -/
abbrev UF := ForgetEnrichment SSet.{u + 1} (ULiftEnr (McfS M))

instance : SimplicialCategory (DF M) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{u + 1} (ForgetEnrichment SSet.{u + 1} (DCat (Wc M))))

instance : SimplicialCategory (UF M) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{u + 1}
    (ForgetEnrichment SSet.{u + 1} (ULiftEnr (McfS M))))

/-- The retained `a : H(𝓜_cf, W) ⥤ D(𝓜_cf, W)`. -/
def aF : EnrichedFunctor SSet.{u + 1} (HC M) (DF M) where
  obj X := ForgetEnrichment.of _ (show DCat (Wc M) from X)
  map X Y := aHom (Wc M) X Y
  map_id X := (aFunctor (Wc M)).map_id X
  map_comp X Y Z := (aFunctor (Wc M)).map_comp X Y Z

/-- The retained `e : 𝓜_cf ⥤ D(𝓜_cf, W)` (on the universe lift). -/
def eF : EnrichedFunctor SSet.{u + 1} (UF M) (DF M) where
  obj X := ForgetEnrichment.of _ ((eFunU (Wc M)).obj (ForgetEnrichment.to _ X))
  map X Y := (eFunU (Wc M)).map (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y)
  map_id _ := (eFunU (Wc M)).map_id _
  map_comp _ _ _ := (eFunU (Wc M)).map_comp _ _ _

/-- `Q a`. -/
abbrev qaF := qMap (aF M)
/-- `Q e`. -/
abbrev qeF := qMap (eF M)
/-- The unit `ULiftEnr 𝓜_cf ⥤ Q (ULiftEnr 𝓜_cf)`. -/
abbrev unitU := unit (UF M)

variable {M} in
/-- A bifibrant object of `M` as an object of `𝓜_cf`. -/
abbrev cfo (X : M) (hX : cfProperty M X) : McfS M := ⟨X, hX⟩

variable {M} in
/-- `Q a : Q H(𝓜_cf, W)(X, Y) ⟶ Q D(𝓜_cf, W)(X, Y)`. -/
abbrev qa (X Y : McfS M) := ProperModelDerivedPullback.Qo.map (aHom (Wc M) X Y)

variable {M} in
/-- `Q ι : Q H(𝓜_cf, W)(X, Y) ⟶ Q H(M, W)(X, Y)`. -/
abbrev qi (X Y : McfS M) := ProperModelDerivedPullback.Qo.map (homMap (cfι M) rel_cfι X Y)

end Defs

/-! ### Data-dependent constructions -/

section Data

variable {M : Type (u + 1)} [Category.{u} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M)

include D

/-- `𝓜_cf` is locally Kan (SM7 of `D`). -/
theorem kan_cf (X Y : McfS M) : SSet.KanComplex (sHom X Y) := MappingComplexComponents.locallyKan_McfS D X Y

/-- The universe lift of `𝓜_cf` is locally Kan. -/
theorem kan_UF (a b : UF M) : SSet.KanComplex (sHom a b : SSet.{u + 1}) :=
  CoherentNerveUniverseLift.ulift_locallyKan.{u, u + 1} (C := McfS M) (kan_cf D) (ForgetEnrichment.to _ a)
    (ForgetEnrichment.to _ b)

theorem qeF_isDK : IsDKEquivalence (qeF M) := by
  have hw : ∀ a b : QCat (UF M), SSetW.IsWeakEquivalence ((qeF M).map a b) := fun a b =>
    SingularRealizationWeakEquivalence.qo_weak _ (weak_eFun D (show McfS M from a) (show McfS M from b))
  exact isDKEquivalence_of_weak hw fun y => ⟨y, rfl⟩

omit D in
theorem unitU_isDK : IsDKEquivalence (unitU M) :=
  isDKEquivalence_of_weak (fun a b => unit_weak a b) fun y => ⟨y, rfl⟩

/-- The bifibrant replacement `C X = R Q X` of `X`, as an object of `𝓜_cf`. -/
abbrev Cx (X : M) : McfS M := (CrepCf D.factCof D.factTrivCof).obj X

/-- **Every object of `π₀ Q H(M, W)` is isomorphic to its bifibrant replacement**, through the
original arrows `X ←q Q X →j R Q X`. -/
def isoCx (X : M) :
    toPi0 (toQ (show HM M from (Cx D X).obj)) ≅ toPi0 (toQ (show HM M from X)) :=
  have hj : WM M (j D.factTrivCof ((Q D.factCof).obj X)) := (j_trivialCofibration _ _).2
  have hq : WM M (q D.factCof X) := (q_trivialFibration _ _).2
  (@asIso _ _ _ _ (mk0 (LocalizedFunctorJHomotopy.qv.{u, u + 1} (W := WM M)
      (j D.factTrivCof ((Q D.factCof).obj X)))) (LocalizedFunctorJHomotopy.isIso_mk0_qv _ hj)).symm ≪≫
    @asIso _ _ _ _ (mk0 (LocalizedFunctorJHomotopy.qv.{u, u + 1} (W := WM M) (q D.factCof X)))
      (LocalizedFunctorJHomotopy.isIso_mk0_qv _ hq)

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

/-- The simplicial-model hammock enrichment weak comparison for `D` (at the
factorizations of `D`). -/
theorem hammock_enrichment :
    type_of% (simplicial_model_hammock_enrichment_weak_comparison_univ2
      (M := M) D.factCof D.factTrivCof D) :=
  simplicial_model_hammock_enrichment_weak_comparison_univ2 (M := M) D.factCof D.factTrivCof D

theorem qa_weak (X Y : McfS M) : SSetW.IsWeakEquivalence (qa X Y) :=
  SingularRealizationWeakEquivalence.qo_weak _ (weak_aHom D.factCof D.factTrivCof D X Y)

theorem qi_weak (X Y : McfS M) : SSetW.IsWeakEquivalence (qi X Y) :=
  SingularRealizationWeakEquivalence.qo_weak _ ((hammock_enrichment D).2.2.2.2.2.2.2.2.2.1 X Y)

theorem qIota_weak (a b : QCat (HC M)) : SSetW.IsWeakEquivalence ((qIota M).map a b) :=
  qi_weak D (show McfS M from a) (show McfS M from b)

/-- **`Q H(I)` is a Dwyer–Kan equivalence.** -/
theorem qIota_isDK : IsDKEquivalence (qIota M) :=
  ⟨qIota_weak D, pi0Map_full (qIota_weak D), pi0Map_faithful (qIota_weak D),
    ⟨fun y => ⟨toPi0 (toQ (show HC M from Cx D (show M from y))),
      ⟨isoCx D (show M from y)⟩⟩⟩⟩

/-- **`L I` is a categorical equivalence.** -/
theorem locI_catEquiv :
    StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (CoherentNerveDwyerKanRecognition.hcF (qIota M)) ∧ StableAdams.SectionedFibrationClassification.CET.T2 (CoherentNerveDwyerKanRecognition.hcF (qIota M)) :=
  CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence (qIota M) (qIota_isDK D)

theorem qaF_isDK : IsDKEquivalence (qaF M) := by
  have hw : ∀ a b : QCat (HC M), SSetW.IsWeakEquivalence ((qaF M).map a b) :=
    fun a b => qa_weak D (show McfS M from a) (show McfS M from b)
  exact isDKEquivalence_of_weak hw fun y => ⟨y, rfl⟩

/-- **The bifibrant comparison diagram consists of categorical equivalences**:
`𝓜_cf --η--> Q 𝓜_cf --Q e--> Q D(𝓜_cf, W) <--Q a-- Q H(𝓜_cf, W) --Q H(I)--> Q H(M, W)`, after the
coherent nerve, and `N_hc(ULiftEnr 𝓜_cf) ≅ N_hc 𝓜_cf`. -/
theorem bifibrant_localization_zigzag :
    (haveI := kan_UF D;
      StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (CoherentNerveDwyerKanRecognition.hcF (unitU M)) ∧ StableAdams.SectionedFibrationClassification.CET.T2 (CoherentNerveDwyerKanRecognition.hcF (unitU M))) ∧
    (haveI := kan_UF D;
      StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (CoherentNerveDwyerKanRecognition.hcF (qeF M)) ∧ StableAdams.SectionedFibrationClassification.CET.T2 (CoherentNerveDwyerKanRecognition.hcF (qeF M))) ∧
    (StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (CoherentNerveDwyerKanRecognition.hcF (qaF M)) ∧ StableAdams.SectionedFibrationClassification.CET.T2 (CoherentNerveDwyerKanRecognition.hcF (qaF M))) ∧
    (StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (CoherentNerveDwyerKanRecognition.hcF (qIota M)) ∧
      StableAdams.SectionedFibrationClassification.CET.T2 (CoherentNerveDwyerKanRecognition.hcF (qIota M))) ∧
    Nonempty (SimplicialNerve (UF M) ≅ SimplicialNerve (McfS M)) :=
  haveI := kan_UF D
  ⟨CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ unitU_isDK,
    CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ (qeF_isDK D),
    CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _ (qaF_isDK D), locI_catEquiv D,
    ⟨CoherentNerveUniverseLift.ulNerveIso.{u, u + 1} (McfS M)⟩⟩

end Data

end StableAdams.GammaSpaceHomotopyTheory.BifibrantLocalizationComparison
