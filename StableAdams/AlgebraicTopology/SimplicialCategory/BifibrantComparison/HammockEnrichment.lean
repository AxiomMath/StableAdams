module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.BifibrantReplacement
public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanEquivalence
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.DiagonalComparison
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.ConstantDegeneracyBarReduction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalHomotopyInvariance
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.IdentityRoof
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.LevelwiseWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.ConstantDegeneracyWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.HammockWordReduction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The hammock enrichment comparison at separate universes

For a simplicial model category `M : Type u` with `Category.{v} M` (hypotheses `ModelCategory M`,
`HasColimitsOfSize.{0, 0} M`, `HasLimitsOfSize.{0, 0} M`, `SimplicialCategory M`, `ffd₁`, `ffd₂`,
`D : SimplicialModelData M`), the retained maps of `DegreewiseHammockComparison.Hammock`

`H(𝓜_cf, W) --a--> D(𝓜_cf, W) <--e-- 𝓜_cf`

are Dwyer–Kan equivalences (`simplicial_model_hammock_enrichment_weak_comparison_univ2`).

* `a`: the retained `aFunctor (Wc M) : H(𝓜_cf, W) ⥤ D(𝓜_cf, W)`, an `SSet.{max u v}`-enriched
  functor;
* `e`: the retained `eHom (Wc M) X Y : 𝓜(X, Y) ⋙ ULift ⟶ D(𝓜_cf, W)(X, Y)`. For `v ≠ u` the
  simplicial category `𝓜_cf` is enriched in `SSet.{v}` while `D(𝓜_cf, W)` is enriched in
  `SSet.{max u v}`, so `e` is a functor of `SSet.{max u v}`-enriched categories from the
  universe lift of the enrichment of `𝓜_cf`: `ULiftEnr C` (objects of `C`, homs
  `sHom X Y ⋙ uliftFunctor`, composition and identities those of `C` read through `ULift`).
  `eFunU` has hom maps **literally** the retained `eHom` (`eFunU_map`, `rfl`).

The proof uses
`UniverseGeneralHammockComparison.constant_degree_hammock_degeneracy_weak_comparison_univ2` and
`UniverseGeneralHammockComparison.RoofAsmU.parameterized_roof_hammock_word_assembly_univ2`, the
`HammockEnrichmentDwyerKan.HamDiag` constructions (`aBis`, `dIso`, `rBis`, `constDiagIso`,
`aHom_eq_diag`, `diagR_eq_diag`),
`StrongCotensorPrefixRefinement.RoofBar.identity_roof_diagonal_weak`,
`StrictSequentialSpectrumModel.RoofConv.diagR_comp_z` and `HammockTwoSidedGrothendieck.HammockRed`.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite Simplicial
  SimplicialCategory MonoidalCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU

open StableAdams.GammaSpaceHomotopyTheory.HammockColumnNormalization.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.HamDiag
  StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.DK

/-! ### The universe lift of a simplicial enrichment, and `e` as an enriched functor -/

section E

/-- `C` with its simplicial enrichment lifted to `SSet.{max u v}` (type synonym). -/
def ULiftEnr (C : Type u) : Type u := C

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

lemma eId_natural (X : C) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) :
    (sHom X X).map θ ((eId SSet.{v} X).app n PUnit.unit) = (eId SSet.{v} X).app m PUnit.unit := by
  have h := ConcreteCategory.congr_hom ((eId SSet.{v} X).naturality θ) PUnit.unit
  exact h.symm

/-- The lifted identities. -/
def uId (X : C) : 𝟙_ SSet.{max u v} ⟶ sHom X X ⋙ uliftFunctor.{u, v} where
  app n := TypeCat.ofHom fun _ => ULift.up ((eId SSet.{v} X).app n PUnit.unit)
  naturality n m θ := by
    ext x
    exact congrArg ULift.up (eId_natural X θ).symm

/-- The lifted compositions. -/
def uComp (X Y Z : C) : (sHom X Y ⋙ uliftFunctor.{u, v}) ⊗ (sHom Y Z ⋙ uliftFunctor.{u, v}) ⟶
    sHom X Z ⋙ uliftFunctor.{u, v} where
  app n := TypeCat.ofHom fun p => ULift.up ((eComp SSet.{v} X Y Z).app n (p.1.down, p.2.down))
  naturality n m θ := by
    ext p
    exact congrArg ULift.up (eComp_natural X Y Z θ p.1.down p.2.down).symm

/-- **The `SSet.{max u v}`-enrichment of `ULiftEnr C`.** -/
instance instEnrichedULift : EnrichedCategory SSet.{max u v} (ULiftEnr C) where
  Hom X Y := sHom (show C from X) (show C from Y) ⋙ uliftFunctor.{u, v}
  id X := uId (show C from X)
  comp X Y Z := uComp (show C from X) (show C from Y) (show C from Z)
  id_comp X Y := by
    ext n f
    exact congrArg ULift.up (eComp_id_left (show C from X) (show C from Y) n f.down)
  comp_id X Y := by
    ext n f
    exact congrArg ULift.up (eComp_id_right (show C from X) (show C from Y) n f.down)
  assoc W X Y Z := by
    ext n ⟨f, g, h⟩
    exact congrArg ULift.up (eComp_assoc (show C from W) (show C from X) (show C from Y)
      (show C from Z) n f.down g.down h.down)

variable (W : MorphismProperty C) [W.IsMultiplicative]

/-- **The retained `e : C ⥤ D(C, W)` as an `SSet.{max u v}`-enriched functor**, identity on
objects, with hom maps the retained `eHom`. -/
def eFunU : EnrichedFunctor SSet.{max u v} (ULiftEnr C) (DCat W) where
  obj X := show C from X
  map X Y := eHom W (show C from X) (show C from Y)
  map_id X := by
    ext n x
    exact eHom_id W n.unop.len (show C from X)
  map_comp X Y Z := by
    ext n x
    exact eHom_comp W n.unop.len x.1.down x.2.down

/-- **The hom maps of `eFunU` are literally the retained `eHom`.** -/
theorem eFunU_map (X Y : C) : (eFunU W).map (X : ULiftEnr C) (Y : ULiftEnr C) =
    eHom W X Y := rfl

end E

/-! ### The stipulated simplicial model category -/

section Model

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.REnd StableAdams.GammaSpaceHomotopyTheory.RoofWordNormalization.RoofNorm

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]

variable [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]
  (ffd₁ : FunctorialFactorizationData (cofibrations M) (trivialFibrations M))
  (ffd₂ : FunctorialFactorizationData (trivialCofibrations M) (fibrations M))
  (D : SimplicialModelData M)

include ffd₁ ffd₂ D in
/-- **`aBis` is weak in every degree `q`**: `H(C,W) ≅ H(C_0,W_0)` followed by the
constant-degree comparison. -/
theorem weak_aBis (X Y : McfS M) (q : ℕ) :
    SSetW.IsWeakEquivalence ((aBis (Wc M) X Y).app (op (SimplexCategory.mk q))) := by
  rw [aBis_app_eq]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    (StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.constant_degree_hammock_degeneracy_weak_comparison_univ2 ffd₁ ffd₂ D q X Y).1

include ffd₁ ffd₂ D in
/-- **`a` is weak on every mapping simplicial set.** -/
theorem weak_aHom (X Y : McfS M) : SSetW.IsWeakEquivalence (aHom (Wc M) X Y) := by
  rw [aHom_eq_diag]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((Diagonal.diag_weakEquivalence_of_levelwise _
      (StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.weak_of_op_mk _ (weak_aBis ffd₁ ffd₂ D X Y))).comp (SSetW.isWeakEquivalence_of_isIso _))

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
include D in
/-- **`diag r_q` is weak**: `r_q` weak in every degree, diagonal invariance. -/
theorem weak_diag_rBis (X Y : McfS M) :
    SSetW.IsWeakEquivalence (Bisimplicial.diag.map (rBis (hTF (M := M)) (hTC (M := M)) X Y)) :=
  Diagonal.diag_weakEquivalence_of_levelwise _ (StableAdams.GammaSpaceHomotopyTheory.HammockEnrichmentDwyerKan.weak_of_op_mk _ fun q =>
    ((StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.RoofAsmU.parameterized_roof_hammock_word_assembly_univ2 D).1 q X Y).1)

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
include D in
/-- **`z : 𝓜(X, Y) ⟶ diag N Z(X, Y)` is weak.** -/
theorem weak_zMap (X Y : McfS M) : SSetW.IsWeakEquivalence (zMap (TFc M) (TCc M) X Y) :=
  StrongCotensorPrefixRefinement.RoofBar.identity_roof_diagonal_weak D X Y

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
/-- **`e = z ≫ diag r_q`**, with `diag r_q` the diagonal of `rBis`. -/
theorem eHom_eq_diag (X Y : McfS M) :
    eHom (Wc M) X Y = zMap (TFc M) (TCc M) X Y ≫
      Bisimplicial.diag.map (rBis (hTF (M := M)) (hTC (M := M)) X Y) ≫ (dIso (Wc M) X Y).hom := by
  rw [← diagR_comp_z (hTF (M := M)) (hTC (M := M)), diagR_eq_diag]
  rfl

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
include D in
/-- **`e` is weak on every mapping simplicial set.** -/
theorem weak_eHom (X Y : McfS M) : SSetW.IsWeakEquivalence (eHom (Wc M) X Y) := by
  rw [eHom_eq_diag]
  exact (weak_zMap D X Y).comp ((weak_diag_rBis D X Y).comp (SSetW.isWeakEquivalence_of_isIso _))

omit [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
include D in
theorem weak_eFun (X Y : McfS M) : SSetW.IsWeakEquivalence ((eFunU (Wc M)).map X Y) := by
  rw [eFunU_map]
  exact weak_eHom D X Y

omit [SimplicialCategory M] [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M] in
/-- The inclusion `𝓜_cf ⥤ M` is relative for the original weak arrows. -/
lemma rel_cfι : Wc M ≤ (weakEquivalences M).inverseImage (cfι M) := fun _ _ _ h => h

include ffd₁ ffd₂ D in
/-- **`simplicial-model-hammock-enrichment-weak-comparison`.** For the stipulated simplicial model
category `M` (simplicial model data `D`, ordinary functorial factorizations `ffd₁, ffd₂`, small
(co)limits), `C = 𝓜_cf` with its original weak arrows `W = Wc M` and the iterated-degeneracy
markings `W_q`:

* the exact retained `a : H(𝓜_cf, W) ⥤ D(𝓜_cf, W)` (`DegreewiseHammockComparison.aFunctor`) is a Dwyer–Kan
  equivalence;
* the exact retained `e : 𝓜_cf ⥤ D(𝓜_cf, W)` (`eApp`, as the enriched functor `eFunU`, whose
  hom maps are the retained `eHom`) is a Dwyer–Kan equivalence, and every retained `eHom` is
  weak;
* the proof data: `a` is literally the diagonal of the constant-simplex bisimplicial map, whose
  degree-`q` component is weak; `e = z ≫ diag r_q` literally, with `z` and `diag r_q` weak;
* the restrictions of `a` and `e` under the ordinary category `𝓜_cf` agree strictly;
* the comparison with the full ordinary model category: the inclusion `𝓜_cf ⥤ M` is weak on
  hammock mapping simplicial sets with `π₀ H(𝓜_cf, W) ≌ π₀ H(M, W)`, and the prescribed
  bifibrant replacement `R Q` gives the inverse comparison (`HammockTwoSidedGrothendieck.HammockRed`, `ffd₁, ffd₂`). -/
theorem simplicial_model_hammock_enrichment_weak_comparison_univ2 :
    -- `a` and `e` are Dwyer–Kan equivalences
    IsDKEquivalence (aFunctor (Wc M)) ∧ IsDKEquivalence (eFunU (Wc M)) ∧
    -- the retained hom maps of `e` are weak
    (∀ X Y : McfS M, SSetW.IsWeakEquivalence (eHom (Wc M) X Y)) ∧
    -- `a` is the diagonal of the constant-simplex bisimplicial map, weak in each degree
    (∀ X Y : McfS M, aHom (Wc M) X Y = (constDiagIso (hom (Wc M) X Y)).inv ≫
      Bisimplicial.diag.map (aBis (Wc M) X Y) ≫ (dIso (Wc M) X Y).hom) ∧
    (∀ (X Y : McfS M) (q : ℕ),
      (aBis (Wc M) X Y).app (op (SimplexCategory.mk q)) =
        homMap (degF 0) (degF_rel (Wc M) 0) X Y ≫
          homMap (opF (toZeroD q)) (opF_rel (Wc M) (toZeroD q)) (toDeg 0 X) (toDeg 0 Y) ∧
      IsIso (homMap (degF 0) (degF_rel (Wc M) 0) X Y) ∧
      SSetW.IsWeakEquivalence ((aBis (Wc M) X Y).app (op (SimplexCategory.mk q)))) ∧
    -- `e = z ≫ diag r_q`, `z` and `diag r_q` weak
    (∀ X Y : McfS M, eHom (Wc M) X Y = zMap (TFc M) (TCc M) X Y ≫
      Bisimplicial.diag.map (rBis (hTF (M := M)) (hTC (M := M)) X Y) ≫ (dIso (Wc M) X Y).hom) ∧
    (∀ X Y : McfS M, SSetW.IsWeakEquivalence (zMap (TFc M) (TCc M) X Y)) ∧
    (∀ X Y : McfS M, SSetW.IsWeakEquivalence
      (Bisimplicial.diag.map (rBis (hTF (M := M)) (hTC (M := M)) X Y))) ∧
    -- the restrictions under the ordinary category agree
    (∀ (q : ℕ) {X Y : McfS M} (f : X ⟶ Y),
      aApp (Wc M) q (((toH0 (Wc M)).map f : RWord (Wc M) 0 X Y).restrict (toZeroD q)) =
        eApp (Wc M) q ((degF (C := McfS M) q).map f)) ∧
    -- the comparison with the full ordinary model category
    (∀ X Y : McfS M, SSetW.IsWeakEquivalence (homMap (cfι M) rel_cfι X Y)) ∧
    (MappingComplexComponents.HammockDK.pi0H (cfι M) rel_cfι).IsEquivalence ∧
    (∀ X Y : M, SSetW.IsWeakEquivalence
      (homMap (CrepCf ffd₁ ffd₂) (HammockTwoSidedGrothendieck.HammockRed.rel_Crep ffd₁ ffd₂) X Y)) ∧
    (MappingComplexComponents.HammockDK.pi0H (CrepCf ffd₁ ffd₂) (HammockTwoSidedGrothendieck.HammockRed.rel_Crep ffd₁ ffd₂)).IsEquivalence := by
  have hRQ := HammockTwoSidedGrothendieck.HammockRed.hammock_bifibrant_replacement_reduction_RQ ffd₁ ffd₂
  refine ⟨isDKEquivalence_of_weak (weak_aHom ffd₁ ffd₂ D) fun X => ⟨X, rfl⟩,
    isDKEquivalence_of_weak (weak_eFun D) fun X => ⟨X, rfl⟩, weak_eHom D,
    fun X Y => aHom_eq_diag (Wc M) X Y,
    fun X Y q => ⟨aBis_app_eq (Wc M) q X Y, inferInstance, weak_aBis ffd₁ ffd₂ D X Y q⟩,
    eHom_eq_diag, weak_zMap D, weak_diag_rBis D, fun q X Y f => a_e_agree (Wc M) q f,
    hRQ.1, hRQ.2.2.1, hRQ.2.1, hRQ.2.2.2⟩

end Model

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralHammockComparison.HamEnrU
