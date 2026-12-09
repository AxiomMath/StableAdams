module

public import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.DegreewiseInvariance.ConstantRelativeCategory
public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Constant
import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.SourceMapEquivalenceEdge
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.InnerFiller
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The discrete enrichment: locally Kan, `N C ≅ N_hc C^{disc}`, and `N_hc(η)`

For an ordinary category `B` (`B : Type u`, `Category.{u} B`) with its discrete (constant)
enrichment `ConstSC B` (`DegreewiseHammockInvariance.HamInv.ConstSC`):

* `kan_constSC`: its hom simplicial sets are Kan (`kanComplex_const`);
* `toEnr`, `ofEnr`: the identity enriched functors between `ConstSC B` and
  `StableAdams.SectionedFibrationClassification.ConstEnr B` (same constant homs);
* **`nerveToCoherent_eq_inv`**: the ordinary-nerve comparison `MappingComplexComponents.nerveToCoherent (ConstSC B)` is
  the inverse of the isomorphism `N_hc(ConstSC B) ≅ N_hc(ConstEnr B) ≅ N B`
  (`StableAdams.SectionedFibrationClassification.DiscreteHc.hcIso`), hence an isomorphism;
* **`nerveToCoherent_t2`**, **`unitDisc_t2`**: `MappingComplexComponents.nerveToCoherent (ConstSC B)` and
  `N_hc(η_{ConstSC B}) : N_hc(ConstSC B) ⟶ N_hc Q(ConstSC B)` are categorical equivalences (`CET.T2`),
  the latter by `CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence` (the unit is homwise weak, identity
  on objects).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory EnrichedCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CoCart StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance.HamInv
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

variable (B : Type u) [Category.{u} B]

instance kan_constSC (a b : ConstSC B) : KanComplex (sHom a b : SSet.{u}) :=
  kanComplex_const (a ⟶ b)

instance quasicategory_constSC : (SimplicialNerve (ConstSC B)).Quasicategory :=
  CoherentHorn.simplicialNerve_quasicategory (ConstSC B) (fun a b => kan_constSC B a b)

/-- The identity enriched functor `ConstSC B ⥤ ConstEnr B`. -/
def toEnr : EnrichedFunctor SSet.{u} (ConstSC B) (ConstEnr (ConstSC B)) where
  obj a := a
  map a b := 𝟙 _
  map_id a := by ext n x; rfl
  map_comp a b c := by ext n x; rfl

/-- The identity enriched functor `ConstEnr B ⥤ ConstSC B`. -/
def ofEnr : EnrichedFunctor SSet.{u} (ConstEnr (ConstSC B)) (ConstSC B) where
  obj a := a
  map a b := 𝟙 _
  map_id a := by ext n x; rfl
  map_comp a b c := by ext n x; rfl

/-- `N_hc(ConstSC B) ≅ N_hc(ConstEnr B)`. -/
def hcEnrIso : (SimplicialNerve (ConstSC B) : SSet.{u}) ≅ hcNerve.{u, u} (ConstEnr (ConstSC B)) where
  hom := DiscreteHc.hcMap (toEnr B)
  inv := DiscreteHc.hcMap (ofEnr B)
  hom_inv_id := by
    ext n G
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by ext; rfl
  inv_hom_id := by
    ext n G
    exact EnrichedFunctor.ext _ (fun _ => rfl) fun _ _ => by ext; rfl

/-- `N_hc(ConstSC B) ≅ N B`. -/
def discIso : (SimplicialNerve (ConstSC B) : SSet.{u}) ≅ nerve (ConstSC B) :=
  hcEnrIso B ≪≫ DiscreteHc.hcIso (ConstSC B)

theorem nerveToCoherent_hom : MappingComplexComponents.nerveToCoherent (ConstSC B) ≫ (discIso B).hom = 𝟙 _ := by
  ext n x
  obtain ⟨⟨k⟩⟩ := n
  refine ComposableArrows.ext (fun _ => rfl) fun r hr => ?_
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hr' : r < k := hr
  have h : (ULift.up (⟨r, by omega⟩ : Fin (k + 1)) : ULift.{u} (Fin (k + 1))) ≤ ULift.up ⟨r + 1, by omega⟩ :=
    show r ≤ r + 1 by omega
  change ((MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain x) (SimplicialThickening.mk (ULift.up ⟨r, by omega⟩))
    (SimplicialThickening.mk (ULift.up ⟨r + 1, by omega⟩)) ≫ 𝟙 _).app (op ⦋0⦌) _) = _
  rw [MappingComplexComponents.chainMap_of_le _ h]
  rfl

theorem nerveToCoherent_eq_inv : MappingComplexComponents.nerveToCoherent (ConstSC B) = (discIso B).inv := by
  rw [← Category.comp_id (MappingComplexComponents.nerveToCoherent (ConstSC B)), ← (discIso B).hom_inv_id,
    ← Category.assoc, nerveToCoherent_hom, Category.id_comp]

instance isIso_nerveToCoherent : IsIso (MappingComplexComponents.nerveToCoherent (ConstSC B)) := by
  rw [nerveToCoherent_eq_inv]; infer_instance

/-- A `J`-homotopy between equal maps (the constant one). -/
def jOfEq {K Y : SSet.{u}} {a b : K ⟶ Y} (h : a = b) : QCat.JHomotopy a b where
  H := fst K QCat.J.{u} ≫ a
  h₀ := by rw [lift_fst_assoc, Category.id_comp]
  h₁ := by rw [lift_fst_assoc, Category.id_comp, h]

/-- **Isomorphisms are categorical equivalences.** -/
theorem t2_of_iso {K Y : SSet.{u}} [K.Quasicategory] [Y.Quasicategory] (e : K ≅ Y) : CET.T2 e.hom :=
  ⟨e.inv, ⟨jOfEq e.hom_inv_id⟩, ⟨jOfEq e.inv_hom_id⟩⟩

/-- **`N C ⟶ N_hc C^{disc}` is a categorical equivalence** (an isomorphism). -/
theorem nerveToCoherent_t2 : CET.T2 (MappingComplexComponents.nerveToCoherent (ConstSC B)) := by
  rw [nerveToCoherent_eq_inv]
  exact t2_of_iso (discIso B).symm

/-- **`N_hc(η) : N_hc C^{disc} ⟶ N_hc Q C^{disc}` is a categorical equivalence.** -/
theorem unitDisc_t2 : CET.T2 (CoherentNerveDwyerKanRecognition.hcF (unit (ConstSC B))) :=
  (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence (unit (ConstSC B))
    (HammockEnrichmentDwyerKan.DK.isDKEquivalence_of_weak (fun a b => unit_weak a b) unit_obj_bijective.2)).2

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionClassBijection
