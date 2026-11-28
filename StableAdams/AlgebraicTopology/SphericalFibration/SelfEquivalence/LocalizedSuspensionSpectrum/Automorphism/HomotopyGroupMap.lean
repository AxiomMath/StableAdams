module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.PrescribedVertices
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
import all StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphism
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLiftSimplex

@[expose] public section

open CategoryTheory Opposite Simplicial Topology MonoidalCategory SimplicialCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.LocalizedTwoSphere.PositiveBar StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace StableAdams.EvenPicardSpectrum.MayRectification

open private E K up rawLabel mark vertexParam vertex_val from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.LocalizedSuspensionSpectrum.Automorphism.LocalizationUnitLift
open private weakGroups eps eps_unit from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.ClassifyingSpace.HomotopyGroups
open private constantLabel_one from StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.StableDegree.UnitAutomorphism
attribute [local instance] symSimplicial

private def lower {P : SSet.{1}} {B : SSet.{0}} (f : P ⟶ up.obj B) : C(|P|,|B|) :=
  ((realULiftHomeo.{1,0} B) : C(_, _)).comp (SSet.toTop.map f).hom

private theorem lower_post {P : SSet.{1}} {A B : SSet.{0}} (f : P ⟶ up.obj A) (g : A ⟶ B) :
    lower (f ≫ up.map g) = (SSet.toTop.map g).hom.comp (lower f) := by
  ext x
  exact (congrArg (realULiftHomeo.{1,0} B)
    (ConcreteCategory.congr_hom (SSet.toTop.map_comp f (up.map g)) x)).trans
    (congrArg ULift.down (ConcreteCategory.congr_hom (realULiftIso_naturality.{1,0} g)
      (SSet.toTop.map f x)))

universe u
private theorem toSimplex {T : SSet.{u}} (a : T _⦋0⦌) :
    RealizationPiZero.vertex a = simplex a default := by
  unfold RealizationPiZero.vertex simplex
  exact TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet _ _

private theorem lower_vertex {P : SSet.{1}} {B : SSet.{0}} (f : P ⟶ up.obj B)
    (x : P _⦋0⦌) (y : B _⦋0⦌) (h : f.app _ x = ULift.up y) :
    lower f (RealizationPiZero.vertex x) = RealizationPiZero.vertex y := by
  change realULiftHomeo.{1,0} B (SSet.toTop.map f _) = _
  rw [← vertex_naturality, h, toSimplex, realULiftHomeo_simplex]
  exact (toSimplex y).symm

variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

def nativePositiveCentralEnrichedSingMap (p m : ℕ) :=
  Classical.choose (nativePositiveCentralEnrichedSingMap_all_labels X p m)

private abbrev V (p m : ℕ) := Lc p (E X m)
private abbrev unitPt (m : ℕ) := RealizationPiZero.vertex (singularUnitVertex (SM X (m+1)))

private def realArrowVertex {T : SSet.{0}} (a : 𝟙_ SSet.{0} ⟶ T) : |T| :=
  RealizationPiZero.vertex (SSet.yonedaEquiv (vertexParam ≫ a))

def nativePositiveCentralIdentityPoint (p m : ℕ) : |sHom (V X p m) (V X p m)| :=
  realArrowVertex (eHomEquiv SSet.{0} (𝟙 (V X p m)))

private theorem raw_one (m : ℕ) : rawLabel X (m := m) 1 = 𝟙 (E X m) := by
  change (Lfree 0).map (PtTop.singFunctor.map (nativeConstantLabelAtPoint X (n := m) 1)) = _
  rw [constantLabel_one, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

private theorem apply_eq_of_eq_congr {α β γ : Type*} {c : α → β} {x₁ x₂ : α} {e : β → γ} {u : γ}
    {a : β} (hv : e (c x₂) = u) (H : x₁ = x₂) (spec : a = c x₁) : e a = u := by
  subst H spec
  exact hv

attribute [local irreducible] eHomEquiv in
private theorem label_unit (p m : ℕ) :
    lower (nativePositiveCentralEnrichedSingMap X p m) (unitPt X m) =
      nativePositiveCentralIdentityPoint X p m := by
  apply lower_vertex
  have H' : (LcFun p).map (rawLabel X (m := m) 1) = 𝟙 (V X p m) :=
    (congrArg (LcFun p).map (raw_one X m)).trans ((LcFun p).map_id _)
  exact (congrArg (fun w => (nativePositiveCentralEnrichedSingMap X p m).app _ w)
      (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm).trans
    ((SSet.yonedaEquiv_comp (mark X 1) _).symm.trans
      (apply_eq_of_eq_congr (vertex_val (𝟙 (V X p m))) H'
        ((Classical.choose_spec (nativePositiveCentralEnrichedSingMap_all_labels X p m)).1 1)))

def nativePositiveCentralEnrichedHomotopyMap (p m j : ℕ) :
    HomotopyGroup (Fin (j+1)) (SM X (m+1)) (1 : SM X (m+1)) →*
      HomotopyGroup (Fin (j+1)) |sHom (V X p m) (V X p m)| (nativePositiveCentralIdentityPoint X p m) :=
  (basedHomotopyGroupHom (N := Fin (j+1)) (lower (nativePositiveCentralEnrichedSingMap X p m))
    (label_unit X p m)).comp
      (weakGroups (eps X (m+1)) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit _)
        (eps_unit X (m+1)) j).symm.toMonoidHom

private abbrev pre (p m : ℕ) :=
  (SSet.toTop.map (centralNativeSourcePre p (E X m) (V X p m))).hom

theorem nativePositiveCentralEnriched_real_pre (p m : ℕ) :
    (pre X p m).comp (lower (nativePositiveCentralEnrichedSingMap X p m)) =
      lower (nativePositiveEnrichedSingMap_toCentral X p m) :=
  (lower_post _ _).symm.trans (congrArg lower
    (Classical.choose_spec (nativePositiveCentralEnrichedSingMap_all_labels X p m)).2)

private theorem raw_unit (p m : ℕ) :
    lower (nativePositiveEnrichedSingMap_toCentral X p m) (unitPt X m) =
      pre X p m (nativePositiveCentralIdentityPoint X p m) :=
  (congrArg (fun g : C(_, _) => g (unitPt X m))
    (nativePositiveCentralEnriched_real_pre X p m).symm).trans
    (congrArg (pre X p m) (label_unit X p m))

/-- The geometric point in the mixed mapping space represented by the central unit. -/
def nativePositiveCentralUnitPoint (p m : ℕ) : |sHom (E X m) (V X p m)| :=
  realArrowVertex (eHomEquiv SSet.{0} (centralUnit p (E X m)))

private theorem realArrowVertex_map {T U : SSet.{0}} (a : 𝟙_ SSet.{0} ⟶ T) (f : T ⟶ U) :
    SSet.toTop.map f (realArrowVertex a) = realArrowVertex (a ≫ f) :=
  (vertex_naturality f _).symm.trans (congrArg RealizationPiZero.vertex
    ((SSet.yonedaEquiv_comp (vertexParam ≫ a) f).symm.trans
      (congrArg SSet.yonedaEquiv (Category.assoc _ _ _))))

private theorem real_id_pre {C : Type*} [Category.{0} C] [SimplicialCategory C] {A Z : C} (f : A ⟶ Z) :
    SSet.toTop.map (((sHomFunctor C).map f.op).app Z)
      (realArrowVertex (eHomEquiv SSet.{0} (𝟙 Z))) = realArrowVertex (eHomEquiv SSet.{0} f) :=
  (realArrowVertex_map _ _).trans (congrArg realArrowVertex
    ((MappingComplexComponents.eHomEquiv_comp_whiskerRight f (𝟙 Z)).trans (congrArg (eHomEquiv SSet.{0}) (Category.comp_id f))))

attribute [local irreducible] eHomEquiv in
theorem nativePositiveCentralIdentity_pre (p m : ℕ) :
    pre X p m (nativePositiveCentralIdentityPoint X p m) = nativePositiveCentralUnitPoint X p m :=
  @real_id_pre SymmetricSpectrum _ symSimplicial (E X m) (V X p m) (centralUnit p (E X m))

private theorem raw_unit_explicit (p m : ℕ) :
    lower (nativePositiveEnrichedSingMap_toCentral X p m) (unitPt X m) =
      nativePositiveCentralUnitPoint X p m :=
  (raw_unit X p m).trans (nativePositiveCentralIdentity_pre X p m)

/-- Test the actual suspended label on the singular source and mixed mapping space. -/
def nativePositiveRawCentralHomotopyMap (p m j : ℕ) :=
  basedHomotopyGroupHom (N := Fin (j+1)) (lower (nativePositiveEnrichedSingMap_toCentral X p m))
    (raw_unit_explicit X p m)

theorem nativePositiveCentralEnrichedHomotopyMap_bijective_iff_raw (p m j : ℕ) :
    Function.Bijective (nativePositiveCentralEnrichedHomotopyMap X p m j) ↔
      Function.Bijective (nativePositiveRawCentralHomotopyMap X p m j) := by
  let B := basedHomotopyGroupHom (N := Fin (j+1)) (pre X p m) (nativePositiveCentralIdentity_pre X p m)
  let H := nativePositiveCentralEnrichedHomotopyMap X p m j
  let R := nativePositiveRawCentralHomotopyMap X p m j
  let C := (weakGroups (eps X (m+1)) (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit _)
    (eps_unit X (m+1)) j).symm
  have hw := ((central_unit_reflection p (E X m)).2.2.2 (V X p m)
    (central_unit_reflection p (E X m)).2.2.1).2
  have hb : Function.Bijective B := bijective_basedHomotopyGroupMap _ _
    (hw.2 j (nativePositiveCentralIdentityPoint X p m))
  have sq : (B : _ → _) ∘ H = R ∘ C := by
    funext a
    let z := C a
    exact congrFun ((basedHomotopyGroupMap_comp (N := Fin (j+1)) (pre X p m) _
      (label_unit X p m) (nativePositiveCentralIdentity_pre X p m)).symm.trans
      (basedHomotopyGroupMap_congr (nativePositiveCentralEnriched_real_pre X p m) _
        (raw_unit_explicit X p m))) z
  exact ((Function.Bijective.of_comp_iff' hb _).symm.trans
    ((congrArg Function.Bijective sq).to_iff)).trans (Function.Bijective.of_comp_iff _ C.bijective)

end StableAdams.EvenPicardSpectrum.MayRectification
