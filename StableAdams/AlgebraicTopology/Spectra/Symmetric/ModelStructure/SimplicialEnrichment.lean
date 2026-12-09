module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.ProjectiveLevelModel.PushoutProduct
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import all Mathlib.CategoryTheory.Iso
import all TauCeti.AlgebraicTopology.SimplicialSet.InternalHom
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual simplicial enrichment of symmetric spectra

* **`forgetLax`**: the underlying simplicial set `Under.forget : (PointedSSet, ∧) ⥤ (SSet, ×)` is lax monoidal, with
  `μ = smashProj` (the quotient `X × Y ⟶ X ∧ Y`) and `ε` the non-basepoint simplex of `S⁰`;
-/

open CategoryTheory Limits MonoidalCategory Simplicial

universe u

noncomputable section

namespace StableAdams.SmashingLocalization

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet

attribute [-instance] CategoryTheory.catToReflQuiver

/-- The non-basepoint vertex `* ⟶ S⁰`. -/
def ptEps : 𝟙_ SSet.{u} ⟶ (𝟙_ PointedSSet.{u}).right where
  app n := ↾fun _ => tensorUnitSimplex n
  naturality _ _ _ := rfl

/-- **The underlying simplicial set is lax monoidal** from the smash product to the cartesian product. -/
instance forgetLax : (Under.forget (Δ[0] : SSet.{u})).LaxMonoidal where
  ε := ptEps
  μ X Y := smashProj X Y
  μ_natural_left f Y := by ext n z; exact rfl
  μ_natural_right X g := by ext n z; exact rfl
  associativity X Y Z := by ext n z; exact rfl
  left_unitality X := by ext n z; exact rfl
  right_unitality X := by ext n z; exact rfl

/-! ### The unit bijections -/

open Classical in
/-- The non-basepoint vertex determines a based map out of `S⁰`. -/
def ptUnitMap {Y : PointedSSet.{u}} (x : 𝟙_ SSet.{u} ⟶ Y.right) : 𝟙_ PointedSSet.{u} ⟶ Y :=
  Under.homMk
    { app := fun n => ↾fun s => if s = (𝟙_ PointedSSet.{u}).point n then Y.point n else x.app n PUnit.unit
      naturality := fun n m f => by
        ext s
        rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
        · simp [map_point]
        · have h := ConcreteCategory.congr_hom (x.naturality f) PUnit.unit
          simpa using h }
    (by
      ext n z
      simp [hom_app])

lemma ptUnitMap_point {Y : PointedSSet.{u}} (x : 𝟙_ SSet.{u} ⟶ Y.right) (n : SimplexCategoryᵒᵖ) :
    (ptUnitMap x).right.app n (tensorUnitSimplex n) = x.app n PUnit.unit := by
  simp [ptUnitMap, tensorUnitSimplex_ne_point]

/-- **`(S⁰ ⟶ Y) ≃ (* ⟶ Y)`**, `g ↦ ptEps ≫ g`. -/
def ptUnitEquiv (Y : PointedSSet.{u}) : (𝟙_ PointedSSet.{u} ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ Y.right) where
  toFun g := ptEps ≫ g.right
  invFun x := ptUnitMap x
  left_inv g := by
    apply Under.UnderMorphism.ext
    ext n s
    rcases eq_point_or_eq_tensorUnitSimplex s with rfl | rfl
    · simp [ptUnitMap, app_point]
    · exact ptUnitMap_point _ n
  right_inv x := by
    ext n z
    exact ptUnitMap_point x n


/-! ### Transport of the hom-bifunctor actions (generic) -/

section TransportGeneric

universe v₁ v₂ w₁ w₂ u₁

variable {V : Type w₁} [Category.{v₁} V] [MonoidalCategory V] {W : Type w₂} [Category.{v₂} W] [MonoidalCategory W]
  (F : V ⥤ W) [F.LaxMonoidal] (C : Type u₁) [Category C] [EnrichedOrdinaryCategory V C]
  (e : ∀ v : V, (𝟙_ V ⟶ v) ≃ (𝟙_ W ⟶ F.obj v))
  (h : ∀ (v : V) (f : 𝟙_ V ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f)

set_option backward.isDefEq.respectTransparency false in
lemma transport_eHomWhiskerLeft (X : C) {Y Y' : C} (g : Y ⟶ Y') :
    @eHomWhiskerLeft W _ _ (TransportEnrichment F C) _ (TransportEnrichment.enrichedOrdinaryCategory (F := F) (C := C) e h)
      X Y Y' g = F.map (eHomWhiskerLeft V X g) := by
  change (ρ_ _).inv ≫ _ ◁ (e _ (eHomEquiv V g)) ≫ (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp V X Y Y')) =
    F.map ((ρ_ _).inv ≫ _ ◁ eHomEquiv V g ≫ eComp V X Y Y')
  rw [h, MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
    ← Category.assoc, ← Category.assoc]
  simp only [Category.assoc, Functor.LaxMonoidal.right_unitality_inv_assoc, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
lemma transport_eHomWhiskerRight {X X' : C} (f : X ⟶ X') (Y : C) :
    @eHomWhiskerRight W _ _ (TransportEnrichment F C) _ (TransportEnrichment.enrichedOrdinaryCategory (F := F) (C := C) e h)
      X X' f Y = F.map (eHomWhiskerRight V f Y) := by
  change (λ_ _).inv ≫ (e _ (eHomEquiv V f)) ▷ _ ≫ (Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp V X X' Y)) =
    F.map ((λ_ _).inv ≫ eHomEquiv V f ▷ _ ≫ eComp V X X' Y)
  rw [h, MonoidalCategory.comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    ← Category.assoc, ← Category.assoc]
  simp only [Category.assoc, Functor.LaxMonoidal.left_unitality_inv_assoc, Functor.map_comp]

lemma transport_eId (X : C) :
    @eId W _ _ (TransportEnrichment F C) (TransportEnrichment.enrichedOrdinaryCategory (F := F) (C := C) e h).toEnrichedCategory X =
      Functor.LaxMonoidal.ε F ≫ F.map (eId V X) := rfl

lemma transport_eComp (X Y Z : C) :
    @eComp W _ _ (TransportEnrichment F C) (TransportEnrichment.enrichedOrdinaryCategory (F := F) (C := C) e h).toEnrichedCategory X Y Z =
      Functor.LaxMonoidal.μ F _ _ ≫ F.map (eComp V X Y Z) := rfl

lemma transport_eHomEquiv {X Y : C} (f : X ⟶ Y) :
    @eHomEquiv W _ _ (TransportEnrichment F C) _ (TransportEnrichment.enrichedOrdinaryCategory (F := F) (C := C) e h) X Y f =
      e _ (eHomEquiv V f) := rfl

end TransportGeneric

/-! ### The simplicial category of symmetric spectra -/

open StableAdams.SectionedFibrationClassification.SymSp MonoidalClosed

/-- `G = ev₀ ⋙ U`: level zero, underlying simplicial set. -/
abbrev ev0U : SymmetricSpectrum ⥤ SSet.{0} := ev0 ⋙ Under.forget (Δ[0] : SSet.{0})

/-- **`(𝕊 ⟶ v) ≃ (* ⟶ U(v₀))`** through `F₀ S⁰ ≅ 𝕊` and `F₀ ⊣ ev₀`. -/
def unitEquiv (v : SymmetricSpectrum) : (𝟙_ SymmetricSpectrum ⟶ v) ≃ (𝟙_ SSet.{0} ⟶ ev0U.obj v) :=
  ((Iso.homCongr freeZeroUnitIso.symm (Iso.refl v)).trans (adj0.homEquiv _ _)).trans (ptUnitEquiv (ev0.obj v))

lemma unitEquiv_eq (v : SymmetricSpectrum) (f : 𝟙_ SymmetricSpectrum ⟶ v) :
    unitEquiv v f = Functor.LaxMonoidal.ε ev0U ≫ ev0U.map f := by
  change ptEps ≫ (adj0.homEquiv _ _ (freeZeroUnitIso.symm.inv ≫ f ≫ 𝟙 v)).right = _
  rw [Category.comp_id, Iso.symm_inv, Adjunction.homEquiv_naturality_right, adj0_homEquiv_freeZeroUnitIso]
  rfl

/-- **The actual simplicial category of symmetric spectra**: the closed self-enrichment `F_𝕊(A, B)` transported along
the lax monoidal `ev₀ ⋙ U`; its mapping simplicial sets are `U(F_𝕊(A, B)₀) = U(Map(A, B))`. -/
@[instance_reducible]
def symSimplicial : SimplicialCategory SymmetricSpectrum :=
  TransportEnrichment.enrichedOrdinaryCategory (C := SymmetricSpectrum) ev0U unitEquiv unitEquiv_eq

attribute [local instance] symSimplicial

/-- The mapping simplicial sets are the underlying simplicial sets of `MapG`. -/
lemma symSimplicial_hom (A B : SymmetricSpectrum) :
    SimplicialCategory.sHom A B = ((ProjLevel.MapG.obj (Opposite.op A)).obj B).right := rfl


end StableAdams.SmashingLocalization

end
