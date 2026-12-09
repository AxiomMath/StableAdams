module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import all TauCeti.Topology.PathSpace.Moore
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.Realization
import all StableAdams.Topology.Category.CGWH.Smash.Finite
import all StableAdams.Topology.Category.CGWH.Smash.FiniteHomotopyInvariance
import all StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.Basic
import all StableAdams.Algebra.Category.ModuleCat.ReducedFree.LaxMonoidal
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.PointedSimplicialSet
import all StableAdams.AlgebraicTopology.EilenbergMacLane.Linearization.ChangeOfRings
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.DisjointBasepoint.Monoidal
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.PushoutProduct
import all StableAdams.AlgebraicTopology.Spectra.Symmetric.SubspectrumToSpectrum
import Batteries.Tactic.OpenPrivate

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SimplicialCategory
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SmashingLocalization

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

open private F L P optionComparison suspensionPlusIso suspendedTensorFamily
  from StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.MappingSpace.Family

attribute [local instance] symSimplicial

attribute [local irreducible] StableAdams.SectionedFibrationClassification.SymSp.RelSmash.relMonoidal

private theorem heq_bridge.{w} {α β : Sort w} {a b : α} {a' b' : β} (h : a' = b') (ha : HEq a a')
    (hb : HEq b' b) : a = b := by
  cases ha; cases hb; exact h

private theorem heq₁ {α : Sort*} {γ : α → Sort*} (f : ∀ a, γ a) {a a' : α} (ha : a = a') :
    HEq (f a) (f a') := by
  subst ha; rfl

private theorem heq₂ {α β : Sort*} {γ : α → β → Sort*} (f : ∀ a b, γ a b) {a a' : α} {b b' : β}
    (ha : a = a') (hb : b = b') : HEq (f a b) (f a' b') := by
  subst ha hb; rfl

private theorem comp_heq {C : Type*} [Category C] {X Y Z X' Y' Z' : C} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {g : Y ⟶ Z} {g' : Y' ⟶ Z'} (hf : HEq f f') (hg : HEq g g') (hX : X = X' := by rfl)
    (hY : Y = Y' := by rfl) (hZ : Z = Z' := by rfl) : HEq (f ≫ g) (f' ≫ g') := by
  obtain rfl : X = X' := hX
  obtain rfl : Y = Y' := hY
  obtain rfl : Z = Z' := hZ
  cases hf; cases hg; rfl

private theorem tensorHom_heq {C : Type*} [Category C] [MonoidalCategory C]
    {X₁ Y₁ X₂ Y₂ X₁' Y₁' X₂' Y₂' : C} {f : X₁ ⟶ Y₁} {f' : X₁' ⟶ Y₁'} {g : X₂ ⟶ Y₂}
    {g' : X₂' ⟶ Y₂'} (hf : HEq f f') (hg : HEq g g') (h₁ : X₁ = X₁' := by rfl)
    (h₂ : Y₁ = Y₁' := by rfl) (h₃ : X₂ = X₂' := by rfl) (h₄ : Y₂ = Y₂' := by rfl) :
    HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  obtain rfl : X₁ = X₁' := h₁
  obtain rfl : Y₁ = Y₁' := h₂
  obtain rfl : X₂ = X₂' := h₃
  obtain rfl : Y₂ = Y₂' := h₄
  cases hf; cases hg; rfl

private theorem whiskerLeft_heq {C : Type*} [Category C] [MonoidalCategory C] {X X' Y Z Y' Z' : C}
    {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : HEq f f') (hX : X = X' := by rfl) (hY : Y = Y' := by rfl)
    (hZ : Z = Z' := by rfl) : HEq (X ◁ f) (X' ◁ f') := by
  obtain rfl : X = X' := hX
  obtain rfl : Y = Y' := hY
  obtain rfl : Z = Z' := hZ
  cases hf; rfl

private theorem whiskerRight_heq {C : Type*} [Category C] [MonoidalCategory C] {X X' Y Z Y' Z' : C}
    {f : Y ⟶ Z} {f' : Y' ⟶ Z'} (hf : HEq f f') (hX : X = X' := by rfl) (hY : Y = Y' := by rfl)
    (hZ : Z = Z' := by rfl) : HEq (f ▷ X) (f' ▷ X') := by
  obtain rfl : X = X' := hX
  obtain rfl : Y = Y' := hY
  obtain rfl : Z = Z' := hZ
  cases hf; rfl

/-- Split a pair of genuine parameters into a pair of based parameters. -/
def nativePointedParameterSplit (K J : SSet.{0}) :
    P.obj (K ⊗ J) ⟶ PtSSet.smash (P.obj K) (P.obj J) where
  app U := ⟨fun t => t.elim ((PtSSet.smash (P.obj K) (P.obj J)).obj U).point
    (fun s => PointedSmash.mk (some s.1) (some s.2)), rfl⟩
  naturality U V θ := Pointed.Hom.ext (funext fun t => by
    cases t with
    | none => exact ((PtSSet.smash (P.obj K) (P.obj J)).map θ).map_point.symm
    | some s => rfl)

private theorem optionComparison_split (K J : SSet.{0}) :
    δO K J ≫ (optionComparison.hom.app K ⊗ₘ optionComparison.hom.app J) =
      optionComparison.hom.app (K ⊗ J) ≫
        PointedSSet.fromSimplicialPointed.map (nativePointedParameterSplit K J) ≫
          (VEnr.sCmp (P.obj K) (P.obj J)).hom := by
  apply Under.UnderMorphism.ext
  ext U t
  cases t <;> exact rfl

set_option backward.isDefEq.respectTransparency false in
private theorem plusComparison_split (K J : SSet.{0}) :
    Functor.OplaxMonoidal.δ StableAdams.SectionedFibrationClassification.SymSp.plus K J ≫
      ((plusIso.hom.app K ≫ optionComparison.hom.app K) ⊗ₘ
        (plusIso.hom.app J ≫ optionComparison.hom.app J)) =
      (plusIso.hom.app (K ⊗ J) ≫ optionComparison.hom.app (K ⊗ J)) ≫
        PointedSSet.fromSimplicialPointed.map (nativePointedParameterSplit K J) ≫
          (VEnr.sCmp (P.obj K) (P.obj J)).hom := by
  rw [Functor.Monoidal.transport_δ plusIso.symm]
  change (plusIso.hom.app (K ⊗ J) ≫ δO K J ≫
    (plusIso.inv.app K ⊗ₘ plusIso.inv.app J)) ≫ _ = _
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.inv_hom_id_app_assoc,
    optionComparison_split]

set_option backward.isDefEq.respectTransparency false in
private theorem suspensionPlusIso_split (K J : SSet.{0}) :
    (Functor.Monoidal.μIso Gp K J).inv ≫
      (suspensionPlusIso.hom.app K ⊗ₘ suspensionPlusIso.hom.app J) =
      suspensionPlusIso.hom.app (K ⊗ J) ≫
        F.map (PointedSSet.fromSimplicialPointed.map (nativePointedParameterSplit K J) ≫
          (VEnr.sCmp (P.obj K) (P.obj J)).hom) ≫
        Functor.OplaxMonoidal.δ F
          ((P ⋙ PointedSSet.fromSimplicialPointed).obj K)
          ((P ⋙ PointedSSet.fromSimplicialPointed).obj J) := by
  change (F.map (Functor.OplaxMonoidal.δ StableAdams.SectionedFibrationClassification.SymSp.plus K J) ≫
      Functor.OplaxMonoidal.δ F _ _) ≫ (F.map _ ⊗ₘ F.map _) = _
  rw [Category.assoc, Functor.OplaxMonoidal.δ_natural]
  rw [← F.map_comp_assoc]
  change F.map (Functor.OplaxMonoidal.δ StableAdams.SectionedFibrationClassification.SymSp.plus K J ≫
    ((plusIso.hom.app K ≫ optionComparison.hom.app K) ⊗ₘ
      (plusIso.hom.app J ≫ optionComparison.hom.app J))) ≫ _ =
    F.map (plusIso.hom.app (K ⊗ J) ≫ optionComparison.hom.app (K ⊗ J)) ≫
      F.map (PointedSSet.fromSimplicialPointed.map (nativePointedParameterSplit K J) ≫
        (VEnr.sCmp (P.obj K) (P.obj J)).hom) ≫ _
  rw [plusComparison_split]
  simp only [Functor.map_comp, Category.assoc]

/-- Use the first parameter for the first family and the second parameter
for the second family. -/
def nativePointedFamilyProduct {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    PtSSet.smash (P.obj (K ⊗ J)) A ⟶ C where
  app U := PointedSmash.lift
    (fun t x => (g.app U).toFun (PointedSmash.mk (t.map Prod.snd)
      ((f.app U).toFun (PointedSmash.mk (t.map Prod.fst) x))))
    (fun _ => by
      change (g.app U).toFun (PointedSmash.mk ((P.obj J).obj U).point _) = _
      rw [PointedSmash.mk_point_left]
      exact (g.app U).map_point)
    (fun t => by
      let p : (P.obj K).obj U := t.map Prod.fst
      let q : (P.obj J).obj U := t.map Prod.snd
      change (g.app U).toFun (PointedSmash.mk q
        ((f.app U).toFun (PointedSmash.mk p (A.obj U).point))) = _
      rw [PointedSmash.mk_point_right, (f.app U).map_point, PointedSmash.mk_point_right]
      exact (g.app U).map_point)
  naturality U V θ := PointedSmash.hom_ext fun t x => by
    have step (p : (P.obj K).obj U) (q : (P.obj J).obj U) :=
      (congrArg (fun y => (g.app V).toFun (PointedSmash.mk (((P.obj J).map θ).toFun q) y))
        (PtSSet.app_naturality_toFun f θ (PointedSmash.mk p x))).trans
          (PtSSet.app_naturality_toFun g θ (PointedSmash.mk q ((f.app U).toFun (PointedSmash.mk p x))))
    cases t with
    | none => exact step none none
    | some t => exact step (some t.1) (some t.2)

private abbrev PS := PointedSSet.fromSimplicialPointed
private abbrev basedParameter (K : SSet.{0}) := (P ⋙ PS).obj K

private def freeZeroParameterComparison (K : SSet.{0}) :
    Gp.obj K ⟶ F.obj (basedParameter K) := suspensionPlusIso.hom.app K

private def freeZeroParameterSplit (K J : SSet.{0}) :
    basedParameter (K ⊗ J) ⟶ basedParameter K ⊗ basedParameter J :=
  PS.map (nativePointedParameterSplit K J) ≫ (VEnr.sCmp (P.obj K) (P.obj J)).hom

private theorem suspensionPlusIso_split_flat (K J : SSet.{0}) :
    (Functor.Monoidal.μIso Gp K J).inv ≫
      (freeZeroParameterComparison K ⊗ₘ freeZeroParameterComparison J) =
      freeZeroParameterComparison (K ⊗ J) ≫ F.map (freeZeroParameterSplit K J) ≫
        Functor.OplaxMonoidal.δ F (basedParameter K) (basedParameter J) :=
  heq_bridge (suspensionPlusIso_split K J)
    (comp_heq HEq.rfl (tensorHom_heq HEq.rfl HEq.rfl))
    (comp_heq HEq.rfl (comp_heq HEq.rfl (heq₂ (fun X Y => Functor.OplaxMonoidal.δ F X Y) rfl rfl)))

private def pointedRightFamily {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) : PS.obj A ⊗ basedParameter K ⟶ PS.obj B :=
  (VEnr.sCmp A (P.obj K)).inv ≫ PS.map (PtSSet.braidHom A (P.obj K) ≫ f)

private theorem pointedRightFamily_product {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    pointedRightFamily (nativePointedFamilyProduct f g) =
      (PS.obj A ◁ freeZeroParameterSplit K J) ≫
          (α_ (PS.obj A) (basedParameter K) (basedParameter J)).inv ≫
          (pointedRightFamily f ▷ basedParameter J) ≫ pointedRightFamily g := by
  ext U a t
  cases t with
  | none =>
    rw [show PointedSSet.smashMk (X := PS.obj A) (Y := basedParameter (K ⊗ J)) a none =
      (PS.obj A ⊗ basedParameter (K ⊗ J)).point U from PointedSSet.smashMk_point_right a]
    simp only [PointedSSet.app_point]
  | some t => exact rfl

private theorem suspendedTensorFamily_right {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) :
    suspendedTensorFamily f = (F.obj (PS.obj A) ◁ freeZeroParameterComparison K) ≫
      Functor.LaxMonoidal.μ F (PS.obj A) (basedParameter K) ≫ F.map (pointedRightFamily f) := by
  have hμ : Functor.LaxMonoidal.μ F (PS.obj A) (basedParameter K) =
      (Φ (PS.obj A) (basedParameter K)).hom := freeZero_μ _ _
  have hmap : F.map (pointedRightFamily f) = F.map (VEnr.sCmp A (P.obj K)).inv ≫
      F.map (PS.map (PtSSet.braidHom A (P.obj K) ≫ f)) := F.map_comp _ _
  rw [hμ, hmap]
  unfold suspendedTensorFamily
  rw [VEnr.kap_hom, Category.assoc]
  exact eq_of_heq (comp_heq (whiskerLeft_heq HEq.rfl)
    (comp_heq (heq₂ (fun X Y => (freeSmashIso 0 X Y).hom) rfl rfl) (comp_heq HEq.rfl HEq.rfl)))

universe u v u' v'

private theorem tensorActionProduct {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    [MonoidalCategory C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
    {X Y Z W V YZ : C} {P Q PQ : D} (t : PQ ⟶ P ⊗ Q)
    (i : P ⟶ F.obj Y) (j : Q ⟶ F.obj Z) (k : PQ ⟶ F.obj YZ) (pair : YZ ⟶ Y ⊗ Z)
    (h : t ≫ (i ⊗ₘ j) = k ≫ F.map pair ≫ Functor.OplaxMonoidal.δ F Y Z)
    (r : X ⊗ Y ⟶ W) (s : W ⊗ Z ⟶ V) :
    (F.obj X ◁ k) ≫ Functor.LaxMonoidal.μ F X YZ ≫
      F.map ((X ◁ pair) ≫ (α_ X Y Z).inv ≫ (r ▷ Z) ≫ s) =
    (F.obj X ◁ t) ≫ (α_ (F.obj X) P Q).inv ≫
      (((F.obj X ◁ i) ≫ Functor.LaxMonoidal.μ F X Y ≫ F.map r) ▷ Q) ≫
      (F.obj W ◁ j) ≫ Functor.LaxMonoidal.μ F W Z ≫ F.map s := by
  have move :
      (α_ (F.obj X) P Q).inv ≫
        ((F.obj X ◁ i) ▷ Q) ≫
        (Functor.LaxMonoidal.μ F X Y ▷ Q) ≫
        (F.map r ▷ Q) ≫ (F.obj W ◁ j) =
      (F.obj X ◁ (i ⊗ₘ j)) ≫ (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫ (F.map r ▷ F.obj Z) := by
    rw [← whisker_exchange, ← whisker_exchange_assoc, ← whisker_exchange_assoc,
      ← associator_inv_naturality_right_assoc, ← associator_inv_naturality_middle_assoc,
      ← whiskerLeft_comp_assoc, ← tensorHom_def']
  have cancel (S T : C) :
      Functor.OplaxMonoidal.δ F S T ≫ Functor.LaxMonoidal.μ F S T = 𝟙 _ :=
    (Functor.Monoidal.μIso F S T).inv_hom_id
  have coherent :
      (F.obj X ◁ Functor.OplaxMonoidal.δ F Y Z) ≫
        (α_ (F.obj X) (F.obj Y) (F.obj Z)).inv ≫
        (Functor.LaxMonoidal.μ F X Y ▷ F.obj Z) ≫
        (F.map r ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F W Z ≫ F.map s =
      Functor.LaxMonoidal.μ F X (Y ⊗ Z) ≫
        F.map ((α_ X Y Z).inv ≫ (r ▷ Z) ≫ s) := by
    rw [← cancel_epi (Functor.OplaxMonoidal.δ F X (Y ⊗ Z)),
      Functor.OplaxMonoidal.associativity_inv_assoc, ← comp_whiskerRight_assoc,
      cancel, id_whiskerRight, Category.id_comp]
    have natural : (F.map r ▷ F.obj Z) ≫ Functor.LaxMonoidal.μ F W Z =
        Functor.LaxMonoidal.μ F (X ⊗ Y) Z ≫ F.map (r ▷ Z) :=
      Functor.LaxMonoidal.μ_natural_left F r Z
    simp only [reassoc_of% natural, Functor.map_comp, reassoc_of% cancel]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% move,
    ← whiskerLeft_comp_assoc, h]
  simp only [Functor.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    coherent, Functor.LaxMonoidal.μ_natural_right_assoc]

private theorem freeZeroActionProduct {X Y Z W V YZ : PointedSSet.{0}}
    {P Q PQ : SymmetricSpectrum} (t : PQ ⟶ P ⊗ Q)
    (i : P ⟶ (freeSpectrum 0).obj Y) (j : Q ⟶ (freeSpectrum 0).obj Z)
    (k : PQ ⟶ (freeSpectrum 0).obj YZ) (pair : YZ ⟶ Y ⊗ Z)
    (h : t ≫ (i ⊗ₘ j) = k ≫ (freeSpectrum 0).map pair ≫
        Functor.OplaxMonoidal.δ (freeSpectrum 0) Y Z)
    (r : X ⊗ Y ⟶ W) (s : W ⊗ Z ⟶ V) :
    ((freeSpectrum 0).obj X ◁ k) ≫ Functor.LaxMonoidal.μ (freeSpectrum 0) X YZ ≫
      (freeSpectrum 0).map ((X ◁ pair) ≫ (α_ X Y Z).inv ≫ (r ▷ Z) ≫ s) =
    ((freeSpectrum 0).obj X ◁ t) ≫ (α_ ((freeSpectrum 0).obj X) P Q).inv ≫
      ((((freeSpectrum 0).obj X ◁ i) ≫ Functor.LaxMonoidal.μ (freeSpectrum 0) X Y ≫
        (freeSpectrum 0).map r) ▷ Q) ≫
      ((freeSpectrum 0).obj W ◁ j) ≫ Functor.LaxMonoidal.μ (freeSpectrum 0) W Z ≫
      (freeSpectrum 0).map s :=
  tensorActionProduct (freeSpectrum 0) t i j k pair h r s

private theorem spectrumTensorAssoc_hom (A : SymmetricSpectrum) (K J : SSet.{0}) :
    (tensAssoc A K J).hom =
      (A ◁ (Functor.Monoidal.μIso Gp K J).inv) ≫
        (α_ A (Gp.obj K) (Gp.obj J)).inv := rfl

private theorem spectrumTensor_map_app {A B : SymmetricSpectrum} (f : A ⟶ B) (J : SSet.{0}) :
    (tensU.map f).app J = f ▷ Gp.obj J := rfl

private def pointedTensorProduct {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    (tensU.obj (L.obj A)).obj (K ⊗ J) ⟶ L.obj C :=
  (F.obj (PS.obj A) ◁ freeZeroParameterComparison (K ⊗ J)) ≫
    Functor.LaxMonoidal.μ F (PS.obj A) (basedParameter (K ⊗ J)) ≫
    F.map ((PS.obj A ◁ freeZeroParameterSplit K J) ≫
      (α_ (PS.obj A) (basedParameter K) (basedParameter J)).inv ≫
      (pointedRightFamily f ▷ basedParameter J) ≫ pointedRightFamily g)

private def spectrumTensorProduct {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    (tensU.obj (L.obj A)).obj (K ⊗ J) ⟶ L.obj C :=
  (F.obj (PS.obj A) ◁ (Functor.Monoidal.μIso Gp K J).inv) ≫
    (α_ (F.obj (PS.obj A)) (Gp.obj K) (Gp.obj J)).inv ≫
    (((F.obj (PS.obj A) ◁ freeZeroParameterComparison K) ≫
      Functor.LaxMonoidal.μ F (PS.obj A) (basedParameter K) ≫ F.map (pointedRightFamily f)) ▷ Gp.obj J) ≫
    (F.obj (PS.obj B) ◁ freeZeroParameterComparison J) ≫
    Functor.LaxMonoidal.μ F (PS.obj B) (basedParameter J) ≫ F.map (pointedRightFamily g)

private theorem pointedTensorProduct_eq {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    suspendedTensorFamily (nativePointedFamilyProduct f g) = pointedTensorProduct f g := by
  unfold pointedTensorProduct
  rw [suspendedTensorFamily_right, pointedRightFamily_product]

private theorem spectrumTensorProduct_eq {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    (tensAssoc (L.obj A) K J).hom ≫
        (tensU.map (suspendedTensorFamily f)).app J ≫ suspendedTensorFamily g =
      spectrumTensorProduct f g := by
  unfold spectrumTensorProduct
  rw [spectrumTensorAssoc_hom, spectrumTensor_map_app, Category.assoc,
    suspendedTensorFamily_right f, suspendedTensorFamily_right g]
  exact eq_of_heq (comp_heq (whiskerLeft_heq HEq.rfl)
    (comp_heq (heq₁ (fun T => (α_ T (Gp.obj K) (Gp.obj J)).inv) rfl)
      (comp_heq (whiskerRight_heq HEq.rfl) HEq.rfl)))

private theorem pointedTensorProduct_eq_spectrumTensorProduct {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    pointedTensorProduct f g = spectrumTensorProduct f g := by
  unfold pointedTensorProduct spectrumTensorProduct
  exact freeZeroActionProduct (X := PS.obj A) (Y := basedParameter K) (Z := basedParameter J)
    (W := PS.obj B) (V := PS.obj C) (YZ := basedParameter (K ⊗ J))
    (P := Gp.obj K) (Q := Gp.obj J) (PQ := Gp.obj (K ⊗ J))
    (Functor.Monoidal.μIso Gp K J).inv
    (freeZeroParameterComparison K) (freeZeroParameterComparison J)
    (freeZeroParameterComparison (K ⊗ J)) (freeZeroParameterSplit K J)
    (suspensionPlusIso_split_flat K J) (pointedRightFamily f) (pointedRightFamily g)

private theorem suspendedTensorFamily_product {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    suspendedTensorFamily (nativePointedFamilyProduct f g) =
      (tensAssoc (L.obj A) K J).hom ≫
        (tensU.map (suspendedTensorFamily f)).app J ≫ suspendedTensorFamily g :=
  (pointedTensorProduct_eq f g).trans
    ((pointedTensorProduct_eq_spectrumTensorProduct f g).trans (spectrumTensorProduct_eq f g).symm)

private theorem tensorHomEquiv_heq {X X' Y : SymmetricSpectrum} {K : SSet.{0}}
    {m : (tensU.obj X).obj K ⟶ Y} {m' : (tensU.obj X').obj K ⟶ Y} (hm : HEq m m')
    (h : X = X' := by rfl) :
    HEq (adjS.homEquiv (X₁ := X) (X₂ := K) (X₃ := Y) m)
      (adjS.homEquiv (X₁ := X') (X₂ := K) (X₃ := Y) m') := by
  obtain rfl : X = X' := h
  cases hm; rfl

private theorem nativeSpectrumFamily_eq_homEquiv {K : SSet.{0}} {A B : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) :
    nativeSpectrumFamily f = adjS.homEquiv (X₂ := K) (suspendedTensorFamily f) :=
  eq_of_heq ((heq_of_eq (nativeSpectrumFamily.eq_1 f)).trans (tensorHomEquiv_heq HEq.rfl))

/-- The suspension of a product of pointed families agrees with
composition in the actual spectrum enrichment. -/
theorem nativeSpectrumFamily_product {K J : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj J) B ⟶ C) :
    nativeSpectrumFamily (nativePointedFamilyProduct f g) =
      (nativeSpectrumFamily f ⊗ₘ nativeSpectrumFamily g) ≫
        eComp SSet.{0} (L.obj A) (L.obj B) (L.obj C) := by
  rw [nativeSpectrumFamily_eq_homEquiv, suspendedTensorFamily_product]
  exact nativeSpectrumFamily_tensorComp f g

/-- Both families use the same parameter after pulling their product
back along the simplicial diagonal. -/
theorem nativeSpectrumFamily_diagonal {K : SSet.{0}} {A B C : PtSSet.{0}}
    (f : PtSSet.smash (P.obj K) A ⟶ B) (g : PtSSet.smash (P.obj K) B ⟶ C) :
    nativeSpectrumFamily (PtSSet.smashMap (P.map (lift (𝟙 K) (𝟙 K))) (𝟙 A) ≫
      nativePointedFamilyProduct f g) =
      lift (𝟙 K) (𝟙 K) ≫ (nativeSpectrumFamily f ⊗ₘ nativeSpectrumFamily g) ≫
        eComp SSet.{0} (L.obj A) (L.obj B) (L.obj C) := by
  rw [← nativeSpectrumFamily_parameter, nativeSpectrumFamily_product]

end StableAdams.EvenPicardSpectrum.MayRectification
