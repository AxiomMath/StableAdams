module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.MappingCylinder.IntervalMax
public import StableAdams.CategoryTheory.Monoidal.Closed.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.MappingSpace.TensorHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The deformation of the tensor mapping cylinder

For a monoidal functor `L : PointedSSet ⥤ C`, the tensor mapping cylinder
`CylE f = (A ⊗ L I₊) ⊔_{A ⊗ L S⁰} B` of `f : A ⟶ B` (glued at `e₁` along the unit isomorphism)
deforms onto `B`: `cylH f : CylE f ⊗ L I₊ ⟶ CylE f`, `(a, s, t) ↦ (a, max s t)` and constant on `B`,
starts at the identity (`cylH_endpt0`) and ends at `retrE f ≫ topE f` (`cylH_endpt1`). Hence the
retraction induces a weak equivalence of mapping complexes into every object (`mapR_retrE_weak`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory MonoidalClosed

namespace StableAdams.ConnectiveComplexKTheory.SymStab

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp

variable {C : Type*} [Category C] [MonoidalCategory C] [HasPushouts C]
  {L : PointedSSet.{0} ⥤ C} [L.Monoidal]

/-- The unit identification `X ⊗ L S⁰ ⟶ X`. -/
noncomputable def eU (X : C) : X ⊗ L.obj (𝟙_ _) ⟶ X :=
  X ◁ (Functor.Monoidal.εIso L).inv ≫ (ρ_ X).hom

@[reassoc]
lemma eU_natural {X Y : C} (f : X ⟶ Y) : f ▷ L.obj (𝟙_ _) ≫ eU (L := L) Y = eU X ≫ f := by
  rw [eU, eU, ← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

variable {A B : C} (f : A ⟶ B)

/-- The tensor mapping cylinder `(A ⊗ L I₊) ⊔_{A ⊗ L S⁰} B`, glued at `e₁`. -/
noncomputable abbrev CylE := pushout (A ◁ L.map (endpt 1)) (eU (L := L) A ≫ f)

/-- The retraction `CylE f ⟶ B`. -/
noncomputable def retrE : CylE (L := L) f ⟶ B :=
  pushout.desc (A ◁ L.map collapse ≫ eU A ≫ f) (𝟙 B) (by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← L.map_comp, endpt_collapse,
      L.map_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.comp_id])

/-- The top inclusion `B ⟶ CylE f`. -/
noncomputable abbrev topE : B ⟶ CylE (L := L) f := pushout.inr _ _

lemma topE_retrE : topE (L := L) f ≫ retrE f = 𝟙 B := pushout.inr_desc _ _ _

open Functor.LaxMonoidal

/-- The left gluing coherence. -/
@[reassoc]
lemma glue_left (A : C) :
    (A ◁ L.map (endpt 1)) ▷ L.obj Iplus ≫ (α_ A _ _).hom ≫ A ◁ μ L Iplus Iplus ≫
        A ◁ L.map maxI =
      (α_ A _ _).hom ≫ A ◁ (μ L (𝟙_ _) Iplus ≫ L.map (λ_ Iplus).hom ≫ L.map collapse ≫
        L.map (endpt 1)) := by
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    μ_natural_left, ← MonoidalCategory.whiskerLeft_comp, Category.assoc, ← L.map_comp,
    maxI_endpt_one_left, L.map_comp, L.map_comp]

/-- The unit coherence used for gluing. -/
@[reassoc]
lemma glue_unit (A : C) :
    (α_ A _ _).hom ≫ A ◁ (μ L (𝟙_ _) Iplus ≫ L.map (λ_ Iplus).hom ≫ L.map collapse) ≫ eU A =
      eU A ▷ L.obj Iplus ≫ A ◁ L.map collapse ≫ eU A := by
  have hε : (Functor.Monoidal.εIso L).inv ≫ ε L = 𝟙 _ := (Functor.Monoidal.εIso L).inv_hom_id
  have hl : μ L (𝟙_ _) Iplus ≫ L.map (λ_ Iplus).hom =
      (Functor.Monoidal.εIso L).inv ▷ L.obj Iplus ≫ (λ_ (L.obj Iplus)).hom := by
    rw [Functor.LaxMonoidal.left_unitality L Iplus, ← comp_whiskerRight_assoc, hε, id_whiskerRight,
      Category.id_comp]
  rw [← Category.assoc (μ L _ _), hl]
  simp only [eU, MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
  rw [← associator_naturality_middle_assoc, triangle_assoc]

/-- The right endpoint coherence: `I₊ ◁ e ≫ max` through `μ` and the unit. -/
@[reassoc]
lemma endR (A : C) {e : 𝟙_ PointedSSet.{0} ⟶ Iplus} {g : Iplus ⟶ Iplus}
    (hm : Iplus ◁ e ≫ maxI = (ρ_ Iplus).hom ≫ g) :
    (ρ_ (A ⊗ L.obj Iplus)).inv ≫ (A ⊗ L.obj Iplus) ◁ ε L ≫ (A ⊗ L.obj Iplus) ◁ L.map e ≫
        (α_ A _ _).hom ≫ A ◁ μ L Iplus Iplus ≫ A ◁ L.map maxI = A ◁ L.map g := by
  have key : L.obj Iplus ◁ ε L ≫ L.obj Iplus ◁ L.map e ≫ μ L Iplus Iplus ≫ L.map maxI =
      (ρ_ (L.obj Iplus)).hom ≫ L.map g := by
    rw [μ_natural_right_assoc, ← L.map_comp, hm, L.map_comp,
      ← Functor.LaxMonoidal.right_unitality_assoc]
  have h2 : (ρ_ (A ⊗ L.obj Iplus)).inv ≫ (A ⊗ L.obj Iplus) ◁ ε L ≫ (A ⊗ L.obj Iplus) ◁ L.map e ≫
        (α_ A _ _).hom ≫ A ◁ μ L Iplus Iplus ≫ A ◁ L.map maxI =
      (ρ_ (A ⊗ L.obj Iplus)).inv ≫ (α_ A _ _).hom ≫ A ◁ (L.obj Iplus ◁ ε L ≫
        L.obj Iplus ◁ L.map e ≫ μ L Iplus Iplus ≫ L.map maxI) := by
    simp only [MonoidalCategory.whiskerLeft_comp, associator_naturality_right_assoc]
  rw [h2, key, MonoidalCategory.whiskerLeft_comp, ← Category.assoc (α_ A _ _).hom,
    ← rightUnitor_tensor_hom, Iso.inv_hom_id_assoc]

/-- The normalized form of `glue_unit`. -/
@[reassoc]
lemma glue_unit' (A : C) :
    (α_ A _ _).hom ≫ A ◁ μ L (𝟙_ _) Iplus ≫ A ◁ L.map (λ_ Iplus).hom ≫ A ◁ L.map collapse ≫ eU A =
      eU A ▷ L.obj Iplus ≫ A ◁ L.map collapse ≫ eU A := by
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using glue_unit (L := L) A

variable [PreservesColimitsOfShape WalkingSpan (tensorRight (L.obj Iplus))]

lemma cylE_tensor_isPushout :
    IsPushout ((A ◁ L.map (endpt 1)) ▷ L.obj Iplus) ((eU A ≫ f) ▷ L.obj Iplus)
      (pushout.inl (A ◁ L.map (endpt 1)) (eU A ≫ f) ▷ L.obj Iplus)
      (pushout.inr (A ◁ L.map (endpt 1)) (eU A ≫ f) ▷ L.obj Iplus) :=
  (IsPushout.of_hasPushout _ _).map (tensorRight (L.obj Iplus))

/-- **The deformation of the tensor mapping cylinder**, `(a, s, t) ↦ (a, max s t)` and constant
on `B`. -/
noncomputable def cylH : CylE (L := L) f ⊗ L.obj Iplus ⟶ CylE (L := L) f :=
  (cylE_tensor_isPushout f).desc
    ((α_ A _ _).hom ≫ A ◁ μ L Iplus Iplus ≫ A ◁ L.map maxI ≫ pushout.inl _ _)
    (B ◁ L.map collapse ≫ eU B ≫ pushout.inr _ _) (by
      rw [glue_left_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [pushout.condition, Category.assoc, glue_unit'_assoc, comp_whiskerRight_assoc,
        ← whisker_exchange_assoc (f := f), eU_natural_assoc, ← whisker_exchange_assoc (f := eU A),
        eU_natural_assoc])

lemma cylH_inl : pushout.inl (A ◁ L.map (endpt 1)) (eU A ≫ f) ▷ L.obj Iplus ≫ cylH f =
    (α_ A _ _).hom ≫ A ◁ μ L Iplus Iplus ≫ A ◁ L.map maxI ≫ pushout.inl _ _ :=
  (cylE_tensor_isPushout f).inl_desc _ _ _

lemma cylH_inr : pushout.inr (A ◁ L.map (endpt 1)) (eU A ≫ f) ▷ L.obj Iplus ≫ cylH f =
    B ◁ L.map collapse ≫ eU B ≫ pushout.inr _ _ :=
  (cylE_tensor_isPushout f).inr_desc _ _ _

@[reassoc]
lemma move_left {X Y : C} (u : X ⟶ Y) (e : 𝟙_ PointedSSet.{0} ⟶ Iplus) :
    u ≫ (ρ_ Y).inv ≫ Y ◁ ε L ≫ Y ◁ L.map e =
      (ρ_ X).inv ≫ X ◁ ε L ≫ X ◁ L.map e ≫ u ▷ L.obj Iplus := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← whisker_exchange]

@[reassoc]
lemma unit_side (X : C) (e : 𝟙_ PointedSSet.{0} ⟶ Iplus) (he : e ≫ collapse = 𝟙 _) :
    (ρ_ X).inv ≫ X ◁ ε L ≫ X ◁ L.map e ≫ X ◁ L.map collapse ≫ eU X = 𝟙 X := by
  have h1 : ε L ≫ L.map e ≫ L.map collapse ≫ (Functor.Monoidal.εIso L).inv = 𝟙 _ := by
    rw [← L.map_comp_assoc, he, L.map_id, Category.id_comp]
    exact (Functor.Monoidal.εIso L).hom_inv_id
  calc (ρ_ X).inv ≫ X ◁ ε L ≫ X ◁ L.map e ≫ X ◁ L.map collapse ≫ eU X
      = (ρ_ X).inv ≫ X ◁ (ε L ≫ L.map e ≫ L.map collapse ≫ (Functor.Monoidal.εIso L).inv) ≫
          (ρ_ X).hom := by simp only [eU, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    _ = 𝟙 X := by rw [h1, MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.inv_hom_id]

/-- **The deformation starts at the identity.** -/
theorem cylH_endpt0 :
    (ρ_ _).inv ≫ CylE (L := L) f ◁ ε L ≫ CylE f ◁ L.map (endpt 0) ≫ cylH f = 𝟙 _ := by
  apply pushout.hom_ext
  · rw [move_left_assoc, cylH_inl, Category.comp_id,
      endR_assoc A (maxI_endpt_zero_right.trans (Category.comp_id _).symm), L.map_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  · rw [move_left_assoc, cylH_inr, Category.comp_id, unit_side_assoc _ _ (endpt_collapse 0)]

/-- **The deformation ends at `retrE ≫ topE`.** -/
theorem cylH_endpt1 :
    (ρ_ _).inv ≫ CylE (L := L) f ◁ ε L ≫ CylE f ◁ L.map (endpt 1) ≫ cylH f =
      retrE f ≫ topE f := by
  apply pushout.hom_ext
  · rw [move_left_assoc, cylH_inl, endR_assoc A maxI_endpt_one_right, L.map_comp,
      MonoidalCategory.whiskerLeft_comp_assoc, pushout.condition, retrE, pushout.inl_desc_assoc]
    simp only [Category.assoc]
  · rw [move_left_assoc, cylH_inr, unit_side_assoc _ _ (endpt_collapse 1), retrE,
      pushout.inr_desc_assoc, Category.id_comp]

/-- **The cylinder retraction is a mapping-complex weak equivalence into every object.** -/
theorem mapR_retrE_weak {G : Cᵒᵖ ⥤ C ⥤ PointedSSet.{0}} (adj : ParamAdj.tensL L ⊣₂ G) (X : C) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((G.map (retrE (L := L) f).op).app X).right :=
  mapR_weak_of_deformation adj (retrE f) (topE f) (topE_retrE f) (cylH f) (cylH_endpt0 f)
    (cylH_endpt1 f) X

end StableAdams.ConnectiveComplexKTheory.SymStab
