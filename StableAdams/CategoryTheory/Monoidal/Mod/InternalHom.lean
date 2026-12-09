module

public import StableAdams.CategoryTheory.Monoidal.Mod.RelativeTensor
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The internal hom of modules over a commutative monoid (generic support)

  `F_R(D, E) := equalizer ([D, E] ⇉ [R ⊗ D, E])`

of precomposition with the action of `D` and of `f ↦ (r ⊗ d ↦ r · f(d))`; its action is
`(r · f)(d) = r · f(d)`.  We prove `tensorLeft D ⊣ F_R(D, -)` on `Mod C R`, hence
`MonoidalClosed (Mod C R)` for the relative tensor product.
-/

universe v u

open CategoryTheory MonoidalCategory Limits MonObj BraidedCategory MonoidalClosed

set_option linter.unusedSectionVars false

namespace StableAdams.SectionedFibrationClassification.SymSp.RelSmash

open ModLim

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [MonoidalClosed C] [HasEqualizers C]
  (R : C) [MonObj R] [IsCommMonObj R]

section Coherence

variable {R}

lemma perm_lin' (A D H : C) :
    (α_ (A ⊗ D) R H).inv ≫ (β_ (A ⊗ D) R).hom ▷ H ≫ (α_ R (A ⊗ D) H).hom ≫
        R ◁ (α_ A D H).hom ≫ (α_ R A (D ⊗ H)).inv =
      (α_ A D (R ⊗ H)).hom ≫ A ◁ (α_ D R H).inv ≫ A ◁ (β_ D R).hom ▷ H ≫ A ◁ (α_ R D H).hom ≫
        (α_ A R (D ⊗ H)).inv ≫ (β_ A R).hom ▷ (D ⊗ H) := by
  rw [braiding_tensor_left_hom]
  monoidal

lemma perm_mul (D H : C) :
    (α_ D (R ⊗ R) H).inv ≫ (β_ D (R ⊗ R)).hom ▷ H ≫ (α_ (R ⊗ R) D H).hom =
      D ◁ (α_ R R H).hom ≫ (α_ D R (R ⊗ H)).inv ≫ (β_ D R).hom ▷ (R ⊗ H) ≫
        (α_ R D (R ⊗ H)).hom ≫ R ◁ ((α_ D R H).inv ≫ (β_ D R).hom ▷ H ≫ (α_ R D H).hom) ≫
          (α_ R R (D ⊗ H)).inv := by
  rw [braiding_tensor_right_hom]
  monoidal

lemma perm_one (D H : C) :
    (α_ D (𝟙_ C) H).inv ≫ (β_ D (𝟙_ C)).hom ▷ H ≫ (α_ (𝟙_ C) D H).hom ≫ (λ_ (D ⊗ H)).hom =
      D ◁ (λ_ H).hom := by
  rw [braiding_tensorUnit_right]
  monoidal

end Coherence

variable (D E : Mod C R)

/-- The internal hom of the underlying objects. -/
abbrev ihomX : C := (ihom D.X).obj E.X

/-- Evaluation. -/
noncomputable abbrev evX : D.X ⊗ ihomX R D E ⟶ E.X := (ihom.ev D.X).app E.X

variable {R D E} in
/-- `h : D ⊗ X ⟶ E` is linear in the `D`-variable. -/
def Lin {X : C} (h : D.X ⊗ X ⟶ E.X) : Prop :=
  sm R D.X ▷ X ≫ h = (α_ R D.X X).hom ≫ R ◁ h ≫ sm R E.X

/-- Precomposition with the action of `D`. -/
noncomputable def preAct : ihomX R D E ⟶ (ihom (R ⊗ D.X)).obj E.X := (pre (sm R D.X)).app E.X

/-- `f ↦ (r ⊗ d ↦ r · f(d))`. -/
noncomputable def postAct : ihomX R D E ⟶ (ihom (R ⊗ D.X)).obj E.X :=
  curry ((α_ R D.X _).hom ≫ R ◁ evX R D E ≫ sm R E.X)

lemma lin_iff {X : C} (g : X ⟶ ihomX R D E) :
    g ≫ preAct R D E = g ≫ postAct R D E ↔ Lin (R := R) (D.X ◁ g ≫ evX R D E) := by
  have h1 : uncurry (g ≫ preAct R D E) = sm R D.X ▷ X ≫ D.X ◁ g ≫ evX R D E := by
    rw [uncurry_natural_left, preAct, uncurry_pre, whisker_exchange_assoc]
  have h2 : uncurry (g ≫ postAct R D E) =
      (α_ R D.X X).hom ≫ R ◁ (D.X ◁ g ≫ evX R D E) ≫ sm R E.X := by
    rw [uncurry_natural_left, postAct, uncurry_curry, associator_naturality_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
  constructor
  · intro h
    have := congrArg uncurry h
    rw [h1, h2] at this
    exact this
  · intro h
    apply uncurry_injective
    rw [h1, h2]
    exact h

/-- The internal hom of modules: the equalizer of `preAct` and `postAct`. -/
noncomputable abbrev homX : C := equalizer (preAct R D E) (postAct R D E)

/-- Evaluation on the internal hom of modules. -/
noncomputable def evH : D.X ⊗ homX R D E ⟶ E.X := D.X ◁ equalizer.ι _ _ ≫ evX R D E

lemma lin_evH : Lin (R := R) (evH R D E) :=
  (lin_iff R D E _).1 (equalizer.condition _ _)

variable {R D E} in
/-- A `D`-linear map `D ⊗ X ⟶ E` corresponds to a map `X ⟶ F_R(D, E)`. -/
noncomputable def toH {X : C} (h : D.X ⊗ X ⟶ E.X) (hl : Lin (R := R) h) : X ⟶ homX R D E :=
  equalizer.lift (curry h) ((lin_iff R D E _).2 (by
    rw [whiskerLeft_curry_ihom_ev_app]; exact hl))

@[reassoc (attr := simp)]
lemma whiskerLeft_toH_evH {X : C} (h : D.X ⊗ X ⟶ E.X) (hl : Lin (R := R) h) :
    D.X ◁ toH h hl ≫ evH R D E = h := by
  rw [evH, ← MonoidalCategory.whiskerLeft_comp_assoc, toH, equalizer.lift_ι,
    whiskerLeft_curry_ihom_ev_app]

lemma homX_ext {X : C} {k k' : X ⟶ homX R D E}
    (h : D.X ◁ k ≫ evH R D E = D.X ◁ k' ≫ evH R D E) : k = k' := by
  apply equalizer.hom_ext
  apply uncurry_injective
  rw [uncurry_eq, uncurry_eq, MonoidalCategory.whiskerLeft_comp_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc]
  exact h

/-- The action on `F_R(D, E)`: `(r · f)(d) = r · f(d)`, uncurried. -/
noncomputable def smS : D.X ⊗ (R ⊗ homX R D E) ⟶ E.X :=
  (α_ D.X R _).inv ≫ (β_ D.X R).hom ▷ _ ≫ (α_ R D.X _).hom ≫ R ◁ evH R D E ≫ sm R E.X

lemma lin_smS : Lin (R := R) (smS R D E) := by
  have hl := lin_evH R D E
  unfold Lin at hl ⊢
  rw [smS, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight_assoc, associator_naturality_middle_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hl]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mul_sm_flip,
    associator_inv_naturality_right_assoc]
  rw [reassoc_of% perm_lin', ← whisker_exchange_assoc, ← comp_whiskerRight_assoc,
    IsCommMonObj.mul_comm]

/-- The action on `F_R(D, E)`. -/
noncomputable def smH : R ⊗ homX R D E ⟶ homX R D E := toH (smS R D E) (lin_smS R D E)

@[reassoc]
lemma whiskerLeft_smH_evH : D.X ◁ smH R D E ≫ evH R D E = smS R D E :=
  whiskerLeft_toH_evH _ _ _ _ _

lemma smS_eq : smS R D E =
    (α_ D.X R _).inv ≫ (β_ D.X R).hom ▷ _ ≫ (α_ R D.X _).hom ≫ R ◁ evH R D E ≫ sm R E.X := rfl

lemma smH_one : η ▷ homX R D E ≫ smH R D E = (λ_ _).hom := by
  apply homX_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_smH_evH, smS_eq,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, one_sm, leftUnitor_naturality, reassoc_of% perm_one]

lemma smH_mul : μ ▷ homX R D E ≫ smH R D E = (α_ _ _ _).hom ≫ R ◁ smH R D E ≫ smH R D E := by
  apply homX_ext
  rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_smH_evH, smS_eq,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight_assoc, associator_naturality_left_assoc,
    ← whisker_exchange_assoc]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_smH_evH, smS_eq, associator_inv_naturality_right_assoc, whisker_exchange_assoc (β_ D.X R).hom (smH R D E),
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    whiskerLeft_smH_evH, smS_eq]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, mul_sm_flip,
    associator_inv_naturality_right_assoc]
  rw [reassoc_of% perm_mul]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The module structure on the internal hom. -/
noncomputable instance homModObj : ModObj R (homX R D E) where
  smul := smH R D E
  one_smul := smH_one R D E
  mul_smul := smH_mul R D E

/-- **The internal hom module** `F_R(D, E)`, the equalizer of `[D, E] ⇉ [R ⊗ D, E]`. -/
noncomputable abbrev homMod : Mod C R := ⟨homX R D E⟩

lemma sm_homMod : sm R (homMod R D E).X = smH R D E := rfl

variable {R D E} in
lemma lin_whiskerLeft {X X' : C} (g : X' ⟶ X) {h : D.X ⊗ X ⟶ E.X} (hl : Lin (R := R) h) :
    Lin (R := R) (D.X ◁ g ≫ h) := by
  unfold Lin at hl ⊢
  rw [← whisker_exchange_assoc, hl, associator_naturality_right_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc]

section Adj

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

variable {R D E}

lemma lin_of_hom {P : Mod C R} (φ : D ⊗ P ⟶ E) : Lin (R := R) (relπ R D P ≫ φ.hom) := by
  unfold Lin
  have h := whiskerLeft_relπ_sm_assoc R D P φ.hom
  rw [hom_sm R φ, ← MonoidalCategory.whiskerLeft_comp_assoc] at h
  rw [h, Iso.hom_inv_id_assoc]

/-- The forward map of the closed adjunction. -/
noncomputable def toHom {P : Mod C R} (φ : D ⊗ P ⟶ E) : P ⟶ homMod R D E :=
  homMk R (toH (relπ R D P ≫ φ.hom) (lin_of_hom φ)) (by
    apply homX_ext
    rw [MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_toH_evH, sm_homMod,
      MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_smH_evH, smS_eq,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      whiskerLeft_toH_evH]
    have hl := lin_of_hom φ
    unfold Lin at hl
    rw [← hl, ← comp_whiskerRight_assoc, reassoc_of% relπ_condition'])

@[simp] lemma toHom_hom {P : Mod C R} (φ : D ⊗ P ⟶ E) :
    (toHom φ).hom = toH (relπ R D P ≫ φ.hom) (lin_of_hom φ) := rfl

lemma hbal_of {P : Mod C R} (k : P ⟶ homMod R D E) :
    ((β_ D.X R).hom ≫ sm R D.X) ▷ P.X ≫ D.X ◁ k.hom ≫ evH R D E =
      (α_ D.X R P.X).hom ≫ D.X ◁ sm R P.X ≫ D.X ◁ k.hom ≫ evH R D E := by
  have hl := lin_whiskerLeft k.hom (lin_evH R D E)
  unfold Lin at hl
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hom_sm R k, sm_homMod,
    MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_smH_evH, smS_eq,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    comp_whiskerRight_assoc, hl, Iso.hom_inv_id_assoc]

/-- The backward map of the closed adjunction. -/
noncomputable def fromHom {P : Mod C R} (k : P ⟶ homMod R D E) : D ⊗ P ⟶ E :=
  homMk R (relDesc R (D.X ◁ k.hom ≫ evH R D E) (hbal_of k)) (by
    refine (cancel_epi (R ◁ relπ R D P)).1 ?_
    change R ◁ relπ R D P ≫ sm R (relTensor R D P).X ≫ _ = R ◁ relπ R D P ≫ R ◁ _ ≫ sm R E.X
    rw [whiskerLeft_relπ_sm_assoc, relπ_relDesc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      relπ_relDesc]
    have hl := lin_whiskerLeft k.hom (lin_evH R D E)
    unfold Lin at hl
    rw [hl, Iso.inv_hom_id_assoc])

@[reassoc (attr := simp)]
lemma relπ_fromHom {P : Mod C R} (k : P ⟶ homMod R D E) :
    relπ R D P ≫ (fromHom k).hom = D.X ◁ k.hom ≫ evH R D E :=
  relπ_relDesc R _ (hbal_of k)

variable (R D) in
/-- **The closed hom equivalence**: module maps `D ⊗_R P ⟶ E` are module maps
`P ⟶ F_R(D, E)`. -/
noncomputable def homEquiv (P E : Mod C R) : (D ⊗ P ⟶ E) ≃ (P ⟶ homMod R D E) where
  toFun := toHom
  invFun := fromHom
  left_inv φ := Mod.hom_ext _ _ (relπ_hom_ext R (by
    rw [relπ_fromHom, toHom_hom, whiskerLeft_toH_evH]))
  right_inv k := Mod.hom_ext _ _ (homX_ext R D E (by
    rw [toHom_hom, whiskerLeft_toH_evH, relπ_fromHom]))

lemma homEquiv_naturality {P P' : Mod C R} (f : P' ⟶ P) (g : D ⊗ P ⟶ E) :
    homEquiv R D P' E ((tensorLeft D).map f ≫ g) = f ≫ homEquiv R D P E g :=
  Mod.hom_ext _ _ (homX_ext R D E (by
    change D.X ◁ toH (relπ R D P' ≫ ((tensorLeft D).map f ≫ g).hom) (lin_of_hom _) ≫
      evH R D E = D.X ◁ (f.hom ≫ toH (relπ R D P ≫ g.hom) (lin_of_hom g)) ≫ evH R D E
    rw [whiskerLeft_toH_evH, MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_toH_evH]
    change relπ R D P' ≫ (D ◁ f).hom ≫ g.hom = _
    rw [relπ_whiskerLeft_assoc]))

variable (R) in
/-- The internal hom functor `F_R(D, -)`. -/
noncomputable def homFunctor (D : Mod C R) : Mod C R ⥤ Mod C R :=
  Adjunction.rightAdjointOfEquiv (F := tensorLeft D) (G_obj := homMod R D)
    (fun P E => homEquiv R D P E) (fun _ _ _ f g => homEquiv_naturality f g)

variable (R) in
/-- `D ⊗_R - ⊣ F_R(D, -)`. -/
noncomputable def tensorHomAdj (D : Mod C R) : tensorLeft D ⊣ homFunctor R D :=
  Adjunction.adjunctionOfEquivRight _ _

variable (R) in
lemma homFunctor_obj (D E : Mod C R) : (homFunctor R D).obj E = homMod R D E := rfl

/-- **Modules over a commutative monoid are monoidal closed** for the relative tensor product. -/
noncomputable instance relClosed : MonoidalClosed (Mod C R) where
  closed D := { rightAdj := homFunctor R D, adj := tensorHomAdj R D }

lemma ihom_obj_eq (D E : Mod C R) : (ihom D).obj E = homMod R D E := rfl

end Adj

end StableAdams.SectionedFibrationClassification.SymSp.RelSmash
