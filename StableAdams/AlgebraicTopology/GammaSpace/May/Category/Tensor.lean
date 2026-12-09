module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.IteratedComparison
public import StableAdams.CategoryTheory.Monoidal.Braided.Interchange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The tensor product of May families

For objects `a, b` of May's category `𝒜(A)`, `(a ⊗ b)_S = a_S ⊗ b_S` with forward comparisons
`i^{a⊗b}_{S,T} = (i^a_{S,T} ⊗ i^b_{S,T}) ∘ μ`, where `μ` is the interchange
`(a_S ⊗ a_T) ⊗ (b_S ⊗ b_T) → (a_S ⊗ b_S) ⊗ (a_T ⊗ b_T)`. On arrows the tensor is componentwise.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u w

open RigidSubset

variable {P : PermCat.{u}} {A : Type w} [DecidableEq A] {a₀ : A}

namespace PermCat

/-- The arrow underlying the interchange in a permutative category. -/
lemma tensorμ_val (X₁ X₂ Y₁ Y₂ : P.Obj) :
    ((tensorμ X₁ X₂ Y₁ Y₂ : _ ⟶ _) : ArrowCat.Hom _ _ _).val =
      P.tensorMor (P.ident X₁) (P.tensorMor (P.sym X₂ Y₁) (P.ident Y₂)) := by
  simp [tensorμ, associator_hom_val, associator_inv_val, P.tensor_ident, ArrowCat.ident_comp',
    ArrowCat.comp_ident']

lemma tensorHom_eqToHom {X X' Y Y' : P.Obj} (p : X = X') (q : Y = Y') :
    (eqToHom p ⊗ₘ eqToHom q : X ⊗ Y ⟶ X' ⊗ Y') = eqToHom (by rw [p, q]) := by
  subst p q; simp

/-- The interchange with two unit rows (left column) is an identity. -/
lemma tensorμ_unit_left {X Y : P.Obj} (hX : X = P.unit) (hY : Y = P.unit) (Z W : P.Obj) :
    tensorμ X Z Y W = eqToHom (by subst hX hY; simp [P.unit_tensorOb]) := by
  subst hX hY
  apply ArrowCat.hom_ext
  rw [tensorμ_val, ArrowCat.eqToHom_val, P.sym_unit_right, P.tensor_ident, P.tensor_ident]
  simp [P.unit_tensorOb]

/-- The interchange with two unit rows (right column) is an identity. -/
lemma tensorμ_unit_right {X Y : P.Obj} (hX : X = P.unit) (hY : Y = P.unit) (Z W : P.Obj) :
    tensorμ Z X W Y = eqToHom (by subst hX hY; simp [P.tensorOb_unit]) := by
  subst hX hY
  apply ArrowCat.hom_ext
  rw [tensorμ_val, ArrowCat.eqToHom_val, P.sym_unit_left, P.tensor_ident, P.tensor_ident]
  simp [P.tensorOb_unit]

end PermCat

section
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

@[reassoc]
lemma tensorμ_comp_tensorHom_whiskerRight {X₁ X₁' Y₁ Y₁' : C} (f : X₁ ⟶ X₁') (g : Y₁ ⟶ Y₁')
    (X₂ Y₂ : C) :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (f ⊗ₘ g) ▷ (X₂ ⊗ Y₂) = ((f ▷ X₂) ⊗ₘ (g ▷ Y₂)) ≫ tensorμ X₁' X₂ Y₁' Y₂ := by
  convert! (tensorμ_natural f (𝟙 X₂) g (𝟙 Y₂)).symm using 1 <;> simp

@[reassoc]
lemma tensorμ_comp_whiskerLeft_tensorHom {X₂ X₂' Y₂ Y₂' : C} (X₁ Y₁ : C) (f : X₂ ⟶ X₂')
    (g : Y₂ ⟶ Y₂') :
    tensorμ X₁ X₂ Y₁ Y₂ ≫ (X₁ ⊗ Y₁) ◁ (f ⊗ₘ g) = ((X₁ ◁ f) ⊗ₘ (Y₁ ◁ g)) ≫ tensorμ X₁ X₂' Y₁ Y₂' := by
  convert! (tensorμ_natural (𝟙 X₁) f (𝟙 Y₁) g).symm using 1 <;> simp

end

attribute [reassoc] tensorμ_coassoc tensorμ_comp_braiding

section
variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C]

lemma tensorμ_tensorHom_natural {aU aS aT bU bS bT aU' aS' aT' bU' bS' bT' : C}
    {ca : aU ⟶ aS ⊗ aT} {cb : bU ⟶ bS ⊗ bT} {ca' : aU' ⟶ aS' ⊗ aT'} {cb' : bU' ⟶ bS' ⊗ bT'}
    (fU : aU ⟶ aU') (gU : bU ⟶ bU') {fS : aS ⟶ aS'} {fT : aT ⟶ aT'} {gS : bS ⟶ bS'}
    {gT : bT ⟶ bT'} (ha : ca ≫ (fS ⊗ₘ fT) = fU ≫ ca') (hb : cb ≫ (gS ⊗ₘ gT) = gU ≫ cb') :
    ((ca ⊗ₘ cb) ≫ tensorμ aS aT bS bT) ≫ ((fS ⊗ₘ gS) ⊗ₘ (fT ⊗ₘ gT)) =
      (fU ⊗ₘ gU) ≫ (ca' ⊗ₘ cb') ≫ tensorμ aS' aT' bS' bT' := by
  rw [Category.assoc, ← tensorμ_natural, tensorHom_comp_tensorHom_assoc, ha, hb,
    ← tensorHom_comp_tensorHom_assoc]

lemma tensorμ_braid_natural {aU aS aT bU bS bT : C} (ca : aU ⟶ aS ⊗ aT) (cb : bU ⟶ bS ⊗ bT) :
    ((ca ⊗ₘ cb) ≫ tensorμ aS aT bS bT) ≫ ((β_ aS bS).hom ⊗ₘ (β_ aT bT).hom) =
      (β_ aU bU).hom ≫ (cb ⊗ₘ ca) ≫ tensorμ bS bT aS aT := by
  rw [Category.assoc, tensorμ_comp_braiding_rows, ← BraidedCategory.braiding_naturality_assoc]

end

section
variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

/-- Associativity of the interchange-tensor of three comparison arrows. -/
lemma tensorμ_assoc_core {aU aS aT bU bS bT cU cS cT : C} (fa : aU ⟶ aS ⊗ aT)
    (fb : bU ⟶ bS ⊗ bT) (fc : cU ⟶ cS ⊗ cT) :
    ((((fa ⊗ₘ fb) ≫ tensorμ aS aT bS bT) ⊗ₘ fc) ≫ tensorμ (aS ⊗ bS) (aT ⊗ bT) cS cT) ≫
        ((α_ aS bS cS).hom ⊗ₘ (α_ aT bT cT).hom) =
      (α_ aU bU cU).hom ≫ (fa ⊗ₘ ((fb ⊗ₘ fc) ≫ tensorμ bS bT cS cT)) ≫
        tensorμ aS aT (bS ⊗ cS) (bT ⊗ cT) := by
  rw [← Category.comp_id fc, ← tensorHom_comp_tensorHom, tensorHom_id, Category.comp_id,
    Category.assoc, Category.assoc, tensor_associativity, associator_naturality_assoc]
  congr 1
  rw [← Category.assoc]
  congr 1
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

end

namespace ArrowCat

variable {Q : ArrowCat.{u}}

/-- Two arrows that agree after composing with identity-valued arrows have equal values. -/
lemma val_eq_of_comp_eq {a b a' b' : Q.Obj} (f : a ⟶ b) (g : a' ⟶ b') (e₁ : b ⟶ b')
    (e₂ : a ⟶ a') (h₁ : (e₁ : Hom Q b b').val = Q.ident b) (h₂ : (e₂ : Hom Q a a').val = Q.ident a)
    (h : f ≫ e₁ = e₂ ≫ g) : (f : Hom Q a b).val = (g : Hom Q a' b').val := by
  have := congrArg (fun k => (k : Hom Q a b').val) h
  simp only [comp_val] at this
  rw [comp_congr Q rfl h₁, comp_ident', comp_congr Q h₂ rfl, ident_comp'] at this
  exact this

end ArrowCat

instance isIso_tensorμ {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]
    (X₁ X₂ Y₁ Y₂ : C) : IsIso (tensorμ X₁ X₂ Y₁ Y₂) :=
  ⟨⟨tensorδ X₁ X₂ Y₁ Y₂, by simp, by simp⟩⟩

namespace MayObj

/-- The tensor product of two May objects. -/
def tensor (a b : MayObj P A a₀) : MayObj P A a₀ where
  ob S := a.ob S ⊗ b.ob S
  ob_bot := by
    change P.tensorOb (a.ob ⊥) (b.ob ⊥) = P.unit
    rw [a.ob_bot, b.ob_bot, P.unit_tensorOb]
  cmp S T h := (a.cmp S T h ⊗ₘ b.cmp S T h) ≫ tensorμ (a.ob S) (a.ob T) (b.ob S) (b.ob T)
  isIso_cmp S T h := by
    have := a.isIso_cmp S T h
    have := b.isIso_cmp S T h
    infer_instance
  cmp_bot_left T h := by
    rw [a.cmp_bot_left, b.cmp_bot_left, PermCat.tensorHom_eqToHom,
      PermCat.tensorμ_unit_left a.ob_bot b.ob_bot, eqToHom_trans]
  cmp_bot_right S h := by
    rw [a.cmp_bot_right, b.cmp_bot_right, PermCat.tensorHom_eqToHom,
      PermCat.tensorμ_unit_right a.ob_bot b.ob_bot, eqToHom_trans]
  cmp_assoc R S T hRS hST h₁ h₂ := by
    rw [Category.assoc, comp_whiskerRight, tensorμ_comp_tensorHom_whiskerRight_assoc,
      tensorHom_comp_tensorHom_assoc, a.cmp_assoc R S T hRS hST h₁ h₂,
      b.cmp_assoc R S T hRS hST h₁ h₂, tensorμ_coassoc]
    rw [tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_comp,
      tensorμ_comp_whiskerLeft_tensorHom_assoc]
    rw [← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
      PermCat.tensorHom_eqToHom]
  cmp_sym S T h h' := by
    rw [Category.assoc, tensorμ_comp_braiding, tensorHom_comp_tensorHom_assoc, a.cmp_sym S T h h',
      b.cmp_sym S T h h', ← tensorHom_comp_tensorHom_assoc, PermCat.tensorHom_eqToHom]

variable {a b c : MayObj P A a₀}

/-- Extensionality for May objects through the underlying comparison arrows. -/
lemma ext_val {a b : MayObj P A a₀} (hob : ∀ S, a.ob S = b.ob S)
    (hcmp : ∀ S T h, a.cmpVal S T h = b.cmpVal S T h) : a = b :=
  ext' hob fun S T h => ArrowCat.hom_ext (by
    rw [ArrowCat.eqToHom_comp_comp_eqToHom_val]; exact hcmp S T h)

lemma tensor_ob (a b : MayObj P A a₀) (S : RigidSubset A a₀) :
    (tensor a b).ob S = P.tensorOb (a.ob S) (b.ob S) := rfl

lemma tensor_cmp (a b : MayObj P A a₀) (S T : RigidSubset A a₀) (h : Disj S T) :
    (tensor a b).cmp S T h =
      (a.cmp S T h ⊗ₘ b.cmp S T h) ≫ tensorμ (a.ob S) (a.ob T) (b.ob S) (b.ob T) := rfl

lemma tensor_cmpVal (a b : MayObj P A a₀) (S T : RigidSubset A a₀) (h : Disj S T) :
    (tensor a b).cmpVal S T h = P.comp (P.tensorMor (a.cmpVal S T h) (b.cmpVal S T h))
      (P.tensorMor (P.ident (a.ob S)) (P.tensorMor (P.sym (a.ob T) (b.ob S)) (P.ident (b.ob T))))
      (by rw [P.tgt_tensor, tgt_cmpVal, tgt_cmpVal, P.src_tensor, P.src_ident, P.src_tensor,
        P.src_sym, P.src_ident, P.tensorOb_assoc, P.tensorOb_assoc, ← P.tensorOb_assoc (a.ob T)]) :=
  ArrowCat.comp_congr P.toArrowCat rfl (PermCat.tensorμ_val _ _ _ _) _

/-- Strict associativity of the tensor of May objects. -/
theorem tensor_assoc (a b c : MayObj P A a₀) : tensor (tensor a b) c = tensor a (tensor b c) := by
  refine ext_val (fun S => P.tensorOb_assoc _ _ _) fun S T h => ?_
  have key : (tensor (tensor a b) c).cmp S T h ≫
      ((α_ (a.ob S) (b.ob S) (c.ob S)).hom ⊗ₘ (α_ (a.ob T) (b.ob T) (c.ob T)).hom) =
      (α_ (a.ob (S ⊔ T)) (b.ob (S ⊔ T)) (c.ob (S ⊔ T))).hom ≫ (tensor a (tensor b c)).cmp S T h := by
    exact tensorμ_assoc_core (a.cmp S T h) (b.cmp S T h) (c.cmp S T h)
  exact ArrowCat.val_eq_of_comp_eq _ _ _ _ (P.tensor_ident _ _) rfl key

variable (a) in
/-- The unit object is a strict left unit. -/
theorem unit_tensor : tensor (unitObj P A a₀) a = a :=
  ext_val (fun _ => P.unit_tensorOb _) fun S T h =>
    (tensor_cmpVal _ _ S T h).trans <|
      (ArrowCat.comp_congr P.toArrowCat (P.unit_tensorMor _)
        ((P.unit_tensorMor _).trans ((congrArg (P.tensorMor · _) (P.sym_unit_left (a.ob S))).trans
          (P.tensor_ident _ _))) _).trans
        (ArrowCat.comp_ident' P.toArrowCat _ _ _)

variable (a) in
/-- The unit object is a strict right unit. -/
theorem tensor_unit : tensor a (unitObj P A a₀) = a :=
  ext_val (fun _ => P.tensorOb_unit _) fun S T h =>
    (tensor_cmpVal _ _ S T h).trans <|
      (ArrowCat.comp_congr P.toArrowCat (P.tensorMor_unit _)
        ((congrArg (P.tensorMor _) ((congrArg (P.tensorMor · _) (P.sym_unit_right (a.ob T))).trans
          (P.tensor_ident _ _))).trans (P.tensor_ident _ _)) _).trans
        (ArrowCat.comp_ident' P.toArrowCat _ _ _)

/-- The componentwise tensor of May arrows. -/
def tensorHom {a a' b b' : MayObj P A a₀} (f : Hom a a') (g : Hom b b') :
    Hom (tensor a b) (tensor a' b') where
  app S := f.app S ⊗ₘ g.app S
  app_bot := by rw [f.app_bot, g.app_bot, PermCat.tensorHom_eqToHom]; rfl
  naturality S T h := tensorμ_tensorHom_natural _ _ (f.naturality S T h) (g.naturality S T h)

/-- The symmetry `σ(a, b)_S = σ(a_S, b_S)` of May objects. -/
def braidHom (a b : MayObj P A a₀) : Hom (tensor a b) (tensor b a) where
  app S := (β_ (a.ob S) (b.ob S)).hom
  app_bot := ArrowCat.hom_ext (by
    rw [PermCat.braiding_hom_val, ArrowCat.eqToHom_val]
    change P.sym (a.ob ⊥) (b.ob ⊥) = P.ident (P.tensorOb (a.ob ⊥) (b.ob ⊥))
    rw [a.ob_bot, b.ob_bot, P.sym_unit_left, P.unit_tensorOb])
  naturality S T h := tensorμ_braid_natural (a.cmp S T h) (b.cmp S T h)

end MayObj

/-! ### The permutative category `𝒜(A)` -/

variable (P A a₀) in
/-- Total arrows of May's category: both endpoint families together with the components. -/
@[ext]
structure MayArr where
  /-- the source family -/
  src : MayObj P A a₀
  /-- the target family -/
  tgt : MayObj P A a₀
  /-- the components -/
  hom : MayObj.Hom src tgt

namespace MayArr

/-- The underlying arrow of the component at `S`. -/
def cv (f : MayArr P A a₀) (S : RigidSubset A a₀) : P.Mor :=
  ((f.hom.app S : _ ⟶ _) : ArrowCat.Hom _ _ _).val

lemma src_cv (f : MayArr P A a₀) (S : RigidSubset A a₀) : P.src (f.cv S) = f.src.ob S :=
  ((f.hom.app S : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_cv (f : MayArr P A a₀) (S : RigidSubset A a₀) : P.tgt (f.cv S) = f.tgt.ob S :=
  ((f.hom.app S : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

/-- Total arrows are determined by their endpoints and component arrows. -/
lemma ext_cv {f g : MayArr P A a₀} (hs : f.src = g.src) (ht : f.tgt = g.tgt)
    (h : ∀ S, f.cv S = g.cv S) : f = g := by
  obtain ⟨s, t, φ⟩ := f
  obtain ⟨s', t', ψ⟩ := g
  dsimp only at hs ht
  subst hs ht
  congr
  exact MayObj.Hom.ext (funext fun S => ArrowCat.hom_ext (h S))

/-- The identity total arrow. -/
abbrev ident (a : MayObj P A a₀) : MayArr P A a₀ := ⟨a, a, 𝟙 a⟩

/-- Composition of total arrows. -/
abbrev comp (f g : MayArr P A a₀) (h : f.tgt = g.src) : MayArr P A a₀ :=
  ⟨f.src, g.tgt, (f.hom : f.src ⟶ f.tgt) ≫ eqToHom h ≫ (g.hom : g.src ⟶ g.tgt)⟩

lemma cv_ident (a : MayObj P A a₀) (S : RigidSubset A a₀) : (ident a).cv S = P.ident (a.ob S) :=
  rfl

lemma cv_comp (f g : MayArr P A a₀) (h : f.tgt = g.src) (S : RigidSubset A a₀) :
    (comp f g h).cv S = P.comp (f.cv S) (g.cv S) (by rw [tgt_cv, src_cv, h]) := by
  obtain ⟨fs, ft, φ⟩ := f
  obtain ⟨gs, gt, ψ⟩ := g
  dsimp only at h
  subst h
  exact ArrowCat.comp_congr P.toArrowCat rfl (ArrowCat.ident_comp' P.toArrowCat _ _ _) _

/-- Tensor of total arrows. -/
abbrev tensorMor (f g : MayArr P A a₀) : MayArr P A a₀ :=
  ⟨MayObj.tensor f.src g.src, MayObj.tensor f.tgt g.tgt, MayObj.tensorHom f.hom g.hom⟩

lemma cv_tensorMor (f g : MayArr P A a₀) (S : RigidSubset A a₀) :
    (tensorMor f g).cv S = P.tensorMor (f.cv S) (g.cv S) := rfl

/-- The symmetry as a total arrow. -/
abbrev sym (a b : MayObj P A a₀) : MayArr P A a₀ := ⟨MayObj.tensor a b, MayObj.tensor b a, MayObj.braidHom a b⟩

lemma cv_sym (a b : MayObj P A a₀) (S : RigidSubset A a₀) :
    (sym a b).cv S = P.sym (a.ob S) (b.ob S) := rfl

end MayArr

open MayArr in
variable (P) in
/-- **May's permutative category `𝒜(A)`.** Objects are May families, arrows are total arrows
(source family, target family, components), composition and identities are componentwise,
the tensor tensors families and interchanges the middle factors, and the unit and symmetry are
inherited from `𝒜`. -/
def mayPermCat (A : Type) [DecidableEq A] (a₀ : A) : PermCat.{u} where
  Ob := MayObj P A a₀
  Mor := MayArr P A a₀
  src := MayArr.src
  tgt := MayArr.tgt
  ident := MayArr.ident
  comp := MayArr.comp
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp _ _ _ := rfl
  tgt_comp _ _ _ := rfl
  ident_comp f := ext_cv rfl rfl fun S => by
    simp only [cv_comp]; exact ArrowCat.ident_comp' P.toArrowCat _ _ _
  comp_ident f := ext_cv rfl rfl fun S => by
    simp only [cv_comp]; exact ArrowCat.comp_ident' P.toArrowCat _ _ _
  assoc f g k h₁ h₂ := ext_cv rfl rfl fun S => by
    simp only [cv_comp]; exact P.assoc _ _ _ _ _
  unit := MayObj.unitObj P A a₀
  tensorOb := MayObj.tensor
  tensorMor := MayArr.tensorMor
  src_tensor _ _ := rfl
  tgt_tensor _ _ := rfl
  tensor_ident a b := ext_cv rfl rfl fun S => P.tensor_ident _ _
  tensor_comp f f' g g' h h' := ext_cv rfl rfl fun S => by
    simp only [cv_comp, cv_tensorMor]
    exact P.tensor_comp _ _ _ _ _ _
  tensorOb_assoc := MayObj.tensor_assoc
  tensorMor_assoc f g k := ext_cv (MayObj.tensor_assoc _ _ _) (MayObj.tensor_assoc _ _ _)
    fun S => P.tensorMor_assoc _ _ _
  unit_tensorOb := MayObj.unit_tensor
  tensorOb_unit := MayObj.tensor_unit
  unit_tensorMor f := ext_cv (MayObj.unit_tensor _) (MayObj.unit_tensor _) fun S =>
    P.unit_tensorMor _
  tensorMor_unit f := ext_cv (MayObj.tensor_unit _) (MayObj.tensor_unit _) fun S =>
    P.tensorMor_unit _
  sym := MayArr.sym
  src_sym _ _ := rfl
  tgt_sym _ _ := rfl
  sym_natural f g := ext_cv rfl rfl fun S => by
    simp only [cv_comp, cv_sym, cv_tensorMor]
    exact PermCat.sym_natural' _ _ (src_cv f S) (tgt_cv f S) (src_cv g S) (tgt_cv g S) _ _
  sym_unit_left a := ext_cv (MayObj.unit_tensor _) (MayObj.tensor_unit _) fun S =>
    P.sym_unit_left _
  sym_unit_right a := ext_cv (MayObj.tensor_unit _) (MayObj.unit_tensor _) fun S =>
    P.sym_unit_right _
  sym_sym a b := ext_cv rfl rfl fun S => by
    simp only [cv_comp, cv_sym]; exact P.sym_sym _ _
  hexagon a b c := ext_cv (MayObj.tensor_assoc a b c) (MayObj.tensor_assoc c a b).symm fun S => by
    simp only [cv_comp, cv_ident, cv_sym, cv_tensorMor]
    exact P.hexagon _ _ _

end StableAdams.SectionedFibrationClassification
