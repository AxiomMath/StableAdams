module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.RigidSubsetLattice
public import StableAdams.CategoryTheory.Monoidal.Permutative.Basic
import Aesop.Main
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# May's category `𝒜(A)` of a permutative category

For a permutative category `𝒜` and a finite pointed set `(A, a₀)`, an object of the forward
May category is a family `a_S` of objects indexed by pointed subsets `S ⊆ A`, with
`a_{{a₀}} = ∗`, together with forward isomorphisms `i_{S,T} : a_{S ∪ T} → a_S ⊗ a_T` for
disjoint `S, T`, which are identities on empty parts and satisfy (left-to-right composition)
`i_{R∪S,T} (i_{R,S} ⊗ 1) = i_{R,S∪T} (1 ⊗ i_{S,T})` and `i_{S,T} σ(a_S, a_T) = i_{T,S}`.
An arrow is a family `α_S : a_S → b_S` with `α_{{a₀}} = 1_∗` and
`i_{S,T} (α_S ⊗ α_T) = α_{S∪T} j_{S,T}`. A pointed map `d : A → B` acts by reindexing along
`d^* S = {a₀} ∪ d⁻¹(S \ {b₀})`.
-/

open CategoryTheory MonoidalCategory

namespace StableAdams.SectionedFibrationClassification

universe u w

open RigidSubset

variable (P : PermCat.{u}) (A : Type w) [DecidableEq A] (a₀ : A)

/-- Objects of May's category `𝒜(A)`. -/
structure MayObj where
  /-- the subset objects `a_S` -/
  ob : RigidSubset A a₀ → P.Obj
  ob_bot : ob ⊥ = P.unit
  /-- the forward comparisons `i_{S,T}` -/
  cmp : ∀ S T, Disj S T → (ob (S ⊔ T) ⟶ ob S ⊗ ob T)
  isIso_cmp : ∀ S T h, IsIso (cmp S T h)
  cmp_bot_left : ∀ T h, cmp ⊥ T h = eqToHom (by
    rw [bot_sup, ob_bot]; exact (P.unit_tensorOb _).symm)
  cmp_bot_right : ∀ S h, cmp S ⊥ h = eqToHom (by
    rw [sup_bot, ob_bot]; exact (P.tensorOb_unit _).symm)
  cmp_assoc : ∀ R S T (hRS : Disj R S) (hST : Disj S T) (h₁ : Disj (R ⊔ S) T)
    (h₂ : Disj R (S ⊔ T)),
    cmp (R ⊔ S) T h₁ ≫ cmp R S hRS ▷ ob T =
      eqToHom (congrArg ob (sup_assoc R S T)) ≫ cmp R (S ⊔ T) h₂ ≫ ob R ◁ cmp S T hST ≫
        (α_ (ob R) (ob S) (ob T)).inv
  cmp_sym : ∀ S T (h : Disj S T) (h' : Disj T S),
    cmp S T h ≫ (β_ (ob S) (ob T)).hom = eqToHom (congrArg ob (sup_comm S T)) ≫ cmp T S h'

variable {P A a₀}

attribute [reassoc] MayObj.cmp_assoc MayObj.cmp_sym

namespace MayObj

/-- Arrows of May's category. -/
@[ext]
structure Hom (a b : MayObj P A a₀) where
  /-- the components `α_S` -/
  app : ∀ S, a.ob S ⟶ b.ob S
  app_bot : app ⊥ = eqToHom (a.ob_bot.trans b.ob_bot.symm)
  naturality : ∀ S T h, a.cmp S T h ≫ (app S ⊗ₘ app T) = app (S ⊔ T) ≫ b.cmp S T h

instance category : Category (MayObj P A a₀) where
  Hom := Hom
  id a := ⟨fun S => 𝟙 _, by simp, fun S T h => by simp⟩
  comp f g := ⟨fun S => f.app S ≫ g.app S, by simp [f.app_bot, g.app_bot], fun S T h => by
    rw [← tensorHom_comp_tensorHom, reassoc_of% f.naturality, g.naturality, Category.assoc]⟩

@[ext] lemma hom_ext {a b : MayObj P A a₀} {f g : a ⟶ b}
    (h : ∀ S, (f : Hom a b).app S = (g : Hom a b).app S) : f = g :=
  Hom.ext (funext h)

@[simp] lemma id_app (a : MayObj P A a₀) (S : RigidSubset A a₀) :
    (𝟙 a : Hom a a).app S = 𝟙 _ := rfl

@[simp] lemma comp_app {a b c : MayObj P A a₀} (f : a ⟶ b) (g : b ⟶ c) (S : RigidSubset A a₀) :
    (f ≫ g : Hom a c).app S = (f : Hom a b).app S ≫ (g : Hom b c).app S := rfl

/-- Transport of a comparison along equalities of the indexing subsets. -/
lemma cmp_congr (a : MayObj P A a₀) {S S' T T' : RigidSubset A a₀} (hS : S = S') (hT : T = T')
    (h : Disj S T) (h' : Disj S' T') :
    a.cmp S T h = eqToHom (by rw [hS, hT]) ≫ a.cmp S' T' h' ≫ eqToHom (by rw [hS, hT]) := by
  subst hS hT; simp

lemma app_congr {a b : MayObj P A a₀} (f : Hom a b) {S S' : RigidSubset A a₀} (h : S = S') :
    f.app S = eqToHom (by rw [h]) ≫ f.app S' ≫ eqToHom (by rw [h]) := by
  subst h; simp

variable {B : Type*} [DecidableEq B] [Fintype A]

/-- Reindexing of an object along `d : A → B`: `(d^𝒜 a)_S = a_{d^* S}`. -/
def reindexObj (d : A → B) (b₀ : B) (a : MayObj P A a₀) : MayObj P B b₀ where
  ob S := a.ob (pullback d b₀ S)
  ob_bot := by rw [pullback_bot]; exact a.ob_bot
  cmp S T h := eqToHom (congrArg a.ob (pullback_sup S T)) ≫ a.cmp _ _ (pullback_disj h)
  isIso_cmp S T h := by have := a.isIso_cmp _ _ (pullback_disj (a₀ := a₀) (d := d) h); infer_instance
  cmp_bot_left T h := by
    rw [a.cmp_congr pullback_bot rfl _ (disj_bot_left _), a.cmp_bot_left]
    simp
  cmp_bot_right S h := by
    rw [a.cmp_congr rfl pullback_bot _ (disj_bot_right _), a.cmp_bot_right]
    simp
  cmp_assoc R S T hRS hST h₁ h₂ := by
    have hRT : Disj R T := disj_iff.2 fun x hx hT => disj_iff.1 h₁ x (Finset.mem_union_left _ hx) hT
    have hRS' := pullback_disj (a₀ := a₀) (d := d) hRS
    have hST' := pullback_disj (a₀ := a₀) (d := d) hST
    have hRT' := pullback_disj (a₀ := a₀) (d := d) hRT
    rw [a.cmp_congr (pullback_sup R S) rfl _ (disj_sup_left hRT' hST'),
      a.cmp_congr rfl (pullback_sup S T) _ (disj_sup_right hRS' hRT')]
    simp only [Category.assoc, comp_whiskerRight, eqToHom_whiskerRight, whiskerLeft_comp,
      whiskerLeft_eqToHom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [a.cmp_assoc _ _ _ hRS' hST' _ (disj_sup_right hRS' hRT')]
    simp
  cmp_sym S T h h' := by
    rw [Category.assoc, a.cmp_sym _ _ _ (pullback_disj h')]
    simp

/-- Reindexing of an arrow along `d`. -/
def reindexHom (d : A → B) (b₀ : B) {a b : MayObj P A a₀} (f : a ⟶ b) :
    reindexObj d b₀ a ⟶ reindexObj d b₀ b where
  app S := (f : Hom a b).app (pullback d b₀ S)
  app_bot := by
    rw [app_congr f pullback_bot, (f : Hom a b).app_bot]
    simp [reindexObj]
  naturality S T h := by
    simp only [reindexObj, Category.assoc]
    rw [(f : Hom a b).naturality, app_congr f (pullback_sup S T)]
    simp

/-- The functor `d^𝒜 : 𝒜(A) ⥤ 𝒜(B)` induced by `d : A → B`. -/
def reindex (d : A → B) (b₀ : B) : MayObj P A a₀ ⥤ MayObj P B b₀ where
  obj := reindexObj d b₀
  map f := reindexHom d b₀ f
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] lemma reindex_map_app (d : A → B) (b₀ : B) {a b : MayObj P A a₀} (f : a ⟶ b)
    (S : RigidSubset B b₀) :
    ((reindex d b₀).map f : Hom _ _).app S = (f : Hom a b).app (pullback d b₀ S) := rfl

omit [Fintype A] in
lemma eqToHom_conj_heq {W X Y Z : P.Obj} (f : X ⟶ Y) (p : W = X) (q : Y = Z) :
    HEq (eqToHom p ≫ f ≫ eqToHom q) f := by
  subst p q; simp

omit [Fintype A] in
lemma eqToHom_comp_heq' {W X Y : P.Obj} (f : X ⟶ Y) (p : W = X) :
    HEq (eqToHom p ≫ f) f := by
  subst p; simp

omit [Fintype A] in
lemma cmp_heq (a : MayObj P A a₀) {S S' T T' : RigidSubset A a₀} (hS : S = S') (hT : T = T')
    (h : Disj S T) (h' : Disj S' T') : HEq (a.cmp S T h) (a.cmp S' T' h') := by
  subst hS hT; rfl

omit [Fintype A] in
/-- Extensionality for objects of May's category. -/
lemma ext' {a b : MayObj P A a₀} (hob : ∀ S, a.ob S = b.ob S)
    (hcmp : ∀ S T h, a.cmp S T h =
      eqToHom (hob _) ≫ b.cmp S T h ≫ eqToHom (by rw [hob, hob])) : a = b := by
  obtain ⟨ob, ob_bot, cmp, _, _, _, _, _⟩ := a
  obtain ⟨ob', ob_bot', cmp', _, _, _, _, _⟩ := b
  obtain rfl : ob = ob' := funext hob
  obtain rfl : cmp = cmp' := by
    funext S T h; simpa using hcmp S T h
  rfl

omit [Fintype A] in
lemma eqToHom_app {a b : MayObj P A a₀} (h : a = b) (S : RigidSubset A a₀) :
    (eqToHom h : Hom a b).app S = eqToHom (by rw [h]) := by
  subst h; rfl

/-- Reindexing along the identity is the identity functor. -/
theorem reindex_id : reindex (P := P) (a₀ := a₀) id a₀ = 𝟭 _ := by
  refine CategoryTheory.Functor.ext (fun a => ext' (fun S => by simp [reindex, reindexObj,
    pullback_id]) (fun S T h => ?_)) (fun a b f => hom_ext fun S => ?_)
  · simp only [reindex, reindexObj, Functor.id_obj]
    rw [a.cmp_congr (pullback_id S) (pullback_id T) _ h]
    simp
  · simp only [reindex_map_app, Functor.id_map, comp_app, eqToHom_app]
    rw [app_congr f (pullback_id S)]
    rfl

/-- Reindexing is strictly functorial: `(c ∘ d)^𝒜 = d^𝒜 ⋙ c^𝒜`; only `c` must be pointed. -/
theorem reindex_comp {C : Type*} [DecidableEq C] [Fintype B] (d : A → B) (b₀ : B) (c : B → C)
    (c₀ : C) (hc : c b₀ = c₀) :
    reindex (P := P) (a₀ := a₀) (c ∘ d) c₀ = reindex d b₀ ⋙ reindex c c₀ := by
  refine CategoryTheory.Functor.ext (fun a => ext' (fun S => by
    simp [reindex, reindexObj, pullback_comp c hc]) (fun S T h => ?_)) (fun a b f => hom_ext fun S => ?_)
  · apply eq_of_heq
    dsimp only [Functor.comp_obj, reindex, reindexObj]
    refine HEq.trans (eqToHom_comp_heq' _ _) ?_
    refine HEq.trans (a.cmp_heq (pullback_comp c hc S) (pullback_comp c hc T) _
      (pullback_disj (pullback_disj h))) ?_
    exact ((eqToHom_conj_heq _ _ _).trans ((eqToHom_comp_heq' _ _).trans
      (eqToHom_comp_heq' _ _))).symm
  · simp only [reindex_map_app, Functor.comp_map, comp_app, eqToHom_app]
    rw [app_congr f (pullback_comp c hc S)]
    rfl

end MayObj

end StableAdams.SectionedFibrationClassification
