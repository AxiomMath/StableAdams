module

public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.Group.End
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Smash powers of pointed simplicial sets and their symmetries

Pointed simplicial sets are simplicial objects in pointed types (the Γ-space convention). The smash
power `X^{∧A}` of a pointed simplicial set over an indexing type `A` is the degreewise quotient of the
product `X^A` collapsing the fat wedge (tuples with a basepoint coordinate) to the basepoint; in
degree `q` it is the basepoint together with the tuples with no basepoint coordinate, and an operator
collapses a tuple as soon as one coordinate becomes the basepoint. It has the universal property of
the quotient. A bijection `e : A ≃ B` induces `(x_a) ↦ (x_{e⁻¹ b})`, functorially in `e`, so `Σ_n` acts
on `X^{∧n}` by pointed automorphisms; block concatenation gives `X^{∧A} ∧ X^{∧B} ≅ X^{∧(A ⊕ B)}`, and
`X^{∧∅} ≅ S⁰ = Δ[0]_+`, with the binary smash `X ∧ Y` the same degreewise quotient of `X × Y` by the wedge.

This module also defines the
degreewise binary smash with its universal property.
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace SmashPow

universe u

/-- Pointed simplicial sets. -/
abbrev PtSSet := SimplicialObject Pointed.{u}

variable (X : PtSSet.{u})

/-- The basepoint simplex in degree `U`. -/
abbrev pt (U : SimplexCategoryᵒᵖ) : (X.obj U).X := (X.obj U).point

/-- An operator applied to a simplex. -/
abbrev act {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (X.obj U).X) : (X.obj V).X := (X.map θ).toFun x

lemma act_pt {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : (act X) θ ((pt X) U) = (pt X) V := (X.map θ).map_point

lemma act_id {U : SimplexCategoryᵒᵖ} (x : (X.obj U).X) : (act X) (𝟙 U) x = x := by
  change (X.map (𝟙 U)).toFun x = x
  rw [X.map_id]
  rfl

lemma act_comp {U V W : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (θ' : V ⟶ W) (x : (X.obj U).X) :
    (act X) (θ ≫ θ') x = (act X) θ' ((act X) θ x) := by
  change (X.map (θ ≫ θ')).toFun x = _
  rw [X.map_comp]
  rfl

/-! ### Smash powers -/

/-- Tuples with no basepoint coordinate. -/
abbrev Tup (A : Type u) (U : SimplexCategoryᵒᵖ) := {x : A → (X.obj U).X // ∀ a, x a ≠ (pt X) U}

/-- An operator on tuples, collapsing to the basepoint as soon as a coordinate does. -/
noncomputable def tupMap (A : Type u) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) :
    Option ((Tup X) A U) → Option ((Tup X) A V)
  | none => none
  | some x => by
    classical
    exact if h : ∀ a, (act X) θ (x.1 a) ≠ (pt X) V then some ⟨fun a => (act X) θ (x.1 a), h⟩ else none

lemma tupMap_some_of {A : Type u} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (Tup X) A U)
    (h : ∀ a, (act X) θ (x.1 a) ≠ (pt X) V) : (tupMap X) A θ (some x) = some ⟨fun a => (act X) θ (x.1 a), h⟩ := by
  simp [tupMap, h]

lemma tupMap_some_of_not {A : Type u} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (x : (Tup X) A U)
    (h : ¬ ∀ a, (act X) θ (x.1 a) ≠ (pt X) V) : (tupMap X) A θ (some x) = none := by
  simp only [tupMap]
  rw [dite_eq_right h]

lemma tupMap_id (A : Type u) (U : SimplexCategoryᵒᵖ) (o : Option ((Tup X) A U)) : (tupMap X) A (𝟙 U) o = o := by
  cases o with
  | none => rfl
  | some x =>
    rw [(tupMap_some_of X) (𝟙 U) x (fun a => by rw [(act_id X)]; exact x.2 a)]
    exact congrArg some (Subtype.ext (funext fun a => (act_id X) _))

lemma tupMap_comp (A : Type u) {U V W : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (θ' : V ⟶ W) (o : Option ((Tup X) A U)) :
    (tupMap X) A (θ ≫ θ') o = (tupMap X) A θ' ((tupMap X) A θ o) := by
  cases o with
  | none => rfl
  | some x =>
    by_cases h1 : ∀ a, (act X) θ (x.1 a) ≠ (pt X) V
    · rw [(tupMap_some_of X) θ x h1]
      by_cases h2 : ∀ a, (act X) θ' ((act X) θ (x.1 a)) ≠ (pt X) W
      · rw [(tupMap_some_of X) θ' _ h2, (tupMap_some_of X) (θ ≫ θ') x (fun a => by rw [(act_comp X)]; exact h2 a)]
        exact congrArg some (Subtype.ext (funext fun a => (act_comp X) _ _ _))
      · rw [(tupMap_some_of_not X) θ' _ h2, (tupMap_some_of_not X) (θ ≫ θ') x (fun h => h2 fun a => by
          rw [← (act_comp X)]; exact h a)]
    · rw [(tupMap_some_of_not X) θ x h1]
      push Not at h1
      obtain ⟨a, ha⟩ := h1
      refine (tupMap_some_of_not X) (θ ≫ θ') x (fun h => h a ?_)
      rw [(act_comp X), ha, (act_pt X)]

/-- **The indexed smash power** `X^{∧A}`. -/
noncomputable def pow (A : Type u) : PtSSet.{u} where
  obj U := Pointed.of (none : Option ((Tup X) A U))
  map θ := ⟨(tupMap X) A θ, rfl⟩
  map_id U := Pointed.Hom.ext (funext ((tupMap_id X) A U))
  map_comp θ θ' := Pointed.Hom.ext (funext ((tupMap_comp X) A θ θ'))

/-! ### The universal property of the quotient -/

/-- The quotient map from tuples: tuples with no basepoint coordinate are kept, all others collapse. -/
noncomputable def quot {A : Type u} {U : SimplexCategoryᵒᵖ} (x : A → (X.obj U).X) : Option (Tup X A U) := by
  classical
  exact if h : ∀ a, x a ≠ pt X U then some ⟨x, h⟩ else none

/-! ### Symmetries -/

variable {X}

/-- Reindexing tuples along `e : A ≃ B`: `(x_a) ↦ (x_{e⁻¹ b})`. -/
def reTup {A B : Type u} (e : A ≃ B) {U : SimplexCategoryᵒᵖ} (x : Tup X A U) : Tup X B U :=
  ⟨fun b => x.1 (e.symm b), fun b => x.2 _⟩

lemma tupMap_reTup {A B : Type u} (e : A ≃ B) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (o : Option (Tup X A U)) :
    tupMap X B θ (o.map (reTup e)) = (tupMap X A θ o).map (reTup e) := by
  cases o with
  | none => rfl
  | some x =>
    by_cases h : ∀ a, act X θ (x.1 a) ≠ pt X V
    · rw [Option.map_some, tupMap_some_of X θ x h, Option.map_some,
        tupMap_some_of X θ (reTup e x) (fun b => h _)]
      rfl
    · rw [Option.map_some, tupMap_some_of_not X θ x h, tupMap_some_of_not X θ (reTup e x) (fun h' => h fun a => by
        have := h' (e a); simpa [reTup] using this)]
      rfl

variable (X)

/-- The map `X^{∧A} → X^{∧B}` induced by `e : A ≃ B`. -/
noncomputable def powMapEquiv {A B : Type u} (e : A ≃ B) : pow X A ⟶ pow X B where
  app U := ⟨Option.map (reTup e), rfl⟩
  naturality U V θ := Pointed.Hom.ext (funext fun o => (tupMap_reTup e θ o).symm)

lemma powMapEquiv_refl (A : Type u) : powMapEquiv X (Equiv.refl A) = 𝟙 _ :=
  NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun o => by cases o <;> rfl))

lemma powMapEquiv_trans {A B C : Type u} (e : A ≃ B) (e' : B ≃ C) :
    powMapEquiv X (e.trans e') = powMapEquiv X e ≫ powMapEquiv X e' :=
  NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun o => by cases o <;> rfl))

/-- **The isomorphism `X^{∧A} ≅ X^{∧B}` induced by a bijection.** -/
noncomputable def powIso {A B : Type u} (e : A ≃ B) : pow X A ≅ pow X B where
  hom := powMapEquiv X e
  inv := powMapEquiv X e.symm
  hom_inv_id := by rw [← powMapEquiv_trans, Equiv.self_trans_symm, powMapEquiv_refl]
  inv_hom_id := by rw [← powMapEquiv_trans, Equiv.symm_trans_self, powMapEquiv_refl]

lemma powIso_apply {A B : Type u} (e : A ≃ B) {U : SimplexCategoryᵒᵖ} (x : Tup X A U) :
    ((powIso X e).hom.app U).toFun (some x) = some ⟨fun b => x.1 (e.symm b), fun b => x.2 _⟩ := rfl

/-! ### The binary smash and `S⁰` -/

variable (Y : PtSSet.{u})

/-- Pairs with no basepoint coordinate. -/
abbrev Pair (U : SimplexCategoryᵒᵖ) := {p : (X.obj U).X × (Y.obj U).X // p.1 ≠ pt X U ∧ p.2 ≠ pt Y U}

/-- An operator on pairs, collapsing to the basepoint as soon as a coordinate does. -/
noncomputable def pairMap {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) : Option (Pair X Y U) → Option (Pair X Y V)
  | none => none
  | some p => by
    classical
    exact if h : act X θ p.1.1 ≠ pt X V ∧ act Y θ p.1.2 ≠ pt Y V then some ⟨(act X θ p.1.1, act Y θ p.1.2), h⟩
      else none

variable {X Y}

lemma pairMap_some_of {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (p : Pair X Y U)
    (h : act X θ p.1.1 ≠ pt X V ∧ act Y θ p.1.2 ≠ pt Y V) :
    pairMap X Y θ (some p) = some ⟨(act X θ p.1.1, act Y θ p.1.2), h⟩ := by
  simp [pairMap, h]

lemma pairMap_some_of_not {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (p : Pair X Y U)
    (h : ¬ (act X θ p.1.1 ≠ pt X V ∧ act Y θ p.1.2 ≠ pt Y V)) : pairMap X Y θ (some p) = none := by
  simp only [pairMap]
  rw [dite_eq_right h]

variable (X Y)

lemma pairMap_id (U : SimplexCategoryᵒᵖ) (o : Option (Pair X Y U)) : pairMap X Y (𝟙 U) o = o := by
  cases o with
  | none => rfl
  | some p =>
    rw [pairMap_some_of (𝟙 U) p ⟨by rw [act_id]; exact p.2.1, by rw [act_id]; exact p.2.2⟩]
    exact congrArg some (Subtype.ext (Prod.ext (act_id X _) (act_id Y _)))

lemma pairMap_comp {U V W : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (θ' : V ⟶ W) (o : Option (Pair X Y U)) :
    pairMap X Y (θ ≫ θ') o = pairMap X Y θ' (pairMap X Y θ o) := by
  cases o with
  | none => rfl
  | some p =>
    by_cases h1 : act X θ p.1.1 ≠ pt X V ∧ act Y θ p.1.2 ≠ pt Y V
    · rw [pairMap_some_of θ p h1]
      by_cases h2 : act X θ' (act X θ p.1.1) ≠ pt X W ∧ act Y θ' (act Y θ p.1.2) ≠ pt Y W
      · rw [pairMap_some_of θ' _ h2, pairMap_some_of (θ ≫ θ') p ⟨by rw [act_comp]; exact h2.1,
          by rw [act_comp]; exact h2.2⟩]
        exact congrArg some (Subtype.ext (Prod.ext (act_comp _ _ _ _) (act_comp _ _ _ _)))
      · rw [pairMap_some_of_not θ' _ h2, pairMap_some_of_not (θ ≫ θ') p (fun h => h2 ⟨by
          rw [← act_comp]; exact h.1, by rw [← act_comp]; exact h.2⟩)]
    · rw [pairMap_some_of_not θ p h1]
      refine pairMap_some_of_not (θ ≫ θ') p (fun h => h1 ⟨fun e => h.1 ?_, fun e => h.2 ?_⟩)
      · rw [act_comp, e, act_pt]
      · rw [act_comp, e, act_pt]

/-- **The smash product** `X ∧ Y = (X × Y)/(X ∨ Y)`, computed degreewise. -/
noncomputable def smash : PtSSet.{u} where
  obj U := Pointed.of (none : Option (Pair X Y U))
  map θ := ⟨pairMap X Y θ, rfl⟩
  map_id U := Pointed.Hom.ext (funext (pairMap_id X Y U))
  map_comp θ θ' := Pointed.Hom.ext (funext (pairMap_comp X Y θ θ'))

/-- The quotient map from pairs. -/
noncomputable def quot₂ {U : SimplexCategoryᵒᵖ} (p : (X.obj U).X × (Y.obj U).X) : Option (Pair X Y U) := by
  classical
  exact if h : p.1 ≠ pt X U ∧ p.2 ≠ pt Y U then some ⟨p, h⟩ else none

variable {X Y}

/-! ### Block concatenation -/

/-- Concatenation of tuples. -/
def sumTup {A B : Type u} {U : SimplexCategoryᵒᵖ} (x : Tup X A U) (y : Tup X B U) : Tup X (A ⊕ B) U :=
  ⟨Sum.elim x.1 y.1, fun c => by cases c with | inl a => exact x.2 a | inr b => exact y.2 b⟩

/-- The left block of a tuple. -/
def lTup {A B : Type u} {U : SimplexCategoryᵒᵖ} (z : Tup X (A ⊕ B) U) : Tup X A U :=
  ⟨fun a => z.1 (Sum.inl a), fun a => z.2 _⟩

/-- The right block of a tuple. -/
def rTup {A B : Type u} {U : SimplexCategoryᵒᵖ} (z : Tup X (A ⊕ B) U) : Tup X B U :=
  ⟨fun b => z.1 (Sum.inr b), fun b => z.2 _⟩

variable (X)

/-- Concatenation on the smash of two smash powers. -/
def concatFun {A B : Type u} {U : SimplexCategoryᵒᵖ} :
    Option (Pair (pow X A) (pow X B) U) → Option (Tup X (A ⊕ B) U)
  | none => none
  | some ⟨(some x, some y), _⟩ => some (sumTup x y)
  | some ⟨(none, _), h⟩ => absurd rfl h.1
  | some ⟨(some _, none), h⟩ => absurd rfl h.2

/-- Splitting a tuple into its two blocks. -/
def splitFun {A B : Type u} {U : SimplexCategoryᵒᵖ} :
    Option (Tup X (A ⊕ B) U) → Option (Pair (pow X A) (pow X B) U)
  | none => none
  | some z => some ⟨(some (lTup z), some (rTup z)), Option.some_ne_none _, Option.some_ne_none _⟩

lemma split_concat {A B : Type u} {U : SimplexCategoryᵒᵖ} (o : Option (Pair (pow X A) (pow X B) U)) :
    splitFun X (concatFun X o) = o := by
  rcases o with _ | ⟨⟨_ | x, _ | y⟩, h⟩
  · rfl
  · exact absurd rfl h.1
  · exact absurd rfl h.1
  · exact absurd rfl h.2
  · rfl

lemma concat_split {A B : Type u} {U : SimplexCategoryᵒᵖ} (o : Option (Tup X (A ⊕ B) U)) :
    concatFun X (splitFun X o) = o := by
  rcases o with _ | z
  · rfl
  · exact congrArg some (Subtype.ext (funext fun c => by cases c <;> rfl))

lemma concat_natural {A B : Type u} {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (o : Option (Pair (pow X A) (pow X B) U)) :
    concatFun X (pairMap (pow X A) (pow X B) θ o) = tupMap X (A ⊕ B) θ (concatFun X o) := by
  rcases o with _ | ⟨⟨_ | x, _ | y⟩, h⟩
  · rfl
  · exact absurd rfl h.1
  · exact absurd rfl h.1
  · exact absurd rfl h.2
  · by_cases hx : ∀ a, act X θ (x.1 a) ≠ pt X V
    · by_cases hy : ∀ b, act X θ (y.1 b) ≠ pt X V
      · have hxy : act (pow X A) θ (some x) ≠ pt (pow X A) V ∧ act (pow X B) θ (some y) ≠ pt (pow X B) V := by
          change tupMap X A θ (some x) ≠ none ∧ tupMap X B θ (some y) ≠ none
          rw [tupMap_some_of X θ x hx, tupMap_some_of X θ y hy]
          exact ⟨Option.some_ne_none _, Option.some_ne_none _⟩
        rw [pairMap_some_of θ _ hxy]
        change concatFun X (some ⟨(tupMap X A θ (some x), tupMap X B θ (some y)), _⟩) = _
        simp only [tupMap_some_of X θ x hx, tupMap_some_of X θ y hy]
        rw [show concatFun X (some ⟨(some x, some y), h⟩) = some (sumTup x y) from rfl,
          tupMap_some_of X θ (sumTup x y) (fun c => by cases c with | inl a => exact hx a | inr b => exact hy b)]
        exact congrArg some (Subtype.ext (funext fun c => by cases c <;> rfl))
      · have hxy : ¬ (act (pow X A) θ (some x) ≠ pt (pow X A) V ∧ act (pow X B) θ (some y) ≠ pt (pow X B) V) := by
          change ¬ (tupMap X A θ (some x) ≠ none ∧ tupMap X B θ (some y) ≠ none)
          rw [tupMap_some_of_not X θ y hy]
          exact fun h => h.2 rfl
        rw [pairMap_some_of_not θ _ hxy, show concatFun X (some ⟨(some x, some y), h⟩) = some (sumTup x y) from rfl,
          tupMap_some_of_not X θ (sumTup x y) (fun h' => hy fun b => h' (Sum.inr b))]
        rfl
    · have hxy : ¬ (act (pow X A) θ (some x) ≠ pt (pow X A) V ∧ act (pow X B) θ (some y) ≠ pt (pow X B) V) := by
        change ¬ (tupMap X A θ (some x) ≠ none ∧ tupMap X B θ (some y) ≠ none)
        rw [tupMap_some_of_not X θ x hx]
        exact fun h => h.1 rfl
      rw [pairMap_some_of_not θ _ hxy, show concatFun X (some ⟨(some x, some y), h⟩) = some (sumTup x y) from rfl,
        tupMap_some_of_not X θ (sumTup x y) (fun h' => hx fun a => h' (Sum.inl a))]
      rfl

/-- **Block concatenation** `X^{∧A} ∧ X^{∧B} ≅ X^{∧(A ⊕ B)}`. -/
noncomputable def concatIso (A B : Type u) : smash (pow X A) (pow X B) ≅ pow X (A ⊕ B) where
  hom := { app := fun U => ⟨concatFun X, rfl⟩
           naturality := fun U V θ => Pointed.Hom.ext (funext fun o => concat_natural X θ o) }
  inv := { app := fun U => ⟨splitFun X, rfl⟩
           naturality := fun U V θ => Pointed.Hom.ext (funext fun o => by
             change splitFun X (tupMap X (A ⊕ B) θ o) = pairMap (pow X A) (pow X B) θ (splitFun X o)
             have e1 : tupMap X (A ⊕ B) θ o = tupMap X (A ⊕ B) θ (concatFun X (splitFun X o)) :=
               congrArg (tupMap X (A ⊕ B) θ) (concat_split X (U := U) o).symm
             exact (congrArg (splitFun X) (e1.trans (concat_natural X θ (splitFun X o)).symm)).trans
               (split_concat X _)) }
  hom_inv_id := NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun o => split_concat X o))
  inv_hom_id := NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun o => concat_split X o))

lemma concatIso_apply {A B : Type u} {U : SimplexCategoryᵒᵖ} (x : Tup X A U) (y : Tup X B U) h :
    ((concatIso X A B).hom.app U).toFun (some ⟨(some x, some y), h⟩) = some (sumTup x y) := rfl

/-! ### Coherence of block concatenation -/

variable {X}

/-- **Associativity**: concatenating three blocks either way agrees up to the canonical reassociation
of the index. -/
lemma sumTup_assoc {A B C : Type u} {U : SimplexCategoryᵒᵖ} (x : Tup X A U) (y : Tup X B U) (z : Tup X C U) :
    sumTup (sumTup x y) z = reTup (Equiv.sumAssoc A B C).symm (sumTup x (sumTup y z)) :=
  Subtype.ext (funext fun c => by rcases c with (a | b) | c <;> rfl)

/-- **Symmetry**: swapping the blocks is the canonical exchange of the index. -/
lemma sumTup_comm {A B : Type u} {U : SimplexCategoryᵒᵖ} (x : Tup X A U) (y : Tup X B U) :
    sumTup x y = reTup (Equiv.sumComm B A) (sumTup y x) :=
  Subtype.ext (funext fun c => by rcases c with a | b <;> rfl)

/-- **Naturality in the indexing bijections.** -/
lemma sumTup_reTup {A A' B B' : Type u} (e : A ≃ A') (e' : B ≃ B') {U : SimplexCategoryᵒᵖ} (x : Tup X A U)
    (y : Tup X B U) : sumTup (reTup e x) (reTup e' y) = reTup (Equiv.sumCongr e e') (sumTup x y) :=
  Subtype.ext (funext fun c => by rcases c with a | b <;> rfl)

/-! ### Products and the quotient to the smash -/

variable (P Q : PtSSet.{u})

/-- The cartesian product of pointed simplicial sets. -/
def prodPt : PtSSet.{u} where
  obj U := Pointed.of ((P.obj U).point, (Q.obj U).point)
  map θ := ⟨fun p => (act P θ p.1, act Q θ p.2), by simp only [act_pt]⟩
  map_id U := Pointed.Hom.ext (funext fun p => Prod.ext (act_id P _) (act_id Q _))
  map_comp θ θ' := Pointed.Hom.ext (funext fun p => Prod.ext (act_comp P _ _ _) (act_comp Q _ _ _))

/-- The point. -/
def pt0 : PtSSet.{u} := (Functor.const _).obj (Pointed.of PUnit.unit)

/-- **The quotient map** `P × Q → P ∧ Q`. -/
noncomputable def smashQuot : prodPt P Q ⟶ smash P Q where
  app U := ⟨quot₂ P Q, by unfold quot₂; rw [dite_eq_right (fun h => h.1 rfl)]; rfl⟩
  naturality U V θ := Pointed.Hom.ext (funext fun p => by
    change quot₂ P Q (act P θ p.1, act Q θ p.2) = pairMap P Q θ (quot₂ P Q p)
    classical
    by_cases h : p.1 ≠ pt P U ∧ p.2 ≠ pt Q U
    · have hq : quot₂ P Q p = some ⟨p, h⟩ := by unfold quot₂; rw [dite_eq_left h]
      rw [hq]
      by_cases h2 : act P θ p.1 ≠ pt P V ∧ act Q θ p.2 ≠ pt Q V
      · rw [pairMap_some_of θ ⟨p, h⟩ h2]
        unfold quot₂
        rw [dite_eq_left h2]
      · rw [pairMap_some_of_not θ ⟨p, h⟩ h2]
        unfold quot₂
        rw [dite_eq_right h2]
    · have hq : quot₂ P Q p = none := by unfold quot₂; rw [dite_eq_right h]
      rw [hq]
      change _ = none
      unfold quot₂
      rw [dite_eq_right]
      intro h'
      apply h
      refine ⟨fun e => h'.1 ?_, fun e => h'.2 ?_⟩
      · change act P θ p.1 = _; rw [e, act_pt]
      · change act Q θ p.2 = _; rw [e, act_pt])

lemma smashQuot_some {U : SimplexCategoryᵒᵖ} (p : (P.obj U).X × (Q.obj U).X)
    (h : p.1 ≠ pt P U ∧ p.2 ≠ pt Q U) : ((smashQuot P Q).app U).toFun p = some ⟨p, h⟩ := by
  change quot₂ P Q p = _
  unfold quot₂
  rw [dite_eq_left h]

/-! ### The graded zero-degree convention -/

/-- `Fin n` in universe `u`. -/
abbrev FinU (n : ℕ) : Type u := ULift.{u} (Fin n)

/-- The block identification `Fin a ⊕ Fin b ≃ Fin (a + b)`. -/
def blockEquiv (a b : ℕ) : FinU.{u} a ⊕ FinU.{u} b ≃ FinU.{u} (a + b) :=
  (Equiv.sumCongr Equiv.ulift Equiv.ulift).trans ((finSumFinEquiv (m := a) (n := b)).trans Equiv.ulift.symm)

variable (X)

/-- **`F_X(0) = ∗` and `F_X(n) = X^{∧n}` for `n > 0`.** -/
noncomputable def FX : ℕ → PtSSet.{u}
  | 0 => pt0
  | n + 1 => pow X (FinU.{u} (n + 1))

/-- **The positive structure maps** `F_X(i) × F_X(j) → F_X(i + j)`, `i, j > 0`: the quotient to the smash
followed by block concatenation. -/
noncomputable def mulPos (i j : ℕ) : prodPt (FX X (i + 1)) (FX X (j + 1)) ⟶ FX X (i + 1 + (j + 1)) :=
  smashQuot _ _ ≫ (concatIso X (FinU.{u} (i + 1)) (FinU.{u} (j + 1))).hom ≫
    (powIso X (blockEquiv.{u} (i + 1) (j + 1))).hom

/-- The zero-rank map `F_X(0) × F_X(j) → F_X(j)`: the cartesian-unit identification. -/
def mulZeroLeft (j : ℕ) : prodPt (FX X 0) (FX X j) ⟶ FX X j where
  app U := ⟨fun p => p.2, rfl⟩
  naturality _ _ _ := rfl

/-- The zero-rank map `F_X(i) × F_X(0) → F_X(i)`. -/
def mulZeroRight (i : ℕ) : prodPt (FX X i) (FX X 0) ⟶ FX X i where
  app U := ⟨fun p => p.1, rfl⟩
  naturality _ _ _ := rfl

variable {X}

lemma mulPos_some {i j : ℕ} {U : SimplexCategoryᵒᵖ} (x : Tup X (FinU.{u} (i + 1)) U) (y : Tup X (FinU.{u} (j + 1)) U) :
    ((mulPos X i j).app U).toFun (some x, some y) =
      some (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) := by
  have h : ((some x, some y) : ((prodPt (FX X (i + 1)) (FX X (j + 1))).obj U).X).1 ≠ pt (FX X (i + 1)) U ∧
      ((some x, some y) : ((prodPt (FX X (i + 1)) (FX X (j + 1))).obj U).X).2 ≠ pt (FX X (j + 1)) U :=
    ⟨Option.some_ne_none _, Option.some_ne_none _⟩
  have e := smashQuot_some (FX X (i + 1)) (FX X (j + 1)) (U := U) (some x, some y) h
  exact (congrArg (fun o => ((powIso X (blockEquiv.{u} (i + 1) (j + 1))).hom.app U).toFun
    (((concatIso X (FinU.{u} (i + 1)) (FinU.{u} (j + 1))).hom.app U).toFun o)) e).trans rfl

/-- **Positive maps absorb the basepoint on the left.** -/
lemma mulPos_pt_left {i j : ℕ} {U : SimplexCategoryᵒᵖ} (v : ((FX X (j + 1)).obj U).X) :
    ((mulPos X i j).app U).toFun (none, v) = none := by
  change ((powIso X _).hom.app U).toFun (((concatIso X _ _).hom.app U).toFun (quot₂ _ _ _)) = _
  unfold quot₂
  rw [dite_eq_right (fun h => h.1 rfl)]
  rfl

/-- **Positive maps absorb the basepoint on the right.** -/
lemma mulPos_pt_right {i j : ℕ} {U : SimplexCategoryᵒᵖ} (u : ((FX X (i + 1)).obj U).X) :
    ((mulPos X i j).app U).toFun (u, none) = none := by
  change ((powIso X _).hom.app U).toFun (((concatIso X _ _).hom.app U).toFun (quot₂ _ _ _)) = _
  unfold quot₂
  rw [dite_eq_right (fun h => h.2 rfl)]
  rfl

lemma reTup_trans {A B C : Type u} (e : A ≃ B) (e' : B ≃ C) {U : SimplexCategoryᵒᵖ} (x : Tup X A U) :
    reTup e' (reTup e x) = reTup (e.trans e') x := rfl

lemma reTup_refl {A : Type u} {U : SimplexCategoryᵒᵖ} (x : Tup X A U) : reTup (Equiv.refl A) x = x := rfl

lemma reTup_congr {A B : Type u} {e e' : A ≃ B} (h : e = e') {U : SimplexCategoryᵒᵖ} (x : Tup X A U) :
    reTup e x = reTup e' x := by rw [h]

/-- The canonical reassociation of flat ranks `Fin ((a + b) + c) ≃ Fin (a + (b + c))`. -/
def assocEquiv (a b c : ℕ) : FinU.{u} (a + b + c) ≃ FinU.{u} (a + (b + c)) :=
  Equiv.ulift.trans ((finCongr (Nat.add_assoc a b c)).trans Equiv.ulift.symm)

lemma blockEquiv_val_inl (a b : ℕ) (t : FinU.{u} a) : (blockEquiv.{u} a b (Sum.inl t)).down.val = t.down.val := by
  simp [blockEquiv, finSumFinEquiv_apply_left]

lemma blockEquiv_val_inr (a b : ℕ) (t : FinU.{u} b) : (blockEquiv.{u} a b (Sum.inr t)).down.val = a + t.down.val := by
  simp [blockEquiv, finSumFinEquiv_apply_right]

lemma assocEquiv_val (a b c : ℕ) (t : FinU.{u} (a + b + c)) : (assocEquiv.{u} a b c t).down.val = t.down.val := by
  simp [assocEquiv]

/-- **Associativity of the positive maps**, through the canonical reassociation of flat ranks. -/
lemma mulPos_assoc {i j k : ℕ} {U : SimplexCategoryᵒᵖ} (x : Tup X (FinU.{u} (i + 1)) U)
    (y : Tup X (FinU.{u} (j + 1)) U) (z : Tup X (FinU.{u} (k + 1)) U) :
    reTup (assocEquiv.{u} (i + 1) (j + 1) (k + 1))
        (reTup (blockEquiv.{u} (i + 1 + (j + 1)) (k + 1)) (sumTup (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) z)) =
      reTup (blockEquiv.{u} (i + 1) (j + 1 + (k + 1))) (sumTup x (reTup (blockEquiv.{u} (j + 1) (k + 1)) (sumTup y z))) := by
  rw [← reTup_refl z, sumTup_reTup, reTup_refl, sumTup_assoc, reTup_trans, reTup_trans, reTup_trans,
    ← reTup_refl x, sumTup_reTup (Equiv.refl _), reTup_trans, reTup_refl]
  refine reTup_congr (Equiv.ext fun c => ULift.ext (Fin.ext ?_)) _
  rcases c with a | b | c
  · simp only [Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inl, Equiv.sumCongr_apply, Sum.map_inl,
      assocEquiv_val, blockEquiv_val_inl, Equiv.refl_apply]
  · simp only [Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inr_inl, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, assocEquiv_val, blockEquiv_val_inl, blockEquiv_val_inr, Equiv.refl_apply]
  · simp only [Equiv.trans_apply, Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumCongr_apply, Sum.map_inr,
      assocEquiv_val, blockEquiv_val_inl, blockEquiv_val_inr, Equiv.refl_apply]
    omega

/-- **Compatibility with the block exchange.** -/
lemma mulPos_swap {i j : ℕ} {U : SimplexCategoryᵒᵖ} (x : Tup X (FinU.{u} (i + 1)) U) (y : Tup X (FinU.{u} (j + 1)) U) :
    reTup (blockEquiv.{u} (j + 1) (i + 1)) (sumTup y x) =
      reTup (((blockEquiv.{u} (i + 1) (j + 1)).symm.trans (Equiv.sumComm _ _)).trans (blockEquiv.{u} (j + 1) (i + 1)))
        (reTup (blockEquiv.{u} (i + 1) (j + 1)) (sumTup x y)) := by
  rw [sumTup_comm y x, reTup_trans, reTup_trans]
  refine reTup_congr ?_ _
  ext c
  simp

variable (X)

/-- The zero-rank maps are the cartesian-unit identifications: isomorphisms, since `F_X(0)` is a point. -/
instance (j : ℕ) : IsIso (mulZeroLeft X j) := by
  refine ⟨⟨{ app := fun U => ⟨fun v => (PUnit.unit, v), rfl⟩, naturality := fun _ _ _ => rfl }, ?_, ?_⟩⟩
  · exact NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun p => Prod.ext rfl rfl))
  · rfl

instance (i : ℕ) : IsIso (mulZeroRight X i) := by
  refine ⟨⟨{ app := fun U => ⟨fun v => (v, PUnit.unit), rfl⟩, naturality := fun _ _ _ => rfl }, ?_, ?_⟩⟩
  · exact NatTrans.ext (funext fun U => Pointed.Hom.ext (funext fun p => Prod.ext rfl rfl))
  · rfl

end SmashPow

universe u

end StableAdams.SectionedFibrationClassification
