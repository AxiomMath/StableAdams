module

public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The finite-chain poset of a direct category: chains, face selections, the last-object functor
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace ChainPoset

section Basic

variable {D : Type u} [SmallCategory D]

/-- An arrow is a nonidentity arrow when it is not `eqToHom h` for any `h : x = y`. -/
def NonId {x y : D} (f : x ⟶ y) : Prop := ∀ h : x = y, f ≠ eqToHom h

variable (D) in
/-- A nonempty finite chain `d₀ → ⋯ → d_m` (`m = len`, possibly `0`) of nonidentity arrows of `D`,
recorded with all its objects and arrows as a functor `Fin (m + 1) ⥤ D`. -/
structure Chain : Type u where
  /-- The length `m` (the chain has `m + 1` objects). -/
  len : ℕ
  /-- The objects and arrows of the chain. -/
  arrows : ComposableArrows D len
  /-- Successive arrows are nonidentity arrows. -/
  nonId : ∀ i : Fin len, NonId (arrows.map (homOfLE (Fin.castSucc_lt_succ (i := i)).le))

namespace Chain

/-- The last object of a chain. -/
abbrev top (σ : Chain D) : D := σ.arrows.obj (Fin.last σ.len)

/-- **All objects and arrows are data.** Two chains of the same length are equal exactly when
their functors `Fin (m + 1) ⥤ D` are equal; parallel unequal arrows give unequal chains. -/
lemma mk_eq_mk_iff {m : ℕ} {X Y : ComposableArrows D m} (hX hY) :
    (⟨m, X, hX⟩ : Chain D) = ⟨m, Y, hY⟩ ↔ X = Y := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; rfl

end Chain

/-- `σ ≤ τ` when `σ = τ ∘ δ` (including all arrows) for a strictly increasing `δ`. -/
def Le (σ τ : Chain D) : Prop :=
  ∃ δ : Fin (σ.len + 1) → Fin (τ.len + 1), ∃ hδ : StrictMono δ,
    σ.arrows = hδ.monotone.functor ⋙ τ.arrows

/-- The face-selection partial order. -/
instance : PartialOrder (Chain D) where
  le := Le
  le_refl σ := ⟨id, strictMono_id, rfl⟩
  le_trans σ τ ρ := by
    rintro ⟨δ₁, h₁, e₁⟩ ⟨δ₂, h₂, e₂⟩
    exact ⟨δ₂ ∘ δ₁, h₂.comp h₁, by rw [e₁, e₂]; rfl⟩
  le_antisymm := by
    rintro ⟨m, X, hX⟩ ⟨n, Y, hY⟩ ⟨δ₁, h₁, e₁⟩ ⟨δ₂, h₂, e₂⟩
    have hmn : m = n := by
      have a := Fintype.card_le_of_injective δ₁ h₁.injective
      have b := Fintype.card_le_of_injective δ₂ h₂.injective
      simp only [Fintype.card_fin] at a b
      omega
    subst hmn
    have : δ₁ = id := h₁.eq_id
    subst this
    exact (Chain.mk_eq_mk_iff hX hY).2 e₁

lemma le_def (σ τ : Chain D) : σ ≤ τ ↔ ∃ δ : Fin (σ.len + 1) → Fin (τ.len + 1),
    ∃ hδ : StrictMono δ, σ.arrows = hδ.monotone.functor ⋙ τ.arrows := Iff.rfl

/-- A map of a chain between equal indices is an `eqToHom`. -/
lemma map_homOfLE_of_eq {k : ℕ} (X : ComposableArrows D k) {a b : Fin (k + 1)} (h : a ≤ b)
    (hab : a = b) : X.map (homOfLE h) = eqToHom (congrArg X.obj hab) := by
  subst hab
  rw [show homOfLE h = 𝟙 a from Subsingleton.elim _ _, X.map_id, eqToHom_refl]

/-- The composite of two maps of a chain. -/
lemma map_homOfLE_comp {k : ℕ} (X : ComposableArrows D k) {a b c : Fin (k + 1)} (h : a ≤ b)
    (h' : b ≤ c) :
    X.map (homOfLE h) ≫ X.map (homOfLE h') = X.map (homOfLE (h.trans h')) := by
  rw [← X.map_comp]; rfl

/-! ### Heights -/

variable (ht : D → ℕ)
  (hht : ∀ {x y : D} (f : x ⟶ y), (∀ h : x = y, f ≠ eqToHom h) → ht x < ht y)

include hht in
/-- Every arrow weakly increases the height. -/
lemma ht_le_of_hom {x y : D} (f : x ⟶ y) : ht x ≤ ht y := by
  by_cases hf : NonId f
  · exact (hht f hf).le
  · simp only [NonId, not_forall, not_not] at hf
    obtain ⟨h, -⟩ := hf
    rw [h]

/-- An arrow which strictly increases the height is a nonidentity arrow. -/
lemma nonId_of_ht_lt {x y : D} (f : x ⟶ y) (h : ht x < ht y) : NonId f := by
  rintro rfl -
  exact lt_irrefl _ h

namespace Chain

include hht in
/-- Heights strictly increase along a chain. -/
lemma strictMono_ht (σ : Chain D) : StrictMono fun i => ht (σ.arrows.obj i) :=
  Fin.strictMono_iff_lt_succ.2 fun i => hht _ (σ.nonId i)

include hht in
/-- The objects of a chain are distinct. -/
lemma obj_injective (σ : Chain D) : Function.Injective σ.arrows.obj :=
  Function.Injective.of_comp (f := ht) (σ.strictMono_ht ht hht).injective

end Chain

include hht in
/-- **Face selections are unique.** -/
lemma face_unique {σ τ : Chain D} {δ δ' : Fin (σ.len + 1) → Fin (τ.len + 1)}
    (hδ : StrictMono δ) (hδ' : StrictMono δ')
    (e : σ.arrows = hδ.monotone.functor ⋙ τ.arrows)
    (e' : σ.arrows = hδ'.monotone.functor ⋙ τ.arrows) : δ = δ' := by
  funext i
  apply τ.obj_injective ht hht
  exact (Functor.congr_obj e i).symm.trans (Functor.congr_obj e' i)

/-- The terminal tail of `τ` from the selected last object of `σ` to the last object of `τ`. -/
def tail {σ τ : Chain D} (δ : Fin (σ.len + 1) → Fin (τ.len + 1)) (hδ : StrictMono δ)
    (e : σ.arrows = hδ.monotone.functor ⋙ τ.arrows) : σ.top ⟶ τ.top :=
  eqToHom (Functor.congr_obj e (Fin.last _)) ≫ τ.arrows.map (homOfLE (Fin.le_last _))

include hht in
lemma tail_eq {σ τ : Chain D} {δ δ' : Fin (σ.len + 1) → Fin (τ.len + 1)}
    (hδ : StrictMono δ) (hδ' : StrictMono δ')
    (e : σ.arrows = hδ.monotone.functor ⋙ τ.arrows)
    (e' : σ.arrows = hδ'.monotone.functor ⋙ τ.arrows) : tail δ hδ e = tail δ' hδ' e' := by
  obtain rfl := face_unique ht hht hδ hδ' e e'
  rfl

/-- The witnesses of `σ ≤ τ`, chosen. -/
noncomputable def faceOf {σ τ : Chain D} (h : σ ≤ τ) : Fin (σ.len + 1) → Fin (τ.len + 1) :=
  ((le_def σ τ).1 h).choose

lemma strictMono_faceOf {σ τ : Chain D} (h : σ ≤ τ) : StrictMono (faceOf h) :=
  ((le_def σ τ).1 h).choose_spec.choose

lemma arrows_eq_faceOf {σ τ : Chain D} (h : σ ≤ τ) :
    σ.arrows = (strictMono_faceOf h).monotone.functor ⋙ τ.arrows :=
  ((le_def σ τ).1 h).choose_spec.choose_spec

include hht in
/-- **The last-object functor `ℓ_D : P(D) ⥤ D`.** On `σ ≤ τ` it is the terminal tail of `τ` from
the selected last object of `σ`. -/
noncomputable def last : Chain D ⥤ D where
  obj σ := σ.top
  map {σ τ} h := tail _ (strictMono_faceOf h.le) (arrows_eq_faceOf h.le)
  map_id σ := by
    rw [tail_eq ht hht (strictMono_faceOf (𝟙 σ).le) strictMono_id (arrows_eq_faceOf (𝟙 σ).le) (show σ.arrows =
      (strictMono_id (α := Fin (σ.len + 1))).monotone.functor ⋙ σ.arrows from rfl)]
    simp [tail]
  map_comp {σ τ ρ} f g := by
    obtain ⟨δ₁, h₁, e₁⟩ := f.le
    obtain ⟨δ₂, h₂, e₂⟩ := g.le
    have e₁₂ : σ.arrows = (h₂.comp h₁).monotone.functor ⋙ ρ.arrows := by rw [e₁, e₂]; rfl
    rw [tail_eq ht hht (strictMono_faceOf (f ≫ g).le) (h₂.comp h₁) (arrows_eq_faceOf (f ≫ g).le) e₁₂,
      tail_eq ht hht (strictMono_faceOf f.le) h₁ (arrows_eq_faceOf f.le) e₁,
      tail_eq ht hht (strictMono_faceOf g.le) h₂ (arrows_eq_faceOf g.le) e₂]
    simp only [tail]
    rw [Functor.congr_hom e₂ (homOfLE (Fin.le_last (δ₁ (Fin.last _))))]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      Functor.comp_map]
    rw [← Functor.map_comp]
    congr 2

@[simp] lemma last_obj (σ : Chain D) : (last ht hht).obj σ = σ.top := rfl

/-- `ℓ_D` on `σ ≤ τ`, computed from any witness. -/
lemma last_map {σ τ : Chain D} (f : σ ⟶ τ) (δ : Fin (σ.len + 1) → Fin (τ.len + 1))
    (hδ : StrictMono δ) (e : σ.arrows = hδ.monotone.functor ⋙ τ.arrows) :
    (last ht hht).map f = tail δ hδ e :=
  tail_eq ht hht (strictMono_faceOf f.le) hδ (arrows_eq_faceOf f.le) e

/-- `ℓ_D` on `σ ≤ τ` with equal last objects is an `eqToHom`. -/
lemma last_map_eq_eqToHom {σ τ : Chain D} (f : σ ⟶ τ) (h : σ.top = τ.top) :
    (last ht hht).map f = eqToHom h := by
  obtain ⟨δ, hδ, e⟩ := f.le
  rw [last_map ht hht f δ hδ e, tail]
  have hl : δ (Fin.last _) = Fin.last _ :=
    τ.obj_injective ht hht ((Functor.congr_obj e (Fin.last _)).symm.trans h)
  rw [map_homOfLE_of_eq _ _ hl, eqToHom_trans]

end Basic

end ChainPoset

end StableAdams.ArithmeticFractureSquare
