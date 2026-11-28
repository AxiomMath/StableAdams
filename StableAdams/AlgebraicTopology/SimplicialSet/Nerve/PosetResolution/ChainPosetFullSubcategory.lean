module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPoset
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.PosetResolution.ChainPosetAppend
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full subcategories, intersections and the empty case for the chain poset
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace ChainPoset

variable {D : Type u} [SmallCategory D]

section Full

variable (P : ObjectProperty D)

/-- The chains all of whose vertices (hence arrows) lie in the full subcategory on `P`. -/
def InFull : ObjectProperty (Chain D) := fun σ => ∀ i, P (σ.arrows.obj i)

lemma eqToHom_hom_full {x y : P.FullSubcategory} (h : x = y) :
    (eqToHom h).hom = eqToHom (congrArg (·.obj) h) := by
  subst h; rfl

lemma nonId_ι_map {x y : P.FullSubcategory} (f : x ⟶ y) (hf : NonId f) : NonId (P.ι.map f) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  rintro (h : x = y) hfh
  subst h
  exact hf rfl (ObjectProperty.hom_ext _ (by simpa using hfh))

lemma nonId_lift_map {k : ℕ} (X : ComposableArrows D k) (hX : ∀ i, P (X.obj i))
    {a b : Fin (k + 1)} (g : a ⟶ b) (hg : NonId (X.map g)) : NonId ((P.lift X hX).map g) := by
  intro h hfh
  apply hg (congrArg (·.obj) h)
  rw [show X.map g = ((P.lift X hX).map g).hom from rfl, hfh, eqToHom_hom_full]

/-- A chain of the full subcategory, as a chain of `D`. -/
def ofFull (σ : Chain P.FullSubcategory) : Chain D :=
  ⟨σ.len, σ.arrows ⋙ P.ι, fun i => nonId_ι_map P _ (σ.nonId i)⟩

lemma inFull_ofFull (σ : Chain P.FullSubcategory) : InFull P (ofFull P σ) :=
  fun i => (σ.arrows.obj i).2

/-- A chain of `D` in the full subposet, as a chain of the full subcategory. -/
def toFull (σ : Chain D) (hσ : InFull P σ) : Chain P.FullSubcategory :=
  ⟨σ.len, P.lift σ.arrows hσ, fun i => nonId_lift_map P _ hσ _ (σ.nonId i)⟩

lemma lift_congr {k : ℕ} {G₁ G₂ : ComposableArrows D k} (e : G₁ = G₂) (h₁ : ∀ i, P (G₁.obj i))
    (h₂ : ∀ i, P (G₂.obj i)) : P.lift G₁ h₁ = P.lift G₂ h₂ := by
  subst e; rfl

/-- **Face selections are the same in the full subcategory as in `D`.** -/
lemma ofFull_le_ofFull_iff (σ τ : Chain P.FullSubcategory) :
    ofFull P σ ≤ ofFull P τ ↔ σ ≤ τ := by
  constructor
  · rintro ⟨δ, hδ, e⟩
    exact ⟨δ, hδ, lift_congr P e (fun i => (σ.arrows.obj i).2)
      (fun i => (τ.arrows.obj (δ i)).2)⟩
  · rintro ⟨δ, hδ, e⟩
    exact ⟨δ, hδ, congrArg (· ⋙ P.ι) e⟩

lemma ofFull_monotone : Monotone (ofFull P) := fun _ _ h => (ofFull_le_ofFull_iff P _ _).2 h

/-- The inclusion functor `P(D') ⥤ P(D)`. -/
def fullInclusion : Chain P.FullSubcategory ⥤ Chain D := (ofFull_monotone P).functor

variable (ht : D → ℕ)
  (hht : ∀ {x y : D} (f : x ⟶ y), (∀ h : x = y, f ≠ eqToHom h) → ht x < ht y)

include hht in
/-- The restricted height is strictly increasing on nonidentity arrows of the full subcategory. -/
lemma hht_full : ∀ {x y : P.FullSubcategory} (f : x ⟶ y),
    (∀ h : x = y, f ≠ eqToHom h) → ht x.obj < ht y.obj :=
  fun f hf => hht (P.ι.map f) (nonId_ι_map P f hf)

lemma heq_functor_map {E : Type u} [SmallCategory E] (F : D ⥤ E) {x y x' y' : D} {f : x ⟶ y}
    {f' : x' ⟶ y'} (hx : x = x') (hy : y = y') (h : f ≍ f') : F.map f ≍ F.map f' := by
  subst hx hy
  rw [eq_of_heq h]

/-- **Compatibility with the last-object functors and the inclusions.** -/
theorem fullInclusion_comp_last :
    fullInclusion P ⋙ last ht hht =
      last (fun x : P.FullSubcategory => ht x.obj) (hht_full P ht hht) ⋙ P.ι := by
  refine Functor.hext (fun _ => rfl) (fun σ τ f => ?_)
  obtain ⟨δ, hδ, e⟩ := f.le
  change (last ht hht).map (homOfLE ((ofFull_le_ofFull_iff P σ τ).2 f.le)) ≍
    P.ι.map ((last _ (hht_full P ht hht)).map f)
  rw [last_map ht hht _ δ hδ (congrArg (· ⋙ P.ι) e), last_map _ (hht_full P ht hht) f δ hδ e]
  refine (heq_eqToHom_comp _ _).trans ?_
  exact (heq_functor_map P.ι (Functor.congr_obj e _) rfl (heq_eqToHom_comp _ _)).symm

/-! ### Intersections and the empty case -/

end Full

/-- An empty category has no chains. -/
instance isEmpty_chain [IsEmpty D] : IsEmpty (Chain D) := ⟨fun σ => isEmptyElim (σ.arrows.obj 0)⟩

end ChainPoset

end StableAdams.ArithmeticFractureSquare
