module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.TransportAlongIso
public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanFree
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.FreeLength
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GraphRetraction
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free lengths on path categories and on the degreewise categories of a rigidification

* `pathLen V`: the path length is a free length on the path category `Paths V` of any quiver
  `V : Type u` with `Quiver.{u + 1}` (Mathlib `Quiver.Path`);
* `FreeLen.transfer`: a free length transports along an isomorphism of categories given by functor
  equations `Φ ⋙ Ψ = 𝟭`, `Ψ ⋙ Φ = 𝟭`;
* **`rigLen K q`**: a free length on the degree-`q` category of the rigidification `𝔖 K`, through
  the Dwyer–Kan free presentation `rigFree (𝟙 K)` (`phiF`/`psiF`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

/-! ### Path categories -/

section Paths

variable {V : Type*} [Quiver V]

lemma path_split {a c : V} (p : Quiver.Path a c) : ∀ (k : ℕ), k ≤ p.length →
    ∃ (b : V) (g : Quiver.Path a b) (h : Quiver.Path b c), g.comp h = p ∧ g.length = k := by
  induction p with
  | nil =>
    intro k hk
    exact ⟨a, .nil, .nil, rfl, by simp at hk; simp [hk]⟩
  | cons p e ih =>
    intro k hk
    rcases Nat.lt_or_ge p.length k with h | h
    · refine ⟨_, p.cons e, .nil, rfl, ?_⟩
      simp at hk ⊢; omega
    · obtain ⟨b, g, h', rfl, hg⟩ := ih k h
      exact ⟨b, g, h'.cons e, rfl, hg⟩

lemma path_uniq {a c : V} {b b' : V} (g : Quiver.Path a b)
    (h₀ : Quiver.Path b c) (g' : Quiver.Path a b') (h' : Quiver.Path b' c) :
    g.comp h₀ = g'.comp h' → g.length = g'.length → b = b' ∧ HEq g g' ∧ HEq h₀ h' := by
  induction h₀ generalizing b' with
  | nil =>
    intro e hl
    have hl' := congrArg Quiver.Path.length e
    simp only [Quiver.Path.comp_nil, Quiver.Path.length_comp] at hl'
    have h0 : h'.length = 0 := by omega
    obtain rfl := Quiver.Path.eq_of_length_zero h' h0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero h' h0
    exact ⟨rfl, heq_of_eq e, HEq.rfl⟩
  | cons h₀ e₀ ih =>
    intro e hl
    cases h' with
    | nil =>
      have hl' := congrArg Quiver.Path.length e
      simp only [Quiver.Path.comp_cons, Quiver.Path.comp_nil, Quiver.Path.length_cons,
        Quiver.Path.length_comp] at hl'
      omega
    | cons h₁ e₁ =>
      simp only [Quiver.Path.comp_cons] at e
      have hb := Quiver.Path.obj_eq_of_cons_eq_cons e
      subst hb
      have e1 := Quiver.Path.heq_of_cons_eq_cons e
      have e2 := Quiver.Path.hom_heq_of_cons_eq_cons e
      obtain ⟨rfl, hg, hh⟩ := ih g' h₁ (eq_of_heq e1) hl
      exact ⟨rfl, hg, by rw [eq_of_heq hh, eq_of_heq e2]⟩

open StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF in
/-- **The path length is a free length on a path category** `Cf M E = Paths (M ⊔ E)`. -/
def pathLen {O : Type u} (M E : O → O → Type u) : FreeLen (Cf M E) where
  len f := Quiver.Path.length (V := MEQ M E) f
  len_comp f g := Quiver.Path.length_comp (V := MEQ M E) f g
  eq_id {x y} f h := by
    have e := Quiver.Path.eq_of_length_zero (V := MEQ M E) f h
    change x = y at e
    subst e
    exact ⟨rfl, heq_of_eq (Quiver.Path.eq_nil_of_length_zero (V := MEQ M E) f h)⟩
  split f k hk := path_split (V := MEQ M E) f k hk
  uniq g h g' h' e hl := path_uniq (V := MEQ M E) g h g' h' e hl

end Paths

/-! ### Transport along an isomorphism of categories -/

section Transfer

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (L : FreeLen C) (Φ : C ⥤ D) (Ψ : D ⥤ C)
  (hΦΨ : Φ ⋙ Ψ = 𝟭 C) (hΨΦ : Ψ ⋙ Φ = 𝟭 D)

lemma map_heq_of {F : C ⥤ D} {a a' b b' : C} (ha : a = a') (hb : b = b') {g : a ⟶ b}
    {g' : a' ⟶ b'} (h : HEq g g') : HEq (F.map g) (F.map g') := by
  subst ha hb; rw [eq_of_heq h]

include hΨΦ in
lemma obj_back (x : D) : Φ.obj (Ψ.obj x) = x := Functor.congr_obj hΨΦ x

include hΨΦ in
lemma map_back {x y : D} (f : x ⟶ y) : HEq (Φ.map (Ψ.map f)) f := by
  have := Functor.congr_hom hΨΦ f
  rw [← conj_eqToHom_iff_heq _ _ (obj_back Φ Ψ hΨΦ x) (obj_back Φ Ψ hΨΦ y)]
  simpa using this

include hΦΨ in
lemma obj_fwd (x : C) : Ψ.obj (Φ.obj x) = x := Functor.congr_obj hΦΨ x

include hΦΨ in
lemma map_fwd {x y : C} (f : x ⟶ y) : HEq (Ψ.map (Φ.map f)) f := by
  have := Functor.congr_hom hΦΨ f
  rw [← conj_eqToHom_iff_heq _ _ (obj_fwd Φ Ψ hΦΨ x) (obj_fwd Φ Ψ hΦΨ y)]
  simpa using this

/-- **Transport of a free length along an isomorphism of categories.** -/
def FreeLen.transfer : FreeLen D where
  len f := L.len (Ψ.map f)
  len_comp f g := by rw [Ψ.map_comp, L.len_comp]
  eq_id {x y} f h := by
    obtain ⟨e, he⟩ := L.eq_id (Ψ.map f) h
    have hxy : x = y := (obj_back Φ Ψ hΨΦ x).symm.trans ((congrArg Φ.obj e).trans
      (obj_back Φ Ψ hΨΦ y))
    refine ⟨hxy, ?_⟩
    have h1 := (map_back Φ Ψ hΨΦ f).symm.trans (map_heq_of (F := Φ) rfl e.symm he)
    rw [Φ.map_id] at h1
    refine h1.trans ?_
    rw [obj_back Φ Ψ hΨΦ x]
  split {x z} f k hk := by
    obtain ⟨y, g, h, e, hg⟩ := L.split (Ψ.map f) k hk
    refine ⟨Φ.obj y, eqToHom (obj_back Φ Ψ hΨΦ x).symm ≫ Φ.map g,
      Φ.map h ≫ eqToHom (obj_back Φ Ψ hΨΦ z), ?_, ?_⟩
    · rw [Category.assoc, ← Category.assoc (Φ.map g), ← Φ.map_comp, e]
      have := (conj_eqToHom_iff_heq _ _ (obj_back Φ Ψ hΨΦ x) (obj_back Φ Ψ hΨΦ z)).2
        (map_back Φ Ψ hΨΦ f)
      rw [this]
      simp
    · rw [Ψ.map_comp, L.len_comp, eqToHom_map, FreeLen.len_eqToHom, zero_add, ← hg]
      exact L.len_heq (obj_fwd Φ Ψ hΦΨ _) (obj_fwd Φ Ψ hΦΨ _) (map_fwd Φ Ψ hΦΨ g)
  uniq {x y y' z} g h g' h' e hl := by
    have e' := congrArg Ψ.map e
    rw [Ψ.map_comp, Ψ.map_comp] at e'
    obtain ⟨hy, hg, hh⟩ := L.uniq _ _ _ _ e' hl
    have hy' : y = y' := (obj_back Φ Ψ hΨΦ y).symm.trans ((congrArg Φ.obj hy).trans
      (obj_back Φ Ψ hΨΦ y'))
    refine ⟨hy', ?_, ?_⟩
    · exact (map_back Φ Ψ hΨΦ g).symm.trans ((map_heq_of (F := Φ) rfl hy hg).trans
        (map_back Φ Ψ hΨΦ g'))
    · exact (map_back Φ Ψ hΨΦ h).symm.trans ((map_heq_of (F := Φ) hy rfl hh).trans
        (map_back Φ Ψ hΨΦ h'))

end Transfer

/-! ### The degreewise categories of a rigidification -/

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap in
/-- **A free length on `(𝔖 K)_q`** (normal-word length, through the free presentation). -/
def rigLen (K : SSet.{u}) (q : ℕ) : FreeLen (Deg (RigS K) q) :=
  FreeLen.transfer (pathLen _ _) ((rigFree (𝟙 K) (TotalMarkingReduction.idK_surj K)).Φ q)
    ((rigFree (𝟙 K) (TotalMarkingReduction.idK_surj K)).Ψ q) ((rigFree (𝟙 K) (TotalMarkingReduction.idK_surj K)).ΦΨ q)
    ((rigFree (𝟙 K) (TotalMarkingReduction.idK_surj K)).ΨΦ q)

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
