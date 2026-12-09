module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Ordered products along a cut set in a finite linear order

Generic tool for `free-resolution-coherent-source-map`. Let `J` be a finite linear order, `D` a
category, `o : J → D` objects, `S ⊆ J` a set of cut points and `φ s t : o s ⟶ o t` (`s < t`)
arrows. For `a ≤ b`, `pathProd o S φ a b` is the composite
`φ a s₁ ≫ φ s₁ s₂ ≫ ⋯ ≫ φ sₖ b` along the consecutive points `a < s₁ < ⋯ < sₖ < b` of
`S ∩ (a, b)` (identity for `a = b`), defined by recursion on the next cut point `nxt S a b`.

* `pathProd_congr`, `pathProd_consec_congr`: dependence only on `S ∩ (a, b)` and on `φ` on
  (consecutive) pairs inside `[a, b]`;
* `pathProd_split`: splitting at a cut point (or an endpoint);
* `pathProd_map`: functors commute with `pathProd`;
* `pathProd_image`: direct image along a monotone map, collapsed intervals contributing
  identities.
-/

open CategoryTheory

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd

open Classical

variable {J : Type*} [LinearOrder J] [Fintype J]

/-! ### The next cut point -/

/-- The points above `a`. -/
def above (a : J) : Finset J := Finset.univ.filter (a < ·)

lemma card_above_lt {a s : J} (h : a < s) : (above s).card < (above a).card := by
  refine Finset.card_lt_card ⟨fun t ht => ?_, fun hsub => ?_⟩
  · simp only [above, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    exact h.trans ht
  · have : s ∈ above s := hsub (by simp [above, h])
    simp [above] at this

/-- Induction upward along a finite linear order. -/
theorem ind_above {P : J → Prop} (h : ∀ a, (∀ s, a < s → P s) → P a) (a : J) : P a := by
  induction hn : (above a).card using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    exact h a fun s hs => ih _ (hn ▸ card_above_lt hs) s rfl

/-- The candidates for the next cut point. -/
def cand (S : Set J) (a b : J) : Finset J := Finset.univ.filter fun t => t ∈ S ∧ a < t ∧ t < b

/-- **The next cut point** after `a` towards `b` (or `b`). -/
def nxt (S : Set J) (a b : J) : J := if h : (cand S a b).Nonempty then (cand S a b).min' h else b

variable {S : Set J} {a b : J}

lemma nxt_le (hab : a ≤ b) : nxt S a b ≤ b := by
  unfold nxt
  split_ifs with h
  · have := (cand S a b).min'_mem h
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2.2.le
  · exact le_rfl

lemma lt_nxt (hab : a < b) : a < nxt S a b := by
  unfold nxt
  split_ifs with h
  · have := (cand S a b).min'_mem h
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this.2.1
  · exact hab

lemma nxt_mem_or : nxt S a b ∈ S ∨ nxt S a b = b := by
  unfold nxt
  split_ifs with h
  · have := (cand S a b).min'_mem h
    simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact Or.inl this.1
  · exact Or.inr rfl

lemma not_mem_of_lt_nxt {t : J} (h1 : a < t) (h2 : t < nxt S a b) : t ∉ S := by
  intro ht
  unfold nxt at h2
  split_ifs at h2 with h
  · have : t ∈ cand S a b := by
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨ht, h1, h2.trans_le ?_⟩
      have := (cand S a b).min'_mem h
      simp only [cand, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this.2.2.le
    exact absurd ((cand S a b).min'_le t this) (not_le.2 h2)
  · exact h ⟨t, by simp [cand, ht, h1, h2]⟩

/-- Characterization of the next cut point. -/
lemma nxt_eq_of {s : J} (hs : s ∈ S ∨ s = b) (has : a < s) (hsb : s ≤ b)
    (hmin : ∀ t, a < t → t < s → t ∉ S) : nxt S a b = s := by
  have hab : a < b := has.trans_le hsb
  rcases lt_trichotomy (nxt S a b) s with h | h | h
  · rcases nxt_mem_or (S := S) (a := a) (b := b) with h' | h'
    · exact absurd h' (hmin _ (lt_nxt hab) h)
    · rw [h'] at h
      exact absurd hsb (not_le.2 h)
  · exact h
  · rcases hs with hs | hs
    · exact absurd hs (not_mem_of_lt_nxt has h)
    · rw [hs] at h
      exact absurd (nxt_le hab.le) (not_le.2 h)

/-! ### The product -/

variable {D : Type*} [Category D] (o : J → D)

/-- **The ordered product along the cut points of `S` in `[a, b]`.** -/
def pathProd (S : Set J) (φ : ∀ s t : J, s < t → (o s ⟶ o t)) (a b : J) (hab : a ≤ b) :
    o a ⟶ o b :=
  if h : a = b then eqToHom (congrArg o h)
  else φ a (nxt S a b) (lt_nxt (lt_of_le_of_ne hab h)) ≫ pathProd S φ (nxt S a b) b (nxt_le hab)
termination_by (above a).card
decreasing_by exact card_above_lt (lt_nxt (lt_of_le_of_ne hab h))

variable {o} (φ : ∀ s t : J, s < t → (o s ⟶ o t))

@[simp] lemma pathProd_self (S : Set J) (a : J) (h : a ≤ a) : pathProd o S φ a a h = 𝟙 (o a) := by
  rw [pathProd]
  simp

lemma pathProd_lt (S : Set J) {a b : J} (hab : a < b) (h : a ≤ b) :
    pathProd o S φ a b h =
      φ a (nxt S a b) (lt_nxt hab) ≫ pathProd o S φ (nxt S a b) b (nxt_le h) := by
  rw [pathProd]
  exact dite_eq_right hab.ne

/-- One step, at a named next cut point. -/
lemma pathProd_step (S : Set J) {a b : J} (hab : a < b) (h : a ≤ b) (s : J) (hs : nxt S a b = s) :
    pathProd o S φ a b h =
      φ a s (hs ▸ lt_nxt hab) ≫ pathProd o S φ s b (hs ▸ nxt_le h) := by
  subst hs
  exact pathProd_lt φ S hab h

/-- Dependence only on the cut points inside `(a, b)` and on `φ` inside `[a, b]`. -/
theorem pathProd_congr (S S' : Set J) (φ' : ∀ s t : J, s < t → (o s ⟶ o t)) (b : J) :
    ∀ a (hab : a ≤ b), (∀ t, a < t → t < b → (t ∈ S ↔ t ∈ S')) →
      (∀ s t (h : s < t), a ≤ s → t ≤ b → φ s t h = φ' s t h) →
      pathProd o S φ a b hab = pathProd o S' φ' a b hab := by
  intro a
  induction a using ind_above with
  | h a ih =>
  intro hab hS hφ
  rcases hab.lt_or_eq with hlt | rfl
  · have hmem : nxt S a b ∈ S' ∨ nxt S a b = b := by
      rcases nxt_mem_or (S := S) (a := a) (b := b) with h | h
      · rcases (nxt_le (S := S) hlt.le).lt_or_eq with h' | h'
        · exact Or.inl ((hS _ (lt_nxt hlt) h').1 h)
        · exact Or.inr h'
      · exact Or.inr h
    have hn : nxt S' a b = nxt S a b := nxt_eq_of hmem (lt_nxt hlt) (nxt_le hlt.le)
      (fun t h1 h2 ht => not_mem_of_lt_nxt (S := S) h1 h2
        ((hS t h1 (h2.trans_le (nxt_le hlt.le))).2 ht))
    rw [pathProd_step φ S hlt hab _ rfl, pathProd_step φ' S' hlt hab _ hn,
      hφ _ _ _ le_rfl (nxt_le hlt.le),
      ih _ (lt_nxt (S := S) hlt) (nxt_le hlt.le)
        (fun t h1 h2 => hS t ((lt_nxt hlt).trans h1) h2)
        (fun s t h h1 h2 => hφ s t h ((lt_nxt hlt).le.trans h1) h2)]
  · simp

/-- Dependence only on `φ` on consecutive pairs of `S` inside `[a, b]`. -/
theorem pathProd_consec_congr (S : Set J) (φ' : ∀ s t : J, s < t → (o s ⟶ o t)) (b : J) :
    ∀ a (hab : a ≤ b),
      (∀ s t (h : s < t), a ≤ s → t ≤ b → (∀ r, s < r → r < t → r ∉ S) → φ s t h = φ' s t h) →
      pathProd o S φ a b hab = pathProd o S φ' a b hab := by
  intro a
  induction a using ind_above with
  | h a ih =>
  intro hab hφ
  rcases hab.lt_or_eq with hlt | rfl
  · rw [pathProd_lt φ S hlt, pathProd_lt φ' S hlt,
      hφ _ _ _ le_rfl (nxt_le hlt.le) (fun r h1 h2 => not_mem_of_lt_nxt h1 h2),
      ih _ (lt_nxt hlt) (nxt_le hlt.le)
        (fun s t h h1 h2 hc => hφ s t h ((lt_nxt hlt).le.trans h1) h2 hc)]
  · simp

/-- A single step: no cut point strictly inside. -/
lemma pathProd_single (S : Set J) {a b : J} (hab : a < b) (h : ∀ r, a < r → r < b → r ∉ S) :
    pathProd o S φ a b hab.le = φ a b hab := by
  rw [pathProd_step φ S hab hab.le b (nxt_eq_of (Or.inr rfl) hab le_rfl h)]
  simp

/-- Splitting at a cut point or an endpoint. -/
theorem pathProd_split (S : Set J) {k b : J} (hk : k ∈ S ∨ k = b) (hkb : k ≤ b) :
    ∀ a (hak : a ≤ k), pathProd o S φ a b (hak.trans hkb) =
      pathProd o S φ a k hak ≫ pathProd o S φ k b hkb := by
  intro a
  induction a using ind_above with
  | h a ih =>
  intro hak
  rcases hak.lt_or_eq with hlt | rfl
  · have hn : nxt S a b = nxt S a k := by
      rcases hk with hk | rfl
      · refine nxt_eq_of ?_ (lt_nxt hlt) ((nxt_le hlt.le).trans hkb) ?_
        · rcases nxt_mem_or (S := S) (a := a) (b := k) with h | h
          · exact Or.inl h
          · rw [h]; exact Or.inl hk
        · intro t h1 h2 ht
          rcases lt_or_ge t k with htk | htk
          · exact not_mem_of_lt_nxt (S := S) (b := k) h1 h2 ht
          · exact absurd (h2.trans_le (nxt_le hlt.le)) (not_lt.2 htk)
      · rfl
    rw [pathProd_step φ S (hlt.trans_le hkb) (hak.trans hkb) _ hn, pathProd_lt φ S hlt hak,
      Category.assoc, ih _ (lt_nxt hlt) (nxt_le hlt.le)]
  · simp

/-- **Functors commute with ordered products.** -/
theorem pathProd_map {E : Type*} [Category E] (G : D ⥤ E) (S : Set J) (b : J) :
    ∀ a (hab : a ≤ b), G.map (pathProd o S φ a b hab) =
      pathProd (fun s => G.obj (o s)) S (fun s t h => G.map (φ s t h)) a b hab := by
  intro a
  induction a using ind_above with
  | h a ih =>
  intro hab
  rcases hab.lt_or_eq with hlt | rfl
  · rw [pathProd_lt _ S hlt, pathProd_lt _ S hlt, G.map_comp, ih _ (lt_nxt hlt)]
  · simp

/-- **Direct images along a monotone map**: collapsed intervals contribute identities. -/
theorem pathProd_image {J' : Type*} [LinearOrder J'] [Fintype J'] (u : J → J') (hu : Monotone u)
    (o' : J' → D) (S : Set J) (φu : ∀ s t : J, s < t → (o' (u s) ⟶ o' (u t)))
    (Φ : ∀ s t : J', s ≤ t → (o' s ⟶ o' t)) (hΦ : ∀ s h, Φ s s h = 𝟙 (o' s))
    (hφ : ∀ s t (h : s < t), φu s t h = Φ (u s) (u t) (hu h.le)) (b : J) :
    ∀ a (hab : a ≤ b), pathProd (fun s => o' (u s)) S φu a b hab =
      pathProd o' (u '' S) (fun s t h => Φ s t h.le) (u a) (u b) (hu hab) := by
  intro a
  induction a using ind_above with
  | h a ih =>
  intro hab
  rcases hab.lt_or_eq with hlt | rfl
  · set s := nxt S a b with hs
    have hsS : s ∈ S ∨ s = b := nxt_mem_or
    have has : a < s := lt_nxt hlt
    have hsb : s ≤ b := nxt_le hlt.le
    have hmin : ∀ t, a < t → t < s → t ∉ S := fun t h1 h2 => not_mem_of_lt_nxt h1 h2
    rw [pathProd_step _ S hlt hab s hs.symm, hφ, ih s has hsb]
    rcases (hu has.le).lt_or_eq with hlt' | heq
    · have hn : nxt (u '' S) (u a) (u b) = u s := by
        refine nxt_eq_of (hsS.imp (fun h => ⟨s, h, rfl⟩) (congrArg u)) hlt' (hu hsb) ?_
        rintro _ h1 h2 ⟨t, ht, rfl⟩
        have hat : a < t := lt_of_not_ge fun h => absurd (hu h) (not_le.2 h1)
        have hts : t < s := lt_of_not_ge fun h => absurd (hu h) (not_le.2 h2)
        exact hmin t hat hts ht
      rw [pathProd_step _ (u '' S) (hlt'.trans_le (hu hsb)) (hu hab) (u s) hn]
    · have key : ∀ (x y : J') (hxy : x = y) (h1 : x ≤ y) (h2 : y ≤ u b),
          Φ x y h1 ≫ pathProd o' (u '' S) (fun s t h => Φ s t h.le) y (u b) h2 =
            pathProd o' (u '' S) (fun s t h => Φ s t h.le) x (u b) (h1.trans h2) := by
        rintro x y rfl h1 h2
        rw [hΦ, Category.id_comp]
      exact key _ _ heq _ _
  · simp

end StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.PathProd
