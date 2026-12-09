module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.IteratedComparison
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.StandardObject
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The coordinate description of May objects and arrows

In a strict permutative category `𝒜`:

* May objects of `𝒜(n)` correspond bijectively to coordinates: singleton objects `x_t` together with
  isomorphisms `c_A : w_A ⟶ a_A` out of the ordered tensors `w_A = ⊗_{t ∈ A} x_t` with `c_∅ = 1` and
  `c_{t} = 1`. From coordinates, `i_{A,C} = c_{A∪C}⁻¹ P_{A,C} (c_A ⊗ c_C)`. Conversely,
  `c_A = γ_A⁻¹`, where `γ_A` splits off singletons in increasing order. The two constructions are
  mutually inverse.
* May arrows `a ⟶ b` correspond bijectively to families of singleton arrows `g_t : a_{t} ⟶ b_{t}`,
  via `α_A = γ_A (⊗_{t ∈ A} g_t) γ'_A⁻¹`. Composition is componentwise on the singleton labels.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

variable {𝒜 : StrictPermCat.{u}} {n : ℕ}

lemma StrictPermCat.cmp_ident_any (f : 𝒜.Mor) (a : 𝒜.Ob) : 𝒜.cmp f (𝒜.ident a) = f := by
  by_cases h : a = 𝒜.tgt f
  · exact cmp_ident f h
  · have h' : ¬𝒜.tgt f = 𝒜.src (𝒜.ident a) := by rw [𝒜.src_ident]; exact fun h' => h h'.symm
    unfold StrictPermCat.cmp
    exact dite_eq_right h'

namespace MayOb

variable (a : MayOb 𝒜 n)

/-- The splitting arrow `γ_A : a_A ⟶ w_A` along the increasing order. -/
noncomputable def γ (A : Finset (Fin n)) : 𝒜.Mor := a.γL (sl A)

lemma src_γ (A : Finset (Fin n)) : 𝒜.src (a.γ A) = a.a A := by
  rw [γ, (a.src_tgt_γL _ (sl_nodup A)).1, sl_toFinset]

lemma tgt_γ (A : Finset (Fin n)) : 𝒜.tgt (a.γ A) = wT a.sing (sl A) := (a.src_tgt_γL _ (sl_nodup A)).2.1

lemma iso_γ (A : Finset (Fin n)) : 𝒜.IsIsoMor (a.γ A) := (a.src_tgt_γL _ (sl_nodup A)).2.2

lemma γ_empty : a.γ ∅ = 𝒜.ident 𝒜.unit := by rw [γ, sl_empty]; rfl

lemma γ_single (t : Fin n) : a.γ {t} = 𝒜.ident (a.a {t}) := by
  rw [γ, sl_singleton, γL_cons, List.toFinset_nil, ii_empty_right, γL_nil, 𝒜.tensorMor_unit, cmp_ident_ident]

/-- The splitting arrows form a May arrow `a ⟶ std (a_{·})`. -/
noncomputable def γHom : MayHom a (std a.sing) where
  α := a.γ
  src_α := a.src_γ
  tgt_α := a.tgt_γ
  α_empty := a.γ_empty
  nat S T h := by
    rw [← cmp_eq, ← cmp_eq]
    have := a.γL_sh (mp S) (sl (S ∪ T)) (sl_nodup _)
    rw [filter_mp_left, filter_mp_right h, sl_toFinset, sl_toFinset, ii_eq h] at this
    exact this

lemma γ_nat (S T : Finset (Fin n)) (h : Disjoint S T) :
    𝒜.cmp (a.i S T h) (𝒜.tensorMor (a.γ S) (a.γ T)) = 𝒜.cmp (a.γ (S ∪ T)) (sh a.sing (mp S) (sl (S ∪ T))) := by
  have := a.γHom.nat S T h
  rw [← cmp_eq, ← cmp_eq] at this
  exact this

/-- The splitting arrows are the only family with unit and singleton components the identity which is
natural for the block shuffles. -/
theorem γ_unique (β : Finset (Fin n) → 𝒜.Mor) (_hβ : ∀ A, 𝒜.src (β A) = a.a A) (h0 : β ∅ = 𝒜.ident 𝒜.unit)
    (h1 : ∀ t, β {t} = 𝒜.ident (a.a {t}))
    (hn : ∀ S T (h : Disjoint S T), 𝒜.cmp (a.i S T h) (𝒜.tensorMor (β S) (β T)) =
      𝒜.cmp (β (S ∪ T)) (sh a.sing (mp S) (sl (S ∪ T)))) (A : Finset (Fin n)) : β A = a.γ A := by
  suffices H : ∀ L : List (Fin n), L.Pairwise (· < ·) → β L.toFinset = a.γL L by
    have := H (sl A) (pairwise_sl A)
    rwa [sl_toFinset] at this
  intro L
  induction L with
  | nil => intro; rw [List.toFinset_nil, h0]; rfl
  | cons t L ih =>
    intro hL
    have hL' := (List.pairwise_cons.mp hL)
    have nd : (t :: L).Nodup := hL.imp fun hab => ne_of_lt hab
    have d := disjoint_cons nd
    have e1 := hn {t} L.toFinset d
    have hsl : sl ({t} ∪ L.toFinset) = t :: L := by
      rw [← Finset.insert_eq, ← List.toFinset_cons, sl_of_pairwise hL]
    have hsh : sh a.sing (mp {t}) (t :: L) = 𝒜.ident (wT a.sing (t :: L)) := by
      rw [sh_cons_pos _ _ L (by simp), sh_none _ (fun u hu => by
        simpa using (ne_of_lt (hL'.1 u hu)).symm), tensor_ident_ident]; rfl
    rw [hsl, hsh, cmp_ident_any, ih hL'.2, h1, ← ii_eq d] at e1
    rw [List.toFinset_cons, Finset.insert_eq, ← e1, γL_cons]

lemma γ_iso_tensor (S T : Finset (Fin n)) :
    𝒜.invM (𝒜.tensorMor (a.γ S) (a.γ T)) = 𝒜.tensorMor (𝒜.invM (a.γ S)) (𝒜.invM (a.γ T)) :=
  (isIso_tensor (a.iso_γ S) (a.iso_γ T)).2

end MayOb

variable (𝒜 n) in
/-- Coordinates of May data: singleton objects `x_t` and comparison isomorphisms `c_A : w_A ⟶ a_A`
out of the ordered tensors, trivial on the empty and singleton subsets. -/
structure MayCoord where
  /-- the singleton objects -/
  x : Fin n → 𝒜.Ob
  /-- the comparison coordinates -/
  e : Finset (Fin n) → 𝒜.Mor
  src_e : ∀ A, 𝒜.src (e A) = wT x (sl A)
  iso_e : ∀ A, 𝒜.IsIsoMor (e A)
  e_empty : e ∅ = 𝒜.ident 𝒜.unit
  e_single : ∀ t, e {t} = 𝒜.ident (x t)

namespace MayCoord

lemma ext' {c d : MayCoord 𝒜 n} (hx : c.x = d.x) (he : c.e = d.e) : c = d := by
  obtain ⟨x, e, _, _, _, _⟩ := c
  obtain ⟨y, f, _, _, _, _⟩ := d
  simp only at hx he
  subst hx he
  rfl

/-- The May object of coordinates: `a_A = tgt c_A` and `i_{A,C} = c_{A∪C}⁻¹ P_{A,C} (c_A ⊗ c_C)`. -/
noncomputable def toOb (c : MayCoord 𝒜 n) : MayOb 𝒜 n := conj (W := std c.x) c.src_e c.iso_e c.e_empty

lemma toOb_a (c : MayCoord 𝒜 n) (A : Finset (Fin n)) : c.toOb.a A = 𝒜.tgt (c.e A) := rfl

lemma toOb_i (c : MayCoord 𝒜 n) (S T : Finset (Fin n)) (h : Disjoint S T) :
    c.toOb.i S T h = 𝒜.cmp (𝒜.cmp (𝒜.invM (c.e (S ∪ T))) (sh c.x (mp S) (sl (S ∪ T)))) (𝒜.tensorMor (c.e S) (c.e T)) :=
  rfl

lemma toOb_sing (c : MayCoord 𝒜 n) : c.toOb.sing = c.x := funext fun t => by
  rw [MayOb.sing, toOb_a, c.e_single, 𝒜.tgt_ident]

/-- The splitting arrows of the May object of coordinates are the inverse coordinates. -/
theorem γ_toOb (c : MayCoord 𝒜 n) (A : Finset (Fin n)) : c.toOb.γ A = 𝒜.invM (c.e A) := by
  refine (c.toOb.γ_unique (fun A => 𝒜.invM (c.e A)) (fun A => src_invM (c.iso_e A)) ?_ ?_ ?_ A).symm
  · rw [c.e_empty, invM_ident]
  · intro t
    rw [c.e_single, invM_ident, toOb_a, c.e_single, 𝒜.tgt_ident]
  · intro S T h
    rw [toOb_sing, toOb_i, ← (isIso_tensor (c.iso_e S) (c.iso_e T)).2,
      cancel_invM (isIso_tensor (c.iso_e S) (c.iso_e T)).1 (by
        rw [tgt_cmp (by rw [tgt_invM (c.iso_e _), c.src_e, src_sh]), tgt_sh, 𝒜.src_tensor, c.src_e, c.src_e,
          filter_mp_left, filter_mp_right h])]

/-- The coordinates of a May object: `x_t = a_{t}` and `c_A = γ_A⁻¹`. -/
noncomputable def ofOb (a : MayOb 𝒜 n) : MayCoord 𝒜 n where
  x := a.sing
  e A := 𝒜.invM (a.γ A)
  src_e A := by rw [src_invM (a.iso_γ A), a.tgt_γ]
  iso_e A := isIso_invM (a.iso_γ A)
  e_empty := by rw [a.γ_empty, invM_ident]
  e_single t := by rw [a.γ_single, invM_ident]

theorem toOb_ofOb (a : MayOb 𝒜 n) : (ofOb a).toOb = a := by
  refine MayOb.ext' n (funext fun A => ?_) fun S T h => ?_
  · show 𝒜.tgt (𝒜.invM (a.γ A)) = a.a A
    rw [tgt_invM (a.iso_γ A), a.src_γ]
  · rw [toOb_i]
    show 𝒜.cmp (𝒜.cmp (𝒜.invM (𝒜.invM (a.γ (S ∪ T)))) (sh a.sing (mp S) (sl (S ∪ T))))
      (𝒜.tensorMor (𝒜.invM (a.γ S)) (𝒜.invM (a.γ T))) = a.i S T h
    rw [invM_invM (a.iso_γ _), ← a.γ_iso_tensor, ← a.γ_nat S T h,
      cancel_invM (isIso_tensor (a.iso_γ S) (a.iso_γ T)).1 (by rw [a.tgt_i, 𝒜.src_tensor, a.src_γ, a.src_γ])]

theorem ofOb_toOb (c : MayCoord 𝒜 n) : ofOb c.toOb = c := by
  refine ext' (toOb_sing c) (funext fun A => ?_)
  show 𝒜.invM (c.toOb.γ A) = c.e A
  rw [γ_toOb, invM_invM (c.iso_e A)]

end MayCoord

/-- Generic form: May objects are
exactly their coordinates. -/
noncomputable def mayObEquivCoord : MayOb 𝒜 n ≃ MayCoord 𝒜 n where
  toFun := MayCoord.ofOb
  invFun := MayCoord.toOb
  left_inv := MayCoord.toOb_ofOb
  right_inv := MayCoord.ofOb_toOb

/-! ### Arrows and singleton labels -/

/-- The May arrow between standard objects given by a family of singleton arrows. -/
noncomputable def stdHom {x y : Fin n → 𝒜.Ob} (g : Fin n → 𝒜.Mor) (hs : ∀ t, 𝒜.src (g t) = x t)
    (ht : ∀ t, 𝒜.tgt (g t) = y t) : MayHom (std x) (std y) where
  α A := fT g (sl A)
  src_α A := (src_tgt_fT hs ht _).1
  tgt_α A := (src_tgt_fT hs ht _).2
  α_empty := by rw [sl_empty]; rfl
  nat S T h := by
    rw [← cmp_eq, ← cmp_eq]
    have := sh_natural x (mp S) hs ht (sl (S ∪ T))
    rw [filter_mp_left, filter_mp_right h] at this
    exact this

variable (a b : MayOb 𝒜 n)

/-- Families of singleton arrows `g_t : a_{t} ⟶ b_{t}`. -/
abbrev SingLab : Type u := {g : Fin n → 𝒜.Mor // ∀ t, 𝒜.src (g t) = a.a {t} ∧ 𝒜.tgt (g t) = b.a {t}}

namespace MayHom

variable {a b}

/-- A May arrow is determined by its singleton components. -/
theorem eq_of_single {f g : MayHom a b} (h : ∀ t, f.α {t} = g.α {t}) : f = g := by
  apply MayHom.ext
  funext A
  suffices H : ∀ L : List (Fin n), L.Nodup → f.α L.toFinset = g.α L.toFinset by
    have := H A.toList A.nodup_toList
    rwa [Finset.toList_toFinset] at this
  intro L
  induction L with
  | nil => intro; rw [List.toFinset_nil, f.α_empty, g.α_empty]
  | cons t L ih =>
    intro hL
    have d := MayOb.disjoint_cons hL
    have key : ∀ k : MayHom a b, k.α ({t} ∪ L.toFinset) =
        𝒜.cmp (𝒜.cmp (a.i {t} L.toFinset d) (𝒜.tensorMor (k.α {t}) (k.α L.toFinset)))
          (𝒜.invM (b.i {t} L.toFinset d)) := by
      intro k
      have := k.nat {t} L.toFinset d
      rw [← cmp_eq, ← cmp_eq] at this
      rw [this, cancel_invM (b.iso_i _ _ _) (by rw [k.tgt_α, b.src_i])]
    rw [List.toFinset_cons, Finset.insert_eq, key f, key g, h t, ih (List.nodup_cons.mp hL).2]

/-- The singleton labels of a May arrow. -/
def toLab (f : MayHom a b) : SingLab a b := ⟨fun t => f.α {t}, fun t => ⟨f.src_α _, f.tgt_α _⟩⟩

/-- The May arrow with given singleton labels: `α_A = γ_A (⊗_{t ∈ A} g_t) γ'_A⁻¹`. -/
noncomputable def ofLab (g : SingLab a b) : MayHom a b :=
  (a.γHom.comp (stdHom g.1 (fun t => (g.2 t).1) (fun t => (g.2 t).2))).comp (b.γHom.invH b.iso_γ)

lemma ofLab_α (g : SingLab a b) (A : Finset (Fin n)) :
    (ofLab g).α A = 𝒜.cmp (𝒜.cmp (a.γ A) (fT g.1 (sl A))) (𝒜.invM (b.γ A)) := by
  have h1 : 𝒜.tgt (a.γ A) = 𝒜.src (fT g.1 (sl A)) := by
    rw [a.tgt_γ, (src_tgt_fT (x := a.sing) (y := b.sing) (fun t => (g.2 t).1) (fun t => (g.2 t).2) _).1]
  have h2 : 𝒜.tgt (𝒜.comp (a.γ A) (fT g.1 (sl A)) h1) = 𝒜.src (𝒜.invM (b.γ A)) := by
    rw [𝒜.tgt_comp, src_invM (b.iso_γ A), b.tgt_γ,
      (src_tgt_fT (x := a.sing) (y := b.sing) (fun t => (g.2 t).1) (fun t => (g.2 t).2) _).2]
  rw [cmp_eq h1, cmp_eq h2]
  rfl

theorem toLab_ofLab (g : SingLab a b) : toLab (ofLab g) = g := by
  apply Subtype.ext
  funext t
  show (ofLab g).α {t} = g.1 t
  rw [ofLab_α, a.γ_single, b.γ_single, invM_ident, sl_singleton, fT, fT, 𝒜.tensorMor_unit,
    ident_cmp _ (g.2 t).1.symm, cmp_ident_any]

theorem ofLab_toLab (f : MayHom a b) : ofLab (toLab f) = f :=
  eq_of_single fun t => congrFun (congrArg Subtype.val (toLab_ofLab (toLab f))) t

lemma toLab_comp {c : MayOb 𝒜 n} (f : MayHom a b) (g : MayHom b c) (t : Fin n) :
    (toLab (f.comp g)).1 t = 𝒜.comp ((toLab f).1 t) ((toLab g).1 t) ((f.tgt_α _).trans (g.src_α _).symm) := rfl

lemma toLab_id (_t : Fin n) : (toLab (MayHom.id a)).1 _t = 𝒜.ident (a.a {_t}) := rfl

end MayHom

/-- Generic form: May arrows are
exactly their singleton labels. -/
noncomputable def mayHomEquivLab : MayHom a b ≃ SingLab a b where
  toFun := MayHom.toLab
  invFun := MayHom.ofLab
  left_inv := MayHom.ofLab_toLab
  right_inv := MayHom.toLab_ofLab

end StableAdams.AlgebraicPermutativeCategories
