module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Discrete.CoordinateEquiv
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Splitting May coordinates; naturality of the coordinate construction

* In a strict permutative groupoid, coordinates are exactly the singleton objects `x_t` together with
  an arbitrary arrow `c_T` out of the ordered tensor `w_T` for every subset `T` with at least two
  elements (the remaining coordinates are identities).
* A strict functor carries ordered tensors, shuffles and inverses to the corresponding data, and the
  May object of coordinates to the May object of the image coordinates.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

variable {𝒜 𝒜' : StrictPermCat.{u}} {n : ℕ}

/-- Subsets with at least two elements. -/
abbrev BigSub (n : ℕ) : Type := {T : Finset (Fin n) // 2 ≤ T.card}

lemma card_lt_two {A : Finset (Fin n)} (h : ¬2 ≤ A.card) : A = ∅ ∨ ∃ t, A = {t} := by
  rcases Nat.lt_or_ge A.card 1 with h1 | h1
  · exact Or.inl (Finset.card_eq_zero.mp (by omega))
  · exact Or.inr (Finset.card_eq_one.mp (by omega))

section split

variable (h𝒜 : ∀ f : 𝒜.Mor, 𝒜.IsIsoMor f)

/-- The coordinate arrow, extended by identities on subsets with fewer than two elements. -/
noncomputable def extE (x : Fin n → 𝒜.Ob) (c : ∀ T : BigSub n, {f : 𝒜.Mor // 𝒜.src f = wT x (sl T.1)})
    (A : Finset (Fin n)) : 𝒜.Mor :=
  if h : 2 ≤ A.card then (c ⟨A, h⟩).1 else 𝒜.ident (wT x (sl A))

include h𝒜 in
/-- In a strict permutative groupoid, coordinates are singleton objects and free comparison arrows on
the subsets with at least two elements. -/
noncomputable def coordSplit :
    MayCoord 𝒜 n ≃ Σ x : Fin n → 𝒜.Ob, ∀ T : BigSub n, {f : 𝒜.Mor // 𝒜.src f = wT x (sl T.1)} where
  toFun c := ⟨c.x, fun T => ⟨c.e T.1, c.src_e _⟩⟩
  invFun p :=
    { x := p.1
      e := extE p.1 p.2
      src_e A := by
        unfold extE; split_ifs with h
        · exact (p.2 ⟨A, h⟩).2
        · exact 𝒜.src_ident _
      iso_e _ := h𝒜 _
      e_empty := by rw [extE, dite_eq_right (by simp), sl_empty]; rfl
      e_single t := by rw [extE, dite_eq_right (by simp), sl_singleton, wT_cons, wT_nil, 𝒜.tensorOb_unit] }
  left_inv c := by
    refine MayCoord.ext' rfl (funext fun A => ?_)
    show extE c.x (fun T => ⟨c.e T.1, c.src_e _⟩) A = c.e A
    unfold extE; split_ifs with h
    · rfl
    · rcases card_lt_two h with rfl | ⟨t, rfl⟩
      · rw [c.e_empty, sl_empty]; rfl
      · rw [c.e_single, sl_singleton, wT_cons, wT_nil, 𝒜.tensorOb_unit]
  right_inv p := by
    obtain ⟨x, c⟩ := p
    refine Sigma.ext rfl (heq_of_eq (funext fun T => Subtype.ext ?_))
    show extE x c T.1 = (c T).1
    rw [extE, dite_eq_left T.2]

@[simp] lemma coordSplit_fst (c : MayCoord 𝒜 n) : (coordSplit h𝒜 c).1 = c.x := rfl

lemma coordSplit_symm_x (p : Σ x : Fin n → 𝒜.Ob, ∀ T : BigSub n, {f : 𝒜.Mor // 𝒜.src f = wT x (sl T.1)}) :
    ((coordSplit h𝒜).symm p).x = p.1 := rfl

lemma coordSplit_symm_e (p : Σ x : Fin n → 𝒜.Ob, ∀ T : BigSub n, {f : 𝒜.Mor // 𝒜.src f = wT x (sl T.1)}) :
    ((coordSplit h𝒜).symm p).e = extE p.1 p.2 := rfl

end split

/-! ### Strict functors and coordinates -/

namespace StrictPermFunctor

variable (F : StrictPermFunctor 𝒜 𝒜')

lemma map_cmp {f g : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src g) : F.map (𝒜.cmp f g) = 𝒜'.cmp (F.map f) (F.map g) := by
  rw [cmp_eq h, F.map_comp, cmp_eq]

lemma obj_wT (x : Fin n → 𝒜.Ob) : ∀ L : List (Fin n), F.obj (wT x L) = wT (fun t => F.obj (x t)) L
  | [] => F.obj_unit
  | t :: L => by rw [wT_cons, F.obj_tensor, obj_wT x L]; rfl

lemma map_sh (x : Fin n → 𝒜.Ob) (p : Fin n → Bool) :
    ∀ L : List (Fin n), F.map (sh x p L) = sh (fun t => F.obj (x t)) p L
  | [] => F.map_ident _ |>.trans (by rw [F.obj_unit]; rfl)
  | t :: L => by
    by_cases hp : p t = true
    · rw [sh_cons_pos x p L hp, sh_cons_pos _ p L hp, F.map_tensor, F.map_ident, map_sh x p L]
    · have hp' : p t = false := by simpa using hp
      rw [sh_cons_neg x p L hp', sh_cons_neg _ p L hp', F.map_cmp (by
          rw [𝒜.tgt_tensor, 𝒜.tgt_ident, tgt_sh, 𝒜.src_tensor, 𝒜.src_sym, 𝒜.src_ident, 𝒜.tensorOb_assoc]),
        F.map_tensor, F.map_tensor, F.map_ident, F.map_ident, F.map_sym, map_sh x p L, obj_wT, obj_wT]

lemma map_invM {f : 𝒜.Mor} (hf : 𝒜.IsIsoMor f) : F.map (𝒜.invM f) = 𝒜'.invM (F.map f) := by
  refine (invM_unique (F.map_isIso hf) (by rw [F.map_tgt, F.map_src, src_invM hf]) ?_).symm
  rw [← F.map_cmp (src_invM hf).symm, cmp_invM hf, F.map_ident, F.map_src]

end StrictPermFunctor

namespace MayCoord

variable (F : StrictPermFunctor 𝒜 𝒜')

/-- The image of coordinates under a strict functor. -/
noncomputable def map (c : MayCoord 𝒜 n) : MayCoord 𝒜' n where
  x t := F.obj (c.x t)
  e A := F.map (c.e A)
  src_e A := by rw [F.map_src, c.src_e, F.obj_wT]
  iso_e A := F.map_isIso (c.iso_e A)
  e_empty := by rw [c.e_empty, F.map_ident, F.obj_unit]
  e_single t := by rw [c.e_single, F.map_ident]

/-- The coordinate construction commutes with strict functors. -/
theorem toOb_map (c : MayCoord 𝒜 n) : c.toOb.map n F = (c.map F).toOb := by
  refine MayOb.ext' n (funext fun A => ?_) fun S T h => ?_
  · show F.obj (𝒜.tgt (c.e A)) = 𝒜'.tgt (F.map (c.e A))
    rw [F.map_tgt]
  · show F.map (c.toOb.i S T h) = (c.map F).toOb.i S T h
    have c1 : 𝒜.tgt (𝒜.invM (c.e (S ∪ T))) = 𝒜.src (sh c.x (mp S) (sl (S ∪ T))) := by
      rw [tgt_invM (c.iso_e _), c.src_e, src_sh]
    rw [toOb_i, toOb_i, F.map_cmp (by rw [tgt_cmp c1, tgt_sh, 𝒜.src_tensor, c.src_e, c.src_e, filter_mp_left,
      filter_mp_right h]), F.map_cmp c1, F.map_invM (c.iso_e _), F.map_sh, F.map_tensor]
    rfl

end MayCoord

/-! ### Arrows as source, singleton labels and target coordinates -/

/-- A target together with singleton labels is a family of singleton arrows out of the source together
with a target whose singleton objects are their targets. -/
def labTgtEquiv (a : MayOb 𝒜 n) :
    (Σ b : MayOb 𝒜 n, SingLab a b) ≃
      Σ g : (∀ u, {f : 𝒜.Mor // 𝒜.src f = a.a {u}}), {b : MayOb 𝒜 n // ∀ u, b.a {u} = 𝒜.tgt (g u).1} where
  toFun p := ⟨fun u => ⟨p.2.1 u, (p.2.2 u).1⟩, ⟨p.1, fun u => ((p.2.2 u).2).symm⟩⟩
  invFun q := ⟨q.2.1, ⟨fun u => (q.1 u).1, fun u => ⟨(q.1 u).2, (q.2.2 u).symm⟩⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

section fixedSing

variable (h𝒜 : ∀ f : 𝒜.Mor, 𝒜.IsIsoMor f) (y : Fin n → 𝒜.Ob)

include h𝒜 in
/-- May objects with prescribed singleton objects are their free comparison arrows. -/
noncomputable def obWithSingEquiv :
    {b : MayOb 𝒜 n // ∀ u, b.a {u} = y u} ≃ (∀ A : BigSub n, {f : 𝒜.Mor // 𝒜.src f = wT y (sl A.1)}) where
  toFun b A := ⟨(MayCoord.ofOb b.1).e A.1, by
    rw [(MayCoord.ofOb b.1).src_e]
    show wT b.1.sing (sl A.1) = wT y (sl A.1)
    rw [show b.1.sing = y from funext b.2]⟩
  invFun c := ⟨((coordSplit h𝒜).symm ⟨y, c⟩).toOb, fun u =>
    congrFun (MayCoord.toOb_sing ((coordSplit h𝒜).symm ⟨y, c⟩)) u⟩
  left_inv b := by
    obtain ⟨b, hb⟩ := b
    have hy : b.sing = y := funext hb
    subst hy
    apply Subtype.ext
    show ((coordSplit h𝒜).symm (coordSplit h𝒜 (MayCoord.ofOb b))).toOb = b
    rw [Equiv.symm_apply_apply, MayCoord.toOb_ofOb]
  right_inv c := by
    funext A
    apply Subtype.ext
    show (MayCoord.ofOb ((coordSplit h𝒜).symm ⟨y, c⟩).toOb).e A.1 = (c A).1
    rw [MayCoord.ofOb_toOb]
    exact dite_eq_left A.2

lemma obWithSingEquiv_symm_val (c : ∀ A : BigSub n, {f : 𝒜.Mor // 𝒜.src f = wT y (sl A.1)}) :
    ((obWithSingEquiv h𝒜 y).symm c).1 = ((coordSplit h𝒜).symm ⟨y, c⟩).toOb := rfl

end fixedSing

end StableAdams.AlgebraicPermutativeCategories
