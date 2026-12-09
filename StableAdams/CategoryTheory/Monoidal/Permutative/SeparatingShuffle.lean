module

public import Mathlib.Data.Nat.Notation
public import Mathlib.Tactic.Basic
public meta import Mathlib.Tactic.Basic
public import Mathlib.Tactic.ToAdditive
public meta import Mathlib.Tactic.ToDual
public import Mathlib.Tactic.ToDual
public import StableAdams.CategoryTheory.Monoidal.Permutative.StrictPermCat
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Finset.Attr
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.SetLike

@[expose] public section

/-!
# Ordered tensors and shuffles in a strict permutative category

In a strict permutative category, for a family of objects `x_t` indexed by `Fin n`:

* `w L` is the ordered tensor of a list of indices;
* `sh p L : w L ⟶ w (L.filter p) ⊗ w (L.filter ¬p)` is the shuffle separating the indices
  satisfying `p`, built by insertion: the head of the list is kept when it satisfies `p`, and is
  otherwise moved past the already separated `p`-part by one symmetry.

These shuffles satisfy the three-block associativity and the two-block exchange equations, and are
natural for families of arrows. The proofs use only the strict tensor, the hexagon, the involution
and naturality of the symmetry. A total composition `cmp` is used so that equations do not carry
composability proofs; it agrees with the composition whenever the arrows are composable.
-/

universe u

open Classical

namespace StableAdams.AlgebraicPermutativeCategories

namespace StrictPermCat

variable (𝒜 : StrictPermCat.{u})

/-- Total composition: the composite when composable, and the first arrow otherwise. -/
noncomputable def cmp (f g : 𝒜.Mor) : 𝒜.Mor := if h : 𝒜.tgt f = 𝒜.src g then 𝒜.comp f g h else f

variable {𝒜}

lemma cmp_eq {f g : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src g) : 𝒜.cmp f g = 𝒜.comp f g h := dite_eq_left h

lemma src_cmp {f g : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src g) : 𝒜.src (𝒜.cmp f g) = 𝒜.src f := by
  rw [cmp_eq h, 𝒜.src_comp]

lemma tgt_cmp {f g : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src g) : 𝒜.tgt (𝒜.cmp f g) = 𝒜.tgt g := by
  rw [cmp_eq h, 𝒜.tgt_comp]

lemma cmp_assoc {f g k : 𝒜.Mor} (h₁ : 𝒜.tgt f = 𝒜.src g) (h₂ : 𝒜.tgt g = 𝒜.src k) :
    𝒜.cmp (𝒜.cmp f g) k = 𝒜.cmp f (𝒜.cmp g k) := by
  rw [cmp_eq h₁, cmp_eq (by rw [𝒜.tgt_comp]; exact h₂), cmp_eq h₂, cmp_eq (by rw [𝒜.src_comp]; exact h₁)]
  exact 𝒜.assoc _ _ _ _ _

lemma ident_cmp (f : 𝒜.Mor) {a : 𝒜.Ob} (h : a = 𝒜.src f) : 𝒜.cmp (𝒜.ident a) f = f := by
  subst h; rw [cmp_eq (𝒜.tgt_ident _)]; exact 𝒜.ident_comp f

lemma cmp_ident (f : 𝒜.Mor) {a : 𝒜.Ob} (h : a = 𝒜.tgt f) : 𝒜.cmp f (𝒜.ident a) = f := by
  subst h; rw [cmp_eq (𝒜.src_ident _).symm]; exact 𝒜.comp_ident f

lemma tensor_cmp {f f' g g' : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src f') (h' : 𝒜.tgt g = 𝒜.src g') :
    𝒜.tensorMor (𝒜.cmp f f') (𝒜.cmp g g') = 𝒜.cmp (𝒜.tensorMor f g) (𝒜.tensorMor f' g') := by
  rw [cmp_eq h, cmp_eq h', cmp_eq (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, h, h']), 𝒜.tensor_comp]

lemma tensor_ident_ident (a b : 𝒜.Ob) : 𝒜.tensorMor (𝒜.ident a) (𝒜.ident b) = 𝒜.ident (𝒜.tensorOb a b) :=
  𝒜.tensor_ident a b

/-- The symmetry is natural (total-composition form). -/
lemma sym_natural' (f g : 𝒜.Mor) :
    𝒜.cmp (𝒜.tensorMor f g) (𝒜.sym (𝒜.tgt f) (𝒜.tgt g)) = 𝒜.cmp (𝒜.sym (𝒜.src f) (𝒜.src g)) (𝒜.tensorMor g f) := by
  rw [cmp_eq (by rw [𝒜.tgt_tensor, 𝒜.src_sym]), cmp_eq (by rw [𝒜.tgt_sym, 𝒜.src_tensor])]
  exact 𝒜.sym_natural f g

lemma sym_sym' (a b : 𝒜.Ob) : 𝒜.cmp (𝒜.sym a b) (𝒜.sym b a) = 𝒜.ident (𝒜.tensorOb a b) := by
  rw [cmp_eq (by rw [𝒜.tgt_sym, 𝒜.src_sym])]; exact 𝒜.sym_sym a b

/-- The hexagon `σ(a ⊗ b, c) = (1_a ⊗ σ(b, c))(σ(a, c) ⊗ 1_b)` (total-composition form). -/
lemma hexagon' (a b c : 𝒜.Ob) :
    𝒜.sym (𝒜.tensorOb a b) c =
      𝒜.cmp (𝒜.tensorMor (𝒜.ident a) (𝒜.sym b c)) (𝒜.tensorMor (𝒜.sym a c) (𝒜.ident b)) := by
  rw [cmp_eq]; exact 𝒜.hexagon a b c

/-- Object equalities between iterated tensors of sources and targets. -/
syntax "obq" : tactic
macro_rules
  | `(tactic| obq) => `(tactic| simp (disch := obq) only [StrictPermCat.src_tensor,
      StrictPermCat.tgt_tensor, StrictPermCat.src_sym, StrictPermCat.tgt_sym, ArrowCatP.src_ident,
      ArrowCatP.tgt_ident, StrictPermCat.tensorOb_assoc, StrictPermCat.unit_tensorOb,
      StrictPermCat.tensorOb_unit, StrictPermCat.src_cmp, StrictPermCat.tgt_cmp])

/-- Right cancellation by an arrow with a right inverse. -/
lemma cancel_right {u v k k' : 𝒜.Mor} (hu : 𝒜.tgt u = 𝒜.src k) (hv : 𝒜.tgt v = 𝒜.src k)
    (hk : 𝒜.tgt k = 𝒜.src k') (hkk' : 𝒜.cmp k k' = 𝒜.ident (𝒜.src k)) (e : 𝒜.cmp u k = 𝒜.cmp v k) : u = v := by
  calc u = 𝒜.cmp u (𝒜.ident (𝒜.src k)) := (cmp_ident u hu.symm).symm
    _ = 𝒜.cmp (𝒜.cmp u k) k' := by rw [← hkk', cmp_assoc hu hk]
    _ = 𝒜.cmp (𝒜.cmp v k) k' := by rw [e]
    _ = 𝒜.cmp v (𝒜.ident (𝒜.src k)) := by rw [← hkk', cmp_assoc hv hk]
    _ = v := cmp_ident v hv.symm

lemma cmp_ident_ident (a : 𝒜.Ob) : 𝒜.cmp (𝒜.ident a) (𝒜.ident a) = 𝒜.ident a :=
  ident_cmp _ (𝒜.src_ident a).symm

/-- The second hexagon `σ(a, b ⊗ c) = (σ(a, b) ⊗ 1_c)(1_b ⊗ σ(a, c))`. -/
lemma hexagon2 (a b c : 𝒜.Ob) :
    𝒜.sym a (𝒜.tensorOb b c) =
      𝒜.cmp (𝒜.tensorMor (𝒜.sym a b) (𝒜.ident c)) (𝒜.tensorMor (𝒜.ident b) (𝒜.sym a c)) := by
  symm
  refine cancel_right (k := 𝒜.sym (𝒜.tensorOb b c) a) (k' := 𝒜.sym a (𝒜.tensorOb b c))
    (by obq) (by obq) (by obq) (by rw [sym_sym']; obq) ?_
  rw [sym_sym', hexagon' b c a]
  calc 𝒜.cmp (𝒜.cmp (𝒜.tensorMor (𝒜.sym a b) (𝒜.ident c)) (𝒜.tensorMor (𝒜.ident b) (𝒜.sym a c)))
        (𝒜.cmp (𝒜.tensorMor (𝒜.ident b) (𝒜.sym c a)) (𝒜.tensorMor (𝒜.sym b a) (𝒜.ident c)))
      = 𝒜.cmp (𝒜.tensorMor (𝒜.sym a b) (𝒜.ident c))
          (𝒜.cmp (𝒜.cmp (𝒜.tensorMor (𝒜.ident b) (𝒜.sym a c)) (𝒜.tensorMor (𝒜.ident b) (𝒜.sym c a)))
            (𝒜.tensorMor (𝒜.sym b a) (𝒜.ident c))) := by
        rw [cmp_assoc (by obq) (by obq), cmp_assoc (by obq) (by obq)]
    _ = 𝒜.cmp (𝒜.tensorMor (𝒜.sym a b) (𝒜.ident c))
          (𝒜.cmp (𝒜.ident (𝒜.tensorOb b (𝒜.tensorOb a c))) (𝒜.tensorMor (𝒜.sym b a) (𝒜.ident c))) := by
        rw [← tensor_cmp (by obq) (by obq), cmp_ident_ident, sym_sym', tensor_ident_ident]
    _ = 𝒜.cmp (𝒜.tensorMor (𝒜.sym a b) (𝒜.ident c)) (𝒜.tensorMor (𝒜.sym b a) (𝒜.ident c)) := by
        rw [ident_cmp _ (by obq)]
    _ = 𝒜.ident (𝒜.tensorOb a (𝒜.tensorOb b c)) := by
        rw [← tensor_cmp (by obq) (by obq), sym_sym', cmp_ident_ident, tensor_ident_ident,
          𝒜.tensorOb_assoc]

/-! ### Ordered tensors and shuffles -/

variable {n : ℕ} (x : Fin n → 𝒜.Ob)

/-- The ordered tensor of a list of indices. -/
def wT : List (Fin n) → 𝒜.Ob
  | [] => 𝒜.unit
  | t :: L => 𝒜.tensorOb (x t) (wT L)

@[simp] lemma wT_nil : wT x [] = 𝒜.unit := rfl

@[simp] lemma wT_cons (t : Fin n) (L : List (Fin n)) : wT x (t :: L) = 𝒜.tensorOb (x t) (wT x L) := rfl

/-- The shuffle `w L ⟶ w (L.filter p) ⊗ w (L.filter ¬p)` separating the indices satisfying `p`. -/
noncomputable def sh (p : Fin n → Bool) : List (Fin n) → 𝒜.Mor
  | [] => 𝒜.ident 𝒜.unit
  | t :: L =>
    if p t then 𝒜.tensorMor (𝒜.ident (x t)) (sh p L)
    else 𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh p L))
      (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter p))) (𝒜.ident (wT x (L.filter fun u => !p u))))

variable (p : Fin n → Bool)

lemma sh_cons_pos {t : Fin n} (L : List (Fin n)) (h : p t = true) :
    sh x p (t :: L) = 𝒜.tensorMor (𝒜.ident (x t)) (sh x p L) := by
  simp [sh, h]

lemma sh_cons_neg {t : Fin n} (L : List (Fin n)) (h : p t = false) :
    sh x p (t :: L) = 𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L))
      (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter p))) (𝒜.ident (wT x (L.filter fun u => !p u)))) := by
  simp [sh, h]

lemma src_tgt_sh : ∀ L : List (Fin n), 𝒜.src (sh x p L) = wT x L ∧
    𝒜.tgt (sh x p L) = 𝒜.tensorOb (wT x (L.filter p)) (wT x (L.filter fun u => !p u))
  | [] => ⟨𝒜.src_ident _, by rw [sh, 𝒜.tgt_ident]; simp [𝒜.unit_tensorOb]⟩
  | t :: L => by
    obtain ⟨ih1, ih2⟩ := src_tgt_sh L
    by_cases h : p t = true
    · rw [sh_cons_pos x p L h]
      refine ⟨by rw [𝒜.src_tensor, 𝒜.src_ident, ih1]; rfl, ?_⟩
      rw [𝒜.tgt_tensor, 𝒜.tgt_ident, ih2, List.filter_cons_of_pos h,
        List.filter_cons_of_neg (by simp [h]), wT_cons, 𝒜.tensorOb_assoc]
    · have h' : p t = false := by simpa using h
      have hc : 𝒜.tgt (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L)) =
          𝒜.src (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter p))) (𝒜.ident (wT x (L.filter fun u => !p u)))) := by
        rw [𝒜.tgt_tensor, 𝒜.tgt_ident, ih2, 𝒜.src_tensor, 𝒜.src_sym, ArrowCatP.src_ident, 𝒜.tensorOb_assoc]
      rw [sh_cons_neg x p L h', src_cmp hc, tgt_cmp hc]
      refine ⟨by rw [𝒜.src_tensor, 𝒜.src_ident, ih1]; rfl, ?_⟩
      rw [𝒜.tgt_tensor, 𝒜.tgt_sym, ArrowCatP.tgt_ident, List.filter_cons_of_neg (by simp [h']),
        List.filter_cons_of_pos (by simp [h']), wT_cons, 𝒜.tensorOb_assoc]

lemma src_sh (L : List (Fin n)) : 𝒜.src (sh x p L) = wT x L := (src_tgt_sh x p L).1

lemma tgt_sh (L : List (Fin n)) :
    𝒜.tgt (sh x p L) = 𝒜.tensorOb (wT x (L.filter p)) (wT x (L.filter fun u => !p u)) :=
  (src_tgt_sh x p L).2

/-- Separating by an everywhere-true predicate is the identity. -/
lemma sh_true : ∀ L : List (Fin n), sh x (fun _ => true) L = 𝒜.ident (wT x L)
  | [] => rfl
  | t :: L => by
    rw [sh_cons_pos x _ L rfl, sh_true L, tensor_ident_ident]; rfl

/-- Separating by an everywhere-false predicate is the identity. -/
lemma sh_false : ∀ L : List (Fin n), sh x (fun _ => false) L = 𝒜.ident (wT x L)
  | [] => rfl
  | t :: L => by
    rw [sh_cons_neg x _ L rfl, sh_false L]
    simp only [List.filter_false, wT_nil, Bool.not_false, List.filter_true]
    rw [𝒜.sym_unit_right, tensor_ident_ident]
    exact cmp_ident_ident _

section filt
variable (a c : Fin n → Bool)

lemma filt_A (L : List (Fin n)) : ((L.filter fun u => a u || c u).filter a) = L.filter a := by
  rw [List.filter_filter]; apply List.filter_congr; intro u _; cases a u <;> cases c u <;> rfl

lemma filt_C (L : List (Fin n)) :
    ((L.filter fun u => a u || c u).filter fun u => !a u) = (L.filter fun u => !a u).filter c := by
  rw [List.filter_filter, List.filter_filter]; apply List.filter_congr; intro u _
  cases a u <;> cases c u <;> rfl

lemma filt_D (L : List (Fin n)) :
    (L.filter fun u => !(a u || c u)) = (L.filter fun u => !a u).filter fun u => !c u := by
  rw [List.filter_filter]; apply List.filter_congr; intro u _; cases a u <;> cases c u <;> rfl

end filt

/-- Object equalities involving ordered tensors and shuffles. -/
syntax "obqs" : tactic
macro_rules
  | `(tactic| obqs) => `(tactic| simp (disch := obqs) only [StrictPermCat.src_tensor,
      StrictPermCat.tgt_tensor, StrictPermCat.src_sym, StrictPermCat.tgt_sym, ArrowCatP.src_ident,
      ArrowCatP.tgt_ident, StrictPermCat.tensorOb_assoc, StrictPermCat.unit_tensorOb,
      StrictPermCat.tensorOb_unit, StrictPermCat.src_cmp, StrictPermCat.tgt_cmp, StrictPermCat.src_sh,
      StrictPermCat.tgt_sh, StrictPermCat.wT_cons, StrictPermCat.wT_nil, StrictPermCat.filt_A,
      StrictPermCat.filt_C, StrictPermCat.filt_D])

lemma filter_not_not (L : List (Fin n)) : (L.filter fun u => !!p u) = L.filter p := by
  simp only [Bool.not_not]

/-- Exchanging the two separated blocks gives the shuffle for the complementary predicate. -/
theorem sh_sym : ∀ L : List (Fin n),
    𝒜.cmp (sh x p L) (𝒜.sym (wT x (L.filter p)) (wT x (L.filter fun u => !p u))) = sh x (fun u => !p u) L
  | [] => by
    show 𝒜.cmp (𝒜.ident 𝒜.unit) (𝒜.sym 𝒜.unit 𝒜.unit) = 𝒜.ident 𝒜.unit
    rw [𝒜.sym_unit_left, cmp_ident_ident]
  | t :: L => by
    have ih := sh_sym L
    by_cases h : p t = true
    · rw [sh_cons_pos x p L h, sh_cons_neg x _ L (by simp [h]), List.filter_cons_of_pos h,
        List.filter_cons_of_neg (by simp [h]), wT_cons, hexagon', filter_not_not,
        ← cmp_assoc (by obqs) (by obqs), ← tensor_cmp (by obqs) (by obqs), cmp_ident_ident, ih]
    · have h' : p t = false := by simpa using h
      rw [sh_cons_neg x p L h', sh_cons_pos x _ L (by simp [h']), List.filter_cons_of_neg (by simp [h']),
        List.filter_cons_of_pos (by simp [h']), wT_cons, hexagon2]
      set F := wT x (L.filter p)
      set N := wT x (L.filter fun u => !p u)
      calc 𝒜.cmp (𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L)) (𝒜.tensorMor (𝒜.sym (x t) F) (𝒜.ident N)))
            (𝒜.cmp (𝒜.tensorMor (𝒜.sym F (x t)) (𝒜.ident N)) (𝒜.tensorMor (𝒜.ident (x t)) (𝒜.sym F N)))
          = 𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L))
              (𝒜.cmp (𝒜.cmp (𝒜.tensorMor (𝒜.sym (x t) F) (𝒜.ident N)) (𝒜.tensorMor (𝒜.sym F (x t)) (𝒜.ident N)))
                (𝒜.tensorMor (𝒜.ident (x t)) (𝒜.sym F N))) := by
            rw [cmp_assoc (by obqs <;> rfl) (by obqs <;> rfl), cmp_assoc (by obqs <;> rfl) (by obqs <;> rfl)]
        _ = 𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L))
              (𝒜.cmp (𝒜.ident (𝒜.tensorOb (𝒜.tensorOb (x t) F) N)) (𝒜.tensorMor (𝒜.ident (x t)) (𝒜.sym F N))) := by
            rw [← tensor_cmp (by obqs <;> rfl) (by obqs <;> rfl), sym_sym', cmp_ident_ident, tensor_ident_ident]
        _ = 𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L)) (𝒜.tensorMor (𝒜.ident (x t)) (𝒜.sym F N)) := by
            rw [ident_cmp _ (by obqs <;> rfl)]
        _ = 𝒜.tensorMor (𝒜.ident (x t)) (sh x (fun u => !p u) L) := by
            rw [← tensor_cmp (by obqs <;> rfl) (by obqs <;> rfl), cmp_ident_ident, ih]

/-! ### Helpers for the associativity of shuffles -/

omit x in
lemma interchange (f g : 𝒜.Mor) :
    𝒜.cmp (𝒜.tensorMor f (𝒜.ident (𝒜.src g))) (𝒜.tensorMor (𝒜.ident (𝒜.tgt f)) g) = 𝒜.tensorMor f g := by
  rw [← tensor_cmp (by obq) (by obq), cmp_ident _ (by obq), ident_cmp _ rfl]

omit x in
lemma interchange' (f g : 𝒜.Mor) :
    𝒜.cmp (𝒜.tensorMor (𝒜.ident (𝒜.src f)) g) (𝒜.tensorMor f (𝒜.ident (𝒜.tgt g))) = 𝒜.tensorMor f g := by
  rw [← tensor_cmp (by obq) (by obq), ident_cmp _ rfl, cmp_ident _ (by obq)]

omit x in
lemma tensor_ident_cmp (a : 𝒜.Ob) {f g : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src g) :
    𝒜.cmp (𝒜.tensorMor (𝒜.ident a) f) (𝒜.tensorMor (𝒜.ident a) g) = 𝒜.tensorMor (𝒜.ident a) (𝒜.cmp f g) := by
  rw [← tensor_cmp (by obq) h, cmp_ident_ident]

omit x in
lemma cmp_tensor_ident (a : 𝒜.Ob) {f g : 𝒜.Mor} (h : 𝒜.tgt f = 𝒜.src g) :
    𝒜.cmp (𝒜.tensorMor f (𝒜.ident a)) (𝒜.tensorMor g (𝒜.ident a)) = 𝒜.tensorMor (𝒜.cmp f g) (𝒜.ident a) := by
  rw [← tensor_cmp h (by obq), cmp_ident_ident]

omit x in
/-- Naturality of `σ(b, -)`. -/
lemma sym_nat_right (b : 𝒜.Ob) (f : 𝒜.Mor) :
    𝒜.cmp (𝒜.tensorMor (𝒜.ident b) f) (𝒜.sym b (𝒜.tgt f)) = 𝒜.cmp (𝒜.sym b (𝒜.src f)) (𝒜.tensorMor f (𝒜.ident b)) := by
  have := sym_natural' (𝒜.ident b) f
  rwa [𝒜.tgt_ident, 𝒜.src_ident] at this

lemma ident_tensor_assoc (a b : 𝒜.Ob) (f : 𝒜.Mor) :
    𝒜.tensorMor (𝒜.ident a) (𝒜.tensorMor (𝒜.ident b) f) = 𝒜.tensorMor (𝒜.ident (𝒜.tensorOb a b)) f := by
  rw [← tensor_ident_ident, 𝒜.tensorMor_assoc]

lemma tensor_ident_assoc (f : 𝒜.Mor) (a b : 𝒜.Ob) :
    𝒜.tensorMor (𝒜.tensorMor f (𝒜.ident a)) (𝒜.ident b) = 𝒜.tensorMor f (𝒜.ident (𝒜.tensorOb a b)) := by
  rw [𝒜.tensorMor_assoc, tensor_ident_ident]

variable (a c : Fin n → Bool)

/-- The two iterated shuffles of a list into three ordered blocks agree. -/
theorem sh_assoc : ∀ L : List (Fin n),
    𝒜.cmp (sh x (fun u => a u || c u) L)
        (𝒜.tensorMor (sh x a (L.filter fun u => a u || c u)) (𝒜.ident (wT x (L.filter fun u => !(a u || c u))))) =
      𝒜.cmp (sh x a L) (𝒜.tensorMor (𝒜.ident (wT x (L.filter a))) (sh x c (L.filter fun u => !a u)))
  | [] => by
    simp only [List.filter_nil, sh, wT_nil]
  | t :: L => by
    have ih := sh_assoc L
    by_cases ha : a t = true
    · have hac : (fun u => a u || c u) t = true := by simp [ha]
      rw [sh_cons_pos x _ L hac, List.filter_cons_of_pos (p := fun u => a u || c u) hac, sh_cons_pos x a _ ha,
        List.filter_cons_of_neg (p := fun u => !(a u || c u)) (by simp [hac]), sh_cons_pos x a L ha, List.filter_cons_of_pos (p := a) ha,
        List.filter_cons_of_neg (p := fun u => !a u) (by simp [ha]), wT_cons, 𝒜.tensorMor_assoc,
        tensor_ident_cmp _ (by obqs), ← ident_tensor_assoc, tensor_ident_cmp _ (by obqs), ih]
    · have ha' : a t = false := by simpa using ha
      by_cases hc : c t = true
      · have hac : (fun u => a u || c u) t = true := by simp [hc]
        rw [sh_cons_pos x _ L hac, List.filter_cons_of_pos (p := fun u => a u || c u) hac, sh_cons_neg x a _ ha',
          List.filter_cons_of_neg (p := fun u => !(a u || c u)) (by simp [hac]), sh_cons_neg x a L ha', List.filter_cons_of_neg (p := a) (by simp [ha']),
          List.filter_cons_of_pos (p := fun u => !a u) (by simp [ha']), sh_cons_pos x c _ hc,
          filt_A, filt_C, filt_D]
        rw [filt_D] at ih
        have k1 : 𝒜.cmp (𝒜.tensorMor (𝒜.ident (𝒜.tensorOb (x t) (wT x (L.filter a)))) (sh x c (L.filter fun u => !a u)))
            (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a)))
              (𝒜.ident (𝒜.tensorOb (wT x ((L.filter fun u => !a u).filter c))
                (wT x ((L.filter fun u => !a u).filter fun u => !c u))))) =
            𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a))) (sh x c (L.filter fun u => !a u)) := by
          have := interchange' (𝒜.sym (x t) (wT x (L.filter a))) (sh x c (L.filter fun u => !a u))
          rwa [𝒜.src_sym, tgt_sh] at this
        have k2 : 𝒜.cmp (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a))) (𝒜.ident (wT x (L.filter fun u => !a u))))
            (𝒜.tensorMor (𝒜.ident (𝒜.tensorOb (wT x (L.filter a)) (x t))) (sh x c (L.filter fun u => !a u))) =
            𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a))) (sh x c (L.filter fun u => !a u)) := by
          have := interchange (𝒜.sym (x t) (wT x (L.filter a))) (sh x c (L.filter fun u => !a u))
          rwa [src_sh, 𝒜.tgt_sym] at this
        rw [← cmp_tensor_ident _ (by obqs), ← cmp_assoc (by obqs) (by obqs), 𝒜.tensorMor_assoc,
          tensor_ident_cmp _ (by obqs), ih, ← tensor_ident_cmp _ (by obqs), cmp_assoc (by obqs) (by obqs),
          ident_tensor_assoc, tensor_ident_assoc, k1, cmp_assoc (by obqs) (by obqs), ident_tensor_assoc, k2]
      · have hc' : c t = false := by simpa using hc
        have hac : (fun u => a u || c u) t = false := by simp [ha', hc']
        rw [sh_cons_neg x _ L hac, List.filter_cons_of_neg (p := fun u => a u || c u) (by simp [hac]),
          List.filter_cons_of_pos (p := fun u => !(a u || c u)) (by simp [hac]), sh_cons_neg x a L ha',
          List.filter_cons_of_neg (p := a) (by simp [ha']),
          List.filter_cons_of_pos (p := fun u => !a u) (by simp [ha']), sh_cons_neg x c _ hc', filt_D, wT_cons]
        rw [filt_D] at ih
        -- abbreviations (as explicit terms)
        have hA' : 𝒜.tgt (sh x a (L.filter fun u => a u || c u)) =
            𝒜.tensorOb (wT x (L.filter a)) (wT x ((L.filter fun u => !a u).filter c)) := by obqs
        have hsA' : 𝒜.src (sh x a (L.filter fun u => a u || c u)) = wT x (L.filter fun u => a u || c u) := src_sh _ _ _
        -- the left side
        have hL : 𝒜.cmp (𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x (fun u => a u || c u) L))
              (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter fun u => a u || c u)))
                (𝒜.ident (wT x ((L.filter fun u => !a u).filter fun u => !c u)))))
            (𝒜.tensorMor (sh x a (L.filter fun u => a u || c u))
              (𝒜.ident (𝒜.tensorOb (x t) (wT x ((L.filter fun u => !a u).filter fun u => !c u))))) =
            𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (𝒜.cmp (sh x (fun u => a u || c u) L)
                (𝒜.tensorMor (sh x a (L.filter fun u => a u || c u))
                  (𝒜.ident (wT x ((L.filter fun u => !a u).filter fun u => !c u))))))
              (𝒜.cmp (𝒜.tensorMor (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a)))
                  (𝒜.ident (wT x ((L.filter fun u => !a u).filter c))))
                  (𝒜.ident (wT x ((L.filter fun u => !a u).filter fun u => !c u))))
                (𝒜.tensorMor (𝒜.tensorMor (𝒜.ident (wT x (L.filter a)))
                  (𝒜.sym (x t) (wT x ((L.filter fun u => !a u).filter c))))
                  (𝒜.ident (wT x ((L.filter fun u => !a u).filter fun u => !c u))))) := by
          have nat := sym_nat_right (x t) (sh x a (L.filter fun u => a u || c u))
          rw [hA', hsA', hexagon2] at nat
          rw [← tensor_ident_ident, ← 𝒜.tensorMor_assoc, cmp_assoc (by obqs) (by obqs),
            cmp_tensor_ident _ (by obqs), ← nat, ← cmp_tensor_ident _ (by obqs),
            ← cmp_tensor_ident _ (by obqs), ← cmp_assoc (by obqs) (by obqs), 𝒜.tensorMor_assoc,
            tensor_ident_cmp _ (by obqs)]
        -- the right side
        have k1 := interchange' (𝒜.sym (x t) (wT x (L.filter a))) (sh x c (L.filter fun u => !a u))
        rw [𝒜.src_sym, tgt_sh] at k1
        have k2 := interchange (𝒜.sym (x t) (wT x (L.filter a))) (sh x c (L.filter fun u => !a u))
        rw [src_sh, 𝒜.tgt_sym] at k2
        rw [hL, ih]
        have e2 : 𝒜.cmp (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a))) (𝒜.ident (wT x (L.filter fun u => !a u))))
            (𝒜.tensorMor (𝒜.ident (wT x (L.filter a))) (𝒜.tensorMor (𝒜.ident (x t)) (sh x c (L.filter fun u => !a u)))) =
            𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (𝒜.tensorMor (𝒜.ident (wT x (L.filter a))) (sh x c (L.filter fun u => !a u))))
              (𝒜.tensorMor (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a))) (𝒜.ident (wT x ((L.filter fun u => !a u).filter c))))
                (𝒜.ident (wT x ((L.filter fun u => !a u).filter fun u => !c u)))) := by
          rw [ident_tensor_assoc, k2, ← k1, ← ident_tensor_assoc, ← tensor_ident_assoc]
        conv_rhs => rw [← tensor_ident_cmp _ (by obqs),
          cmp_assoc (f := 𝒜.tensorMor (𝒜.ident (x t)) (sh x a L)) (by obqs) (by obqs),
          ← cmp_assoc (f := 𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter a))) (𝒜.ident (wT x (L.filter fun u => !a u))))
            (by obqs) (by obqs), e2, ← 𝒜.tensorMor_assoc (𝒜.ident (wT x (L.filter a))),
          cmp_assoc (f := 𝒜.tensorMor (𝒜.ident (x t)) (𝒜.tensorMor (𝒜.ident (wT x (L.filter a)))
            (sh x c (L.filter fun u => !a u)))) (by obqs) (by obqs),
          ← cmp_assoc (f := 𝒜.tensorMor (𝒜.ident (x t)) (sh x a L)) (by obqs) (by obqs),
          tensor_ident_cmp _ (by obqs)]

/-! ### Congruence, constant predicates and naturality -/

omit a c in
lemma sh_congr {p q : Fin n → Bool} : ∀ {L : List (Fin n)}, (∀ u ∈ L, p u = q u) → sh x p L = sh x q L
  | [], _ => rfl
  | t :: L, h => by
    have hL : ∀ u ∈ L, p u = q u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    have fp : L.filter p = L.filter q := List.filter_congr hL
    have fnp : (L.filter fun u => !p u) = L.filter fun u => !q u :=
      List.filter_congr fun u hu => by rw [hL u hu]
    by_cases hp : p t = true
    · rw [sh_cons_pos x p L hp, sh_cons_pos x q L (ht ▸ hp), sh_congr hL]
    · have hp' : p t = false := by simpa using hp
      rw [sh_cons_neg x p L hp', sh_cons_neg x q L (ht ▸ hp'), sh_congr hL, fp, fnp]

omit a c in
/-- A predicate true on the whole list gives the identity. -/
lemma sh_all {p : Fin n → Bool} {L : List (Fin n)} (h : ∀ u ∈ L, p u = true) : sh x p L = 𝒜.ident (wT x L) := by
  rw [sh_congr x (q := fun _ => true) h, sh_true]

omit a c in
/-- A predicate false on the whole list gives the identity. -/
lemma sh_none {p : Fin n → Bool} {L : List (Fin n)} (h : ∀ u ∈ L, p u = false) : sh x p L = 𝒜.ident (wT x L) := by
  rw [sh_congr x (q := fun _ => false) h, sh_false]

omit a c in
/-- The tensor of a family of arrows along a list. -/
noncomputable def fT (f : Fin n → 𝒜.Mor) : List (Fin n) → 𝒜.Mor
  | [] => 𝒜.ident 𝒜.unit
  | t :: L => 𝒜.tensorMor (f t) (fT f L)

omit x a c in
lemma src_tgt_fT {x y : Fin n → 𝒜.Ob} {f : Fin n → 𝒜.Mor} (hs : ∀ t, 𝒜.src (f t) = x t)
    (ht : ∀ t, 𝒜.tgt (f t) = y t) : ∀ L, 𝒜.src (fT f L) = wT x L ∧ 𝒜.tgt (fT f L) = wT y L
  | [] => ⟨𝒜.src_ident _, 𝒜.tgt_ident _⟩
  | t :: L => by
    obtain ⟨h1, h2⟩ := src_tgt_fT hs ht L
    exact ⟨by rw [fT, 𝒜.src_tensor, hs, h1]; rfl, by rw [fT, 𝒜.tgt_tensor, ht, h2]; rfl⟩

omit a c in
/-- Shuffles are natural for families of arrows. -/
theorem sh_natural {y : Fin n → 𝒜.Ob} {f : Fin n → 𝒜.Mor} (hs : ∀ t, 𝒜.src (f t) = x t)
    (ht : ∀ t, 𝒜.tgt (f t) = y t) : ∀ L : List (Fin n),
    𝒜.cmp (sh x p L) (𝒜.tensorMor (fT f (L.filter p)) (fT f (L.filter fun u => !p u))) =
      𝒜.cmp (fT f L) (sh y p L)
  | [] => by
    show 𝒜.cmp (𝒜.ident 𝒜.unit) (𝒜.tensorMor (𝒜.ident 𝒜.unit) (𝒜.ident 𝒜.unit)) =
      𝒜.cmp (𝒜.ident 𝒜.unit) (𝒜.ident 𝒜.unit)
    rw [tensor_ident_ident, 𝒜.unit_tensorOb]
  | t :: L => by
    have ih := sh_natural hs ht L
    have hfs := fun L => (src_tgt_fT hs ht L).1
    have hft := fun L => (src_tgt_fT hs ht L).2
    by_cases hp : p t = true
    · rw [sh_cons_pos x p L hp, sh_cons_pos y p L hp, List.filter_cons_of_pos (p := p) hp,
        List.filter_cons_of_neg (p := fun u => !p u) (by simp [hp]), fT, fT, 𝒜.tensorMor_assoc,
        ← tensor_cmp (by rw [ArrowCatP.tgt_ident, hs]) (by rw [tgt_sh, 𝒜.src_tensor, hfs, hfs]),
        ← tensor_cmp (by rw [ht, ArrowCatP.src_ident]) (by rw [hft, src_sh]),
        ident_cmp _ (hs t).symm, cmp_ident _ (ht t).symm, ih]
    · have hp' : p t = false := by simpa using hp
      rw [sh_cons_neg x p L hp', sh_cons_neg y p L hp', List.filter_cons_of_neg (p := p) (by simp [hp']),
        List.filter_cons_of_pos (p := fun u => !p u) (by simp [hp']), fT, fT]
      have hn : 𝒜.cmp (𝒜.sym (x t) (wT x (L.filter p))) (𝒜.tensorMor (fT f (L.filter p)) (f t)) =
          𝒜.cmp (𝒜.tensorMor (f t) (fT f (L.filter p))) (𝒜.sym (y t) (wT y (L.filter p))) := by
        have := sym_natural' (f t) (fT f (L.filter p))
        rw [hs, hfs, ht, hft] at this
        exact this.symm
      have hF := hfs (L.filter p)
      have hG := hfs (L.filter fun u => !p u)
      have hF' := hft (L.filter p)
      have hG' := hft (L.filter fun u => !p u)
      have e2 : 𝒜.cmp (𝒜.tensorMor (𝒜.sym (x t) (wT x (L.filter p))) (𝒜.ident (wT x (L.filter fun u => !p u))))
          (𝒜.tensorMor (𝒜.tensorMor (fT f (L.filter p)) (f t)) (fT f (L.filter fun u => !p u))) =
          𝒜.tensorMor (𝒜.cmp (𝒜.sym (x t) (wT x (L.filter p))) (𝒜.tensorMor (fT f (L.filter p)) (f t)))
            (fT f (L.filter fun u => !p u)) := by
        rw [← tensor_cmp (by rw [𝒜.tgt_sym, 𝒜.src_tensor, hF, hs]) (by rw [ArrowCatP.tgt_ident, hG]),
          ident_cmp _ hG.symm]
      have e3 : 𝒜.tensorMor (𝒜.cmp (𝒜.tensorMor (f t) (fT f (L.filter p))) (𝒜.sym (y t) (wT y (L.filter p))))
          (fT f (L.filter fun u => !p u)) =
          𝒜.cmp (𝒜.tensorMor (𝒜.tensorMor (f t) (fT f (L.filter p))) (fT f (L.filter fun u => !p u)))
            (𝒜.tensorMor (𝒜.sym (y t) (wT y (L.filter p))) (𝒜.ident (wT y (L.filter fun u => !p u)))) := by
        rw [← tensor_cmp (by rw [𝒜.tgt_tensor, ht, hF', 𝒜.src_sym]) (by rw [hG', ArrowCatP.src_ident]),
          cmp_ident _ hG'.symm]
      have e4 : 𝒜.cmp (𝒜.tensorMor (𝒜.ident (x t)) (sh x p L))
          (𝒜.tensorMor (f t) (𝒜.tensorMor (fT f (L.filter p)) (fT f (L.filter fun u => !p u)))) =
          𝒜.tensorMor (f t) (𝒜.cmp (sh x p L) (𝒜.tensorMor (fT f (L.filter p)) (fT f (L.filter fun u => !p u)))) := by
        rw [← tensor_cmp (by rw [ArrowCatP.tgt_ident, hs]) (by rw [tgt_sh, 𝒜.src_tensor, hF, hG]),
          ident_cmp _ (hs t).symm]
      have e5 : 𝒜.tensorMor (f t) (𝒜.cmp (fT f L) (sh y p L)) =
          𝒜.cmp (𝒜.tensorMor (f t) (fT f L)) (𝒜.tensorMor (𝒜.ident (y t)) (sh y p L)) := by
        rw [← tensor_cmp (by rw [ht, ArrowCatP.src_ident]) (by rw [hft, src_sh]), cmp_ident _ (ht t).symm]
      rw [← 𝒜.tensorMor_assoc (fT f (L.filter p)),
        cmp_assoc (f := 𝒜.tensorMor (𝒜.ident (x t)) (sh x p L)) (by obqs)
          (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, 𝒜.src_tensor, hF, hs, hG, 𝒜.tgt_sym, ArrowCatP.tgt_ident]),
        e2, hn, e3, ← cmp_assoc (f := 𝒜.tensorMor (𝒜.ident (x t)) (sh x p L))
          (by rw [𝒜.tgt_tensor, 𝒜.src_tensor, 𝒜.src_tensor, hs, hF, hG, ArrowCatP.tgt_ident, tgt_sh, 𝒜.tensorOb_assoc])
          (by rw [𝒜.tgt_tensor, 𝒜.tgt_tensor, ht, hF', hG', 𝒜.src_tensor, 𝒜.src_sym, ArrowCatP.src_ident]),
        𝒜.tensorMor_assoc, e4, ih, e5,
        cmp_assoc (f := 𝒜.tensorMor (f t) (fT f L)) (by rw [𝒜.tgt_tensor, ht, hft, 𝒜.src_tensor, ArrowCatP.src_ident, src_sh])
          (by obqs)]

end StrictPermCat

end StableAdams.AlgebraicPermutativeCategories
