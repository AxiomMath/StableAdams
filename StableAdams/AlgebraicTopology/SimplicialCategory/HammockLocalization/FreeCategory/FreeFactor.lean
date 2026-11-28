module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.PathCategory.Basic
import Batteries.Tactic.Lint.Basic
import Batteries.Tactic.Lint.Misc
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD

@[expose] public section

/-!
# The free path category on two disjoint generating sets

The setting is `C = Path(M ⊔ E)` on a fixed
vertex type `V` and `W = Path(M)`, the literal generating-subquiver inclusion (the paths all of
whose letters lie in `M`).

* `MEQ M E`: the quiver with arrows `M a b ⊕ E a b`; `Cf M E = Paths (MEQ M E)`;
* `nE p`: the number of `E` letters; `IsM p : nE p = 0`; `WM M E` the corresponding multiplicative
  morphism property (`W = Path(M)`);
* `last_unique`: **cancellation**: a path has at most one decomposition `v · e · s` with `e` an
  `E` letter and `s` an `M` word; `exists_last`: such a decomposition exists when some letter
  lies in `E`.
-/

open CategoryTheory Quiver

universe w u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF

variable {V : Type u} (M E : V → V → Type w)

/-- The vertex type with arrows `M ⊔ E`. -/
@[nolint unusedArguments]
def MEQ (_M _E : V → V → Type w) : Type u := V

instance : Quiver (MEQ M E) where
  Hom a b := M a b ⊕ E a b

/-- **`C = Path(M ⊔ E)`.** -/
abbrev Cf : Type u := Paths (MEQ M E)

variable {M E}

/-- An `M` letter. -/
abbrev mA {a b : MEQ M E} (m : M a b) : a ⟶ b := (Sum.inl m : M a b ⊕ E a b)

/-- An `E` letter. -/
abbrev eA {a b : MEQ M E} (e : E a b) : a ⟶ b := (Sum.inr e : M a b ⊕ E a b)

/-- The vertex of `C` at `a`. -/
abbrev vx (a : V) : Cf M E := (a : MEQ M E)

/-- An `E` letter as an arrow of `C`. -/
abbrev eArr {a b : V} (e : E a b) : (vx a : Cf M E) ⟶ vx b := (eA (M := M) e).toPath

lemma hom_cases {b c : MEQ M E} (x : b ⟶ c) : (∃ m : M b c, x = mA m) ∨ (∃ e : E b c, x = eA e) :=
  match (x : M b c ⊕ E b c) with
  | Sum.inl m => Or.inl ⟨m, rfl⟩
  | Sum.inr e => Or.inr ⟨e, rfl⟩

lemma mA_ne_eA {b c : MEQ M E} (m : M b c) (e : E b c) : mA m ≠ eA e := fun h => by
  cases h

/-- The number of `E` letters. -/
def nE {a : MEQ M E} : {b : MEQ M E} → Path a b → ℕ
  | _, Path.nil => 0
  | _, Path.cons p x => nE p + Sum.elim (fun _ => 0) (fun _ => 1) (show M _ _ ⊕ E _ _ from x)

@[simp] lemma nE_nil (a : MEQ M E) : nE (Path.nil : Path a a) = 0 := rfl

@[simp] lemma nE_cons_m {a b c : MEQ M E} (p : Path a b) (m : M b c) :
    nE (p.cons (mA m)) = nE p := rfl

@[simp] lemma nE_cons_e {a b c : MEQ M E} (p : Path a b) (e : E b c) :
    nE (p.cons (eA e)) = nE p + 1 := rfl

lemma nE_comp {a b : MEQ M E} (p : Path a b) {c : MEQ M E} (q : Path b c) :
    nE (p.comp q) = nE p + nE q := by
  induction q with
  | nil => rfl
  | cons q x ih =>
    rw [Path.comp_cons]
    rcases hom_cases x with ⟨m, rfl⟩ | ⟨e, rfl⟩
    · rw [nE_cons_m, nE_cons_m, ih]
    · rw [nE_cons_e, nE_cons_e, ih]; omega

/-- All letters lie in `M`. -/
def IsM {a b : MEQ M E} (p : Path a b) : Prop := nE p = 0

@[simp] lemma isM_nil (a : MEQ M E) : IsM (Path.nil : Path a a) := rfl

lemma isM_comp {a b c : MEQ M E} (p : Path a b) (q : Path b c) :
    IsM (p.comp q) ↔ IsM p ∧ IsM q := by
  unfold IsM; rw [nE_comp]; omega

lemma isM_cons_m {a b c : MEQ M E} (p : Path a b) (m : M b c) :
    IsM (p.cons (mA m)) ↔ IsM p := Iff.rfl

lemma not_isM_cons_e {a b c : MEQ M E} (p : Path a b) (e : E b c) : ¬ IsM (p.cons (eA e)) := by
  unfold IsM; rw [nE_cons_e]; omega

variable (M E) in
/-- **`W = Path(M)`**: the arrows of `C` all of whose letters lie in `M`. -/
def WM : MorphismProperty (Cf M E) := fun _ _ p => IsM p

instance : (WM M E).IsMultiplicative where
  id_mem _ := rfl
  comp_mem f g hf hg := (isM_comp f g).2 ⟨hf, hg⟩

/-! ### Cancellation at the last `E` letter -/

lemma cons_eq_cons {a b₁ b₂ c : MEQ M E} {p₁ : Path a b₁} {p₂ : Path a b₂} {x₁ : b₁ ⟶ c}
    {x₂ : b₂ ⟶ c} (h : p₁.cons x₁ = p₂.cons x₂) : b₁ = b₂ ∧ HEq p₁ p₂ ∧ HEq x₁ x₂ := by
  cases h
  exact ⟨rfl, HEq.rfl, HEq.rfl⟩

lemma eA_heq {c d c' d' : MEQ M E} {e : E c d} {e' : E c' d'} (hc : c = c') (hd : d = d')
    (h : HEq (eA e) (eA e')) : HEq e e' := by
  subst hc hd; exact heq_of_eq (Sum.inr_injective (eq_of_heq h))

lemma mA_heq {c d c' d' : MEQ M E} {m : M c d} {m' : M c' d'} (hc : c = c') (hd : d = d')
    (h : HEq (mA m) (mA m')) : HEq m m' := by
  subst hc hd; exact heq_of_eq (Sum.inl_injective (eq_of_heq h))

lemma not_mA_heq_eA {c d c' : MEQ M E} {m : M c d} {e : E c' d} (hc : c = c')
    (h : HEq (mA m) (eA e)) : False := by
  subst hc; exact mA_ne_eA m e (eq_of_heq h)

/-- **Uniqueness of the last-letter decomposition.** -/
theorem last_unique {a c d c' d' : MEQ M E} (v : Path a c) (e : E c d) (v' : Path a c')
    (e' : E c' d') {b : MEQ M E} (s : Path d b) :
    ∀ (s' : Path d' b), IsM s → IsM s' →
      (v.cons (eA e)).comp s = (v'.cons (eA e')).comp s' →
        c = c' ∧ d = d' ∧ HEq v v' ∧ HEq e e' ∧ HEq s s' := by
  induction s with
  | nil =>
    intro s' _ hs' h
    cases s' with
    | nil =>
      rw [Path.comp_nil, Path.comp_nil] at h
      obtain ⟨h1, h2, h3⟩ := cons_eq_cons h
      exact ⟨h1, rfl, h2, eA_heq h1 rfl h3, HEq.rfl⟩
    | cons s' x =>
      rcases hom_cases x with ⟨m, rfl⟩ | ⟨e2, rfl⟩
      · rw [Path.comp_nil, Path.comp_cons] at h
        obtain ⟨h1, -, h3⟩ := cons_eq_cons h
        exact (not_mA_heq_eA h1.symm h3.symm).elim
      · exact absurd hs' (not_isM_cons_e _ _)
  | cons s x ih =>
    intro s' hs hs' h
    rcases hom_cases x with ⟨m, rfl⟩ | ⟨e2, rfl⟩
    · cases s' with
      | nil =>
        rw [Path.comp_nil, Path.comp_cons] at h
        obtain ⟨h1, -, h3⟩ := cons_eq_cons h
        exact (not_mA_heq_eA h1 h3).elim
      | cons s' x' =>
        rcases hom_cases x' with ⟨m', rfl⟩ | ⟨e3, rfl⟩
        · rw [Path.comp_cons, Path.comp_cons] at h
          obtain ⟨h1, h2, h3⟩ := cons_eq_cons h
          subst h1
          obtain ⟨r1, r2, r3, r4, r5⟩ := ih s' hs hs' (eq_of_heq h2)
          refine ⟨r1, r2, r3, r4, ?_⟩
          subst r2
          cases r5
          have := mA_heq rfl rfl h3
          cases this
          rfl
        · exact absurd hs' (not_isM_cons_e _ _)
    · exact absurd hs (not_isM_cons_e _ _)

/-- A path with an `E` letter decomposes at its last `E` letter. -/
theorem exists_last {a : MEQ M E} {b : MEQ M E} (p : Path a b) (hp : ¬ IsM p) :
    ∃ (c d : MEQ M E) (v : Path a c) (e : E c d) (s : Path d b), IsM s ∧
      p = (v.cons (eA e)).comp s := by
  induction p with
  | nil => exact absurd rfl hp
  | cons p x ih =>
    rcases hom_cases x with ⟨m, rfl⟩ | ⟨e, rfl⟩
    · obtain ⟨c, d, v, e, s, hs, rfl⟩ := ih ((isM_cons_m _ _).not.1 hp)
      exact ⟨c, d, v, e, s.cons (mA m), hs, by rw [Path.comp_cons]⟩
    · exact ⟨_, _, p, e, Path.nil, rfl, by rw [Path.comp_nil]⟩

lemma nE_last {a b c d : MEQ M E} (v : Path a c) (e : E c d) (s : Path d b) (hs : IsM s) :
    nE ((v.cons (eA e)).comp s) = nE v + 1 := by
  rw [nE_comp, hs, nE_cons_e]

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF
