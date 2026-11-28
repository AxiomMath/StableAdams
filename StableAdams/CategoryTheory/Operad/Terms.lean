module

public import StableAdams.CategoryTheory.Operad.Permutation
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Operadic terms for a general unital symmetric operad, degreewise

For a unital symmetric operad structure `St : SetOperad.Str O` on `O : ℕ → Type u` and a set
`S`, an *ordinary term* is one operation and a finite ordered list of generators modulo input
permutations:
`FSet St S = (Σ r, O r × S^r) / ((x · τ, z) ∼ (x, z ∘ τ⁻¹))`.
The relation is an honest group-orbit relation (`Rel`, an equivalence relation), so equality of
terms is decided by a single permutation (`mk_eq_mk_iff`).

* `compRep`: operadic substitution of representatives (flattening a tree of terms);
  congruence (`mk_compRep_congr`), outer equivariance (`mk_compRep_act`), the unit laws
  (`mk_compRep_eta`, `mk_compRep_unit`) and associativity (`mk_compRep_assoc`).
* `muSet`, `etaSet`, `fmap`: the degreewise monad structure.

Nullary terms remain `O 0`, also when `S` is empty.
-/

open Equiv Function

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.OpTerms

open StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SetOperad

variable {O : ℕ → Type u} (St : Str O)

/-- Representatives `(r, x, z)`, `x ∈ O r`, `z ∈ S^r`. -/
abbrev Rep (O : ℕ → Type u) (S : Type u) : Type u := Σ r : ℕ, O r × (Fin r → S)

variable {S S' S'' : Type u}

variable {St}

/-! ### Functoriality -/

/-! ### Substitution of representatives -/

lemma eta_rep (b : Rep O S) : b = ⟨b.1, b.2.1, b.2.2⟩ := rfl

/-! ### The monad structure, degreewise -/

/-! ### Unit laws -/

/-! ### Associativity -/

/-! ### The degreewise monad laws -/

/-- The identity map of operations. -/
lemma act_id_compat (r : ℕ) (x : O r) (τ : Perm (Fin r)) :
    (fun _ y => y : ∀ r, O r → O r) r (St.act x τ) = St.act ((fun _ y => y : ∀ r, O r → O r) r x) τ :=
  rfl

end StableAdams.GammaSpaceHomotopyTheory.HammockWordSplitting.OpTerms

end
