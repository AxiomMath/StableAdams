module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The monoid of components of a discrete Γ-space

For a commutative monoid `M`, the components of the discrete special Γ-space `H M` at `𝟏` are
`M` itself, and the commutative monoid structure of `GammaSpace.piZeroCommMonoid` is the
original addition: `π₀ (H M)(𝟏) ≃* Multiplicative M`. For `M = ℕ` this identifies the monoid
of `𝒩`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace MonoidGamma

variable (M : Type u) [AddCommMonoid M]

/-- The value at the nonbase point of an element of `M¹`. -/
def evalOne : (gammaSpace M).level 1 |>.π₀ → M :=
  SSet.π₀.lift (fun v : Vec M (FinPt.of 1) => v.1 1) fun x₀ x₁ e => by
    have h0 := e.src_eq
    have h1 := e.tgt_eq
    have : x₀ = x₁ := h0.symm.trans h1
    rw [this]

lemma evalOne_mk (v : Vec M (FinPt.of 1)) : evalOne M (SSet.π₀.mk v) = v.1 1 := rfl

variable {M} in
/-- The element of `M¹` with value `m`. -/
def single (m : M) : Vec M (FinPt.of 1) :=
  ⟨fun s => if s = 0 then 0 else m, by simp⟩

variable {M} in
lemma single_one (m : M) : (single m).1 1 = m := by simp [single]

lemma evalOne_bijective : Function.Bijective (evalOne M) := by
  constructor
  · intro a b hab
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
    have hab' : (v : Vec M (FinPt.of 1)).1 1 = (w : Vec M (FinPt.of 1)).1 1 := hab
    exact congrArg SSet.π₀.mk (vec_one_ext M hab')
  · intro m
    exact ⟨SSet.π₀.mk (single m), single_one m⟩

lemma push_fold_two (x : Vec M (FinPt.of 2)) :
    (push (FinPt.fold 2) x).1 1 = x.1 1 + x.1 2 := by
  rw [push_apply_ne _ _ (by decide)]
  rw [show (Finset.univ.filter fun t : Fin 3 => (FinPt.fold 2).toFun t = 1) = {1, 2} by
    decide]
  rw [Finset.sum_pair (by decide)]

/-- The components of `(H M)(𝟏)` with the Γ-monoid structure are `M` with its addition. -/
noncomputable def piZeroMulEquiv :
    letI := (gammaSpace M).piZeroCommMonoid (isSpecial M)
    ((gammaSpace M).level 1).π₀ ≃* Multiplicative M :=
  letI := (gammaSpace M).piZeroCommMonoid (isSpecial M)
  { toFun := fun a => Multiplicative.ofAdd (evalOne M a)
    invFun := fun m => SSet.π₀.mk (single (Multiplicative.toAdd m))
    left_inv := fun a => (evalOne_bijective M).1 (by
      simp only [toAdd_ofAdd, evalOne_mk, single_one])
    right_inv := fun m => by simp [evalOne_mk, single_one]
    map_mul' := fun a b => by
      obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
      obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
      let x : Vec M (FinPt.of 2) :=
        ⟨fun s => if s = 0 then 0 else if s = 1 then v.1 1 else w.1 1, by simp⟩
      have hx := (gammaSpace M).piZeroCommMonoid_mul_eq (isSpecial M) x
        (a := SSet.π₀.mk v) (b := SSet.π₀.mk w)
        (congrArg SSet.π₀.mk (vec_one_ext M (by
          change (push (FinPt.proj 2 0) x).1 1 = _
          rw [push_proj_one]; rfl)))
        (congrArg SSet.π₀.mk (vec_one_ext M (by
          change (push (FinPt.proj 2 1) x).1 1 = _
          rw [push_proj_one]; rfl)))
      rw [hx]
      change Multiplicative.ofAdd ((push (FinPt.fold 2) x).1 1) = _
      rw [push_fold_two]
      rfl }

end MonoidGamma

/-- The Γ-monoid of `𝒩` is `(ℕ, +)`. -/
noncomputable def natGammaSpace_piZeroMulEquiv :
    letI := natGammaSpace.piZeroCommMonoid natGammaSpace_isSpecial
    (natGammaSpace.level 1).π₀ ≃* Multiplicative ℕ :=
  MonoidGamma.piZeroMulEquiv ℕ

end StableAdams.GammaSpaceHomotopyTheory
