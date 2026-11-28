module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite intersections of prime ideals are radical

* `isRadical_finset_inf`: the infimum of a finite family of prime ideals is a radical ideal.
-/

noncomputable section

open CategoryTheory MvPolynomial Topology

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A]

lemma isRadical_finset_inf {ι : Type*} (s : Finset ι) (f : ι → Ideal A) (hf : ∀ i ∈ s, (f i).IsPrime) :
    (s.inf f).IsRadical := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.inf_empty]; exact fun x _ => Submodule.mem_top
  | insert i s hi ih =>
    rw [Finset.inf_insert]
    exact (hf i (Finset.mem_insert_self i s)).isRadical.inf
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
