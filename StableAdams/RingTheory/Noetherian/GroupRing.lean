module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.Basic.Finite.Sum
import Mathlib.CategoryTheory.Category.Init
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The group ring of a finitely generated commutative group over a Noetherian ring is Noetherian

`isNoetherianRing_monoidAlgebra`: for a commutative Noetherian ring `k` and a finitely generated
commutative group `G`, `MonoidAlgebra k G` is a Noetherian ring. It is a quotient of the polynomial
ring in the variables `s ⊕ s` (`s` a finite generating set), the two copies mapping to `of g` and
`of g⁻¹` (`isNoetherianRing_of_surjective` and the Hilbert basis theorem).
-/

universe u

namespace StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration

variable (k : Type u) [CommRing k] (G : Type u) [CommGroup G]

open MonoidAlgebra

/-- The surjection from a polynomial ring onto the group ring. -/
noncomputable def polyToGroupRing (s : Finset G) :
    MvPolynomial (s ⊕ s) k →ₐ[k] MonoidAlgebra k G :=
  MvPolynomial.aeval (Sum.elim (fun g => of k G (g : G)) (fun g => of k G (g : G)⁻¹))

theorem polyToGroupRing_surjective (s : Finset G) (hs : Subgroup.closure (s : Set G) = ⊤) :
    Function.Surjective (polyToGroupRing k G s) := by
  set T := (polyToGroupRing k G s).range
  let H : Subgroup G :=
    { carrier := {g | of k G g ∈ T ∧ of k G g⁻¹ ∈ T}
      one_mem' := by
        refine ⟨?_, ?_⟩ <;> simpa [MonoidAlgebra.one_def] using T.one_mem
      mul_mem' := fun {a b} ha hb => by
        refine ⟨?_, ?_⟩
        · have := T.mul_mem ha.1 hb.1
          rwa [← map_mul] at this
        · have := T.mul_mem hb.2 ha.2
          rwa [← map_mul, ← mul_inv_rev] at this
      inv_mem' := fun {a} ha => by
        refine ⟨ha.2, ?_⟩
        simpa using ha.1 }
  have hle : Subgroup.closure (s : Set G) ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    exact ⟨⟨MvPolynomial.X (Sum.inl ⟨g, hg⟩), by simp [polyToGroupRing]⟩,
      ⟨MvPolynomial.X (Sum.inr ⟨g, hg⟩), by simp [polyToGroupRing]⟩⟩
  have hall : ∀ g : G, of k G g ∈ T := fun g => (hle (hs ▸ Subgroup.mem_top g)).1
  intro f
  have : f ∈ T := by
    induction f using MonoidAlgebra.induction_on with
    | of g => exact hall g
    | add f g hf hg => exact T.add_mem hf hg
    | smul r f hf => exact T.smul_mem hf r
  exact this

/-- **The group ring of a finitely generated commutative group over a Noetherian ring is
Noetherian.** -/
theorem isNoetherianRing_monoidAlgebra [IsNoetherianRing k] [Group.FG G] :
    IsNoetherianRing (MonoidAlgebra k G) := by
  obtain ⟨s, hs⟩ := Group.exists_of_isMulFG G
  exact isNoetherianRing_of_surjective _ _ (polyToGroupRing k G s).toRingHom
    (polyToGroupRing_surjective k G s hs)

end StableAdams.ConnectiveComplexKTheory.SerreFiniteGeneration
