module

public import StableAdams.Algebra.Homology.BarComplex.Homogeneous
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.BarComplex.HomogeneousDirectedUnion
import StableAdams.Algebra.Homology.BarComplex.InfiniteCyclic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homology of `K(ℚ, 1)` above degree one

For a field `R` of characteristic zero every element of which is rational (`R ≅ ℚ`), the
homogeneous bar complex `HC R R` of the additive group of `R` has `H_n = 0` for `n ≥ 2`
(`subsingleton_HC_homology`): `R` is the directed union of its infinite cyclic subgroups
`ℤ · (k!)⁻¹` (`stageQ`), the homology of each is the group homology of an infinite cyclic group
(`InfiniteCyclic.isZero_groupHomology`, through `inhomIso`), and every class of `HC R R` comes
from a stage (`HomogeneousBarChains.homology_exists_stage`).
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.HomogeneousBar

/-! ### Infinite cyclic groups -/

section Cyclic

variable (R : Type u) [CommRing R] {C : Type u} [AddCommGroup C] [Infinite C] (g : C)
  (hg : ∀ x : C, x ∈ AddSubgroup.zmultiples g)

include hg in
/-- `H_n(HC R C) = 0` for `n ≥ 2` when `C` is infinite cyclic. -/
theorem subsingleton_HC_homology_cyclic (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton ((HC R C).homology n) := by
  classical
  have hz : IsZero (groupHomology (trivRep R C) n) :=
    InfiniteCyclic.isZero_groupHomology R (G := Multiplicative C) (Multiplicative.ofAdd g)
      (fun x => by
        obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg (Multiplicative.toAdd x))
        refine ⟨k, ?_⟩
        change Multiplicative.ofAdd g ^ k = x
        rw [← ofAdd_zsmul, hk, ofAdd_toAdd]) _ n hn
  have e := HomologicalComplex.homologyMapIso (inhomIso R C) n
  have : Subsingleton (groupHomology (trivRep R C) n) :=
    (ModuleCat.subsingleton_of_isZero hz)
  exact @Equiv.subsingleton _ _ e.toLinearEquiv.toEquiv this

end Cyclic

/-! ### The rational stages -/

section Rational

variable {R : Type u} [Field R] [CharZero R]

/-- The stage `ℤ · (k!)⁻¹ ⊆ R`. -/
def stageQ (k : ℕ) : AddSubgroup R := AddSubgroup.zmultiples ((k.factorial : R)⁻¹)

lemma stageQ_mono {k l : ℕ} (h : k ≤ l) : stageQ (R := R) k ≤ stageQ l := by
  rw [stageQ, AddSubgroup.zmultiples_le]
  refine ⟨((l.factorial / k.factorial : ℕ) : ℤ), ?_⟩
  have hd := Nat.factorial_dvd_factorial h
  have hk : (k.factorial : R) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have hl : (l.factorial : R) ≠ 0 := by exact_mod_cast l.factorial_ne_zero
  change ((l.factorial / k.factorial : ℕ) : ℤ) • (l.factorial : R)⁻¹ = (k.factorial : R)⁻¹
  rw [zsmul_eq_mul, Int.cast_natCast, Nat.cast_div hd hk]
  field_simp

lemma stageQ_directed : Directed (· ≤ ·) (stageQ (R := R)) :=
  fun k l => ⟨max k l, stageQ_mono (le_max_left k l), stageQ_mono (le_max_right k l)⟩

lemma mem_stageQ (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c) (c : R) : ∃ k, c ∈ stageQ (R := R) k := by
  obtain ⟨q, rfl⟩ := hR c
  refine ⟨q.den, ⟨q.num * ((q.den.factorial / q.den : ℕ) : ℤ), ?_⟩⟩
  have hd : q.den ∣ q.den.factorial := Nat.dvd_factorial q.pos le_rfl
  have hden : (q.den : R) ≠ 0 := by exact_mod_cast q.den_nz
  have hf : (q.den.factorial : R) ≠ 0 := by exact_mod_cast q.den.factorial_ne_zero
  change (q.num * ((q.den.factorial / q.den : ℕ) : ℤ)) • (q.den.factorial : R)⁻¹ = (q : R)
  rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Nat.cast_div hd hden, Rat.cast_def]
  field_simp

lemma stageQ_infinite (k : ℕ) : Infinite (stageQ (R := R) k) := by
  have hne : ((k.factorial : R)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast k.factorial_ne_zero)
  refine Infinite.of_injective (fun n : ℕ => (⟨(n : ℤ) • (k.factorial : R)⁻¹, n, rfl⟩ :
    stageQ (R := R) k)) fun a b h => ?_
  have h' := congrArg Subtype.val h
  simp only [natCast_zsmul, nsmul_eq_mul] at h'
  exact_mod_cast mul_right_cancel₀ hne h'

variable (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- **`H_n(K(R, 1)) = 0` for `n ≥ 2`** (homogeneous bar model, `R ≅ ℚ`). -/
theorem subsingleton_HC_homology (n : ℕ) (hn : 2 ≤ n) : Subsingleton ((HC R R).homology n) := by
  refine ⟨fun x y => ?_⟩
  suffices h : ∀ z : (HC R R).homology n, z = 0 by rw [h x, h y]
  intro z
  obtain ⟨i, h', rfl⟩ := homology_exists_stage R (S := stageQ (R := R)) stageQ_directed
    (mem_stageQ hR) n z
  have := stageQ_infinite (R := R) i
  have hsub := subsingleton_HC_homology_cyclic R (C := stageQ (R := R) i)
    ⟨(i.factorial : R)⁻¹, AddSubgroup.mem_zmultiples _⟩ (fun x => by
      obtain ⟨m, hm⟩ := x.2
      exact ⟨m, Subtype.ext hm⟩) n hn
  rw [Subsingleton.elim h' 0, map_zero]

end Rational

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
