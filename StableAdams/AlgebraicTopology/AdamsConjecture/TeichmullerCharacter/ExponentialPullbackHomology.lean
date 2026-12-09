module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.ExponentialPullback
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import StableAdams.Algebra.Homology.BarComplex.DirectedUnion
import StableAdams.Algebra.Homology.BarComplex.InfiniteCyclic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Mod-`p` acyclicity of `A_q`
-/

open CategoryTheory CategoryTheory.Limits groupHomology
open scoped TensorProduct

namespace StableAdams.ArithmeticFractureSquare

section Exactness

universe u

variable {k G : Type u} [CommRing k] [Group G] (A : Rep k G)

theorem exists_boundary_of_isZero (n : ℕ) (h : IsZero (groupHomology A (n + 1)))
    (y : (Fin (n + 1) → G) →₀ A) (hy : ((inhomogeneousChains A).d (n + 1) n).hom y = 0) :
    ∃ w, ((inhomogeneousChains A).d (n + 2) (n + 1)).hom w = y := by
  have hex : (inhomogeneousChains A).ExactAt (n + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr h
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  exact hex y hy

theorem isZero_of_exists_boundary (n : ℕ)
    (h : ∀ y : (Fin (n + 1) → G) →₀ A, ((inhomogeneousChains A).d (n + 1) n).hom y = 0 →
      ∃ w, ((inhomogeneousChains A).d (n + 2) (n + 1)).hom w = y) :
    IsZero (groupHomology A (n + 1)) := by
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact h

end Exactness

variable (q : ℕ) [Fact q.Prime]

/-- `A_q` as a multiplicative group. -/
abbrev AqGroup : Type := Multiplicative (Aq q)

/-- The indices of the stages: positive `m` prime to `q`. -/
def StageIndex : Type := {m : ℕ // 0 < m ∧ ¬ q ∣ m}

instance : Nonempty (StageIndex q) := ⟨⟨1, one_pos, fun h => (Fact.out : q.Prime).one_lt.ne'
  (Nat.dvd_one.mp h)⟩⟩

/-- The stage `A_m = (1/m)ℤ ⊂ A_q`. -/
def stage (m : StageIndex q) : Subgroup (AqGroup q) where
  carrier := {x | ((Multiplicative.toAdd x : Aq q) : ℚ) ∈ Astage m.1}
  one_mem' := (Astage m.1).zero_mem
  mul_mem' {a b} ha hb := by
    show ((Multiplicative.toAdd a : Aq q) : ℚ) + ((Multiplicative.toAdd b : Aq q) : ℚ) ∈ Astage m.1
    exact (Astage m.1).add_mem ha hb
  inv_mem' {a} ha := by
    show -((Multiplicative.toAdd a : Aq q) : ℚ) ∈ Astage m.1
    exact (Astage m.1).neg_mem ha

theorem stage_directed : Directed (· ≤ ·) (stage q) := by
  intro m n
  refine ⟨⟨m.1 * n.1, Nat.mul_pos m.2.1 n.2.1, fun h => ?_⟩, ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
    exacts [m.2.2 h, n.2.2 h]
  · exact fun x hx => Astage_mono m.2.1 (Nat.mul_pos m.2.1 n.2.1) (dvd_mul_right _ _) hx
  · exact fun x hx => Astage_mono n.2.1 (Nat.mul_pos m.2.1 n.2.1) (dvd_mul_left _ _) hx

theorem stage_cover (x : AqGroup q) : ∃ m, x ∈ stage q m := by
  obtain ⟨m, hm, hqm, hx⟩ := (Aq_eq_iSup_Astage q).1 _ (Multiplicative.toAdd x).2
  exact ⟨⟨m, hm, hqm⟩, hx⟩

/-- The generator `1/m` of the stage `A_m`. -/
def stageGen (m : StageIndex q) : stage q m :=
  ⟨Multiplicative.ofAdd ⟨(1 : ℚ) / m.1, Astage_le_Aq q m.2.1 m.2.2
    (AddSubgroup.mem_zmultiples _)⟩, AddSubgroup.mem_zmultiples _⟩

theorem stageGen_zpow (m : StageIndex q) (a : ℤ) :
    (((Multiplicative.toAdd ((stageGen q m ^ a : stage q m) : AqGroup q)) : Aq q) : ℚ) =
      a * (1 / m.1 : ℚ) := by
  change (((a • Multiplicative.toAdd ((stageGen q m : stage q m) : AqGroup q) : Aq q)) : ℚ) = _
  rw [AddSubgroup.coe_zsmul, zsmul_eq_mul]
  rfl

theorem stageGen_generates (m : StageIndex q) (x : stage q m) :
    x ∈ Subgroup.zpowers (stageGen q m) := by
  obtain ⟨a, ha⟩ := AddSubgroup.mem_zmultiples_iff.mp x.2
  refine ⟨a, Subtype.ext ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [← ha, stageGen_zpow, zsmul_eq_mul]

instance (m : StageIndex q) : Infinite (stage q m) := by
  refine Infinite.of_injective (fun a : ℤ => stageGen q m ^ a) fun a b h => ?_
  have := congrArg (fun x : stage q m => (((Multiplicative.toAdd (x : AqGroup q)) : Aq q) : ℚ)) h
  simp only [stageGen_zpow] at this
  have hm : (1 / m.1 : ℚ) ≠ 0 := by
    have : (m.1 : ℚ) ≠ 0 := by exact_mod_cast m.2.1.ne'
    positivity
  exact_mod_cast mul_right_cancel₀ hm this

/-- `p`-divisibility of `A_q` for a prime `p ≠ q`. -/
theorem Aq_divisible (p : ℕ) [Fact p.Prime] (hpq : p ≠ q) (x : Aq q) :
    ∃ y : Aq q, p • y = x := by
  have hy : (x : ℚ) / p ∈ Aq q := by
    obtain ⟨a, m, hm, hqm, hx⟩ := (mem_Aq_iff q x).mp x.2
    refine (mem_Aq_iff q _).mpr ⟨a, m * p, Nat.mul_pos hm (Fact.out : p.Prime).pos, fun h => ?_, ?_⟩
    · rcases (Nat.Prime.dvd_mul Fact.out).mp h with h | h
      · exact hqm h
      · exact hpq ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp h).symm
    · rw [hx]; push_cast; field_simp
  refine ⟨⟨_, hy⟩, Subtype.ext ?_⟩
  rw [AddSubgroup.coe_nsmul, nsmul_eq_mul]
  have : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  field_simp

variable {q}

theorem tensor_subsingleton (p : ℕ) [Fact p.Prime] (hpq : p ≠ q) (k : Type) [CommRing k]
    (hp : (p : k) = 0) :
    Subsingleton (Additive (Group.Abelianization (AqGroup q)) ⊗[ℤ] k) := by
  have key : ∀ z : Additive (Group.Abelianization (AqGroup q)) ⊗[ℤ] k, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b =>
      obtain ⟨g, hg⟩ : ∃ g : AqGroup q, Group.Abelianization.of g = Additive.toMul a :=
        QuotientGroup.mk_surjective _
      rw [show a = Additive.ofMul (Group.Abelianization.of g) by rw [hg]; rfl]
      obtain ⟨h, hh⟩ := Aq_divisible q p hpq (Multiplicative.toAdd g)
      have hg : Additive.ofMul (Group.Abelianization.of g) =
          (p : ℤ) • Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd h)) := by
        rw [natCast_zsmul, ← ofMul_pow, ← map_pow]
        congr
        apply Multiplicative.toAdd.injective
        rw [toAdd_pow, toAdd_ofAdd]
        exact hh.symm
      rw [hg, TensorProduct.smul_tmul, zsmul_eq_mul, Int.cast_natCast, hp, zero_mul,
        TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- `H₁(A_q; k) = 0` when `p = 0` in `k`. -/
theorem isZero_H1_Aq (p : ℕ) [Fact p.Prime] (hpq : p ≠ q) (k : Type) [CommRing k]
    (hp : (p : k) = 0) : IsZero (groupHomology (Rep.trivial k (AqGroup q) k) 1) := by
  have := tensor_subsingleton (q := q) p hpq k hp
  have hs : Subsingleton (groupHomology (Rep.trivial k (AqGroup q) k) 1) :=
    (H1AddEquivOfIsTrivial (Rep.trivial k (AqGroup q) k)).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- `Hₙ(A_q; k) = 0` for `n ≥ 2`, for every commutative ring `k`. -/
theorem isZero_groupHomology_Aq_add_two (k : Type) [CommRing k] (n : ℕ) :
    IsZero (groupHomology (Rep.trivial k (AqGroup q) k) (n + 2)) := by
  classical
  apply isZero_of_exists_boundary _ (n + 1)
  intro z hz
  refine DirectedUnion.exact_of_stages (k := k) (stage q) (stage_directed q) (stage_cover q) (n + 1)
    (fun m y hy => exists_boundary_of_isZero (Rep.trivial k (stage q m) k) (n + 1)
      (InfiniteCyclic.isZero_groupHomology k (stageGen q m) (stageGen_generates q m)
        (Rep.trivial k (stage q m) k) (n + 2) (by omega)) y hy) z hz

/-- `q-local-rational-group-mod-p-acyclicity` (bar homology): for distinct primes `p, q`,
`H₀(A_q; 𝔽_p) ≅ 𝔽_p` and `Hₙ(A_q; 𝔽_p) = 0` for `n > 0`. -/
theorem q_local_rational_group_mod_p_acyclicity (p : ℕ) [Fact p.Prime] (hpq : p ≠ q) :
    Nonempty (groupHomology (Rep.trivial (ZMod p) (AqGroup q) (ZMod p)) 0 ≅
      ModuleCat.of (ZMod p) (ZMod p)) ∧
    ∀ n, 0 < n → IsZero (groupHomology (Rep.trivial (ZMod p) (AqGroup q) (ZMod p)) n) := by
  refine ⟨⟨H0IsoOfIsTrivial _⟩, fun n hn => ?_⟩
  obtain _ | _ | n := n
  · omega
  · exact isZero_H1_Aq p hpq (ZMod p) (ZMod.natCast_self p)
  · exact isZero_groupHomology_Aq_add_two (ZMod p) n

end StableAdams.ArithmeticFractureSquare
