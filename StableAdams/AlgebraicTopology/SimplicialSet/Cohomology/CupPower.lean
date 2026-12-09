module

public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.CrossProduct
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Even cup powers, the binomial formula and scalar Kronecker pairings

For classes `A, B ∈ H²(K; ℚ)` the cup powers `Aʲ ∈ H^{2j}(K; ℚ)` satisfy the binomial formula
`(A + B)ⁿ = ∑_{i + j = n} (n choose i) Aⁱ ⌣ Bʲ` (from associativity and graded commutativity of the
cup product). The Kronecker pairing is recorded as a scalar `⟨α, a⟩ ∈ ℚ`, with the cross-product
formula `⟨α × β, a × b⟩ = ⟨α, a⟩ ⟨β, b⟩` and its vanishing in mismatched bidegrees.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex Opposite
  Finset
open scoped Simplicial TensorProduct

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-! ### Cup powers -/

/-- The cup powers `Aʲ ∈ H^{2j}` of a class `A ∈ H²`. -/
def cupPow (K : SSet.{0}) (A : HQ K 2) (j : ℕ) : HQ K (2 * j) :=
  match j with
  | 0 => oneQ K
  | j + 1 => cupQ K 2 (2 * j) (2 * (j + 1)) (by ring) A (cupPow K A j)

lemma cupPow_zero (K : SSet.{0}) (A : HQ K 2) : cupPow K A 0 = oneQ K := rfl

lemma cupPow_succ (K : SSet.{0}) (A : HQ K 2) (j : ℕ) :
    cupPow K A (j + 1) = cupQ K 2 (2 * j) (2 * (j + 1)) (by ring) A (cupPow K A j) := rfl

lemma HQmap_oneQ {K L : SSet.{0}} (f : K ⟶ L) : HQmap f 0 (oneQ L) = oneQ K := by
  rw [oneQ, oneQ, HQmap, SSet.cochainComplexMap,
    TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_homologyπ_apply]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cyclesMap_linearYonedaFunctor_map_apply]
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk, HomologicalComplex.iCycles_moduleCatCyclesMk]
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [SSet.ι_chainComplexMap_f_assoc, SSet.ιChainComplex_constCochain,
    SSet.ιChainComplex_constCochain]

lemma HQmap_cupPow {K L : SSet.{0}} (f : K ⟶ L) (A : HQ L 2) (j : ℕ) :
    HQmap f (2 * j) (cupPow L A j) = cupPow K (HQmap f 2 A) j := by
  induction j with
  | zero => exact HQmap_oneQ f
  | succ j ih => rw [cupPow_succ, cupPow_succ, ← cupQ_naturality, ih]

/-- The mixed term `Aⁱ ⌣ Bʲ` in degree `2n` (zero unless `i + j = n`). -/
def mixTerm (K : SSet.{0}) (A B : HQ K 2) (n i j : ℕ) : HQ K (2 * n) :=
  if h : i + j = n then cupQ K (2 * i) (2 * j) (2 * n) (by omega) (cupPow K A i) (cupPow K B j)
  else 0

lemma mixTerm_of_eq (K : SSet.{0}) (A B : HQ K 2) {n i j : ℕ} (h : i + j = n) :
    mixTerm K A B n i j = cupQ K (2 * i) (2 * j) (2 * n) (by omega) (cupPow K A i) (cupPow K B j) :=
  dite_eq_left h

lemma cupQ_mixTerm_left (K : SSet.{0}) (A B : HQ K 2) {n i j : ℕ} (h : i + j = n) :
    cupQ K 2 (2 * n) (2 * (n + 1)) (by ring) A (mixTerm K A B n i j) =
      mixTerm K A B (n + 1) (i + 1) j := by
  rw [mixTerm_of_eq K A B h, mixTerm_of_eq K A B (by omega : i + 1 + j = n + 1),
    ← cupQ_assoc K (p := 2) (q := 2 * i) (r := 2 * j) (m := 2 * (i + 1)) (by ring) (by omega)]
  rfl

lemma cupQ_mixTerm_right (K : SSet.{0}) (A B : HQ K 2) {n i j : ℕ} (h : i + j = n) :
    cupQ K 2 (2 * n) (2 * (n + 1)) (by ring) B (mixTerm K A B n i j) =
      mixTerm K A B (n + 1) i (j + 1) := by
  rw [mixTerm_of_eq K A B h, mixTerm_of_eq K A B (by omega : i + (j + 1) = n + 1),
    ← cupQ_assoc K (p := 2) (q := 2 * i) (r := 2 * j) (m := 2 + 2 * i) rfl (by omega)]
  rw [cupQ_comm K (p := 2 * i) (q := 2) (n := 2 + 2 * i) (by ring) (cupPow K A i) B]
  rw [show ((-1 : ℤ) ^ (2 * i * 2)) = 1 by rw [pow_mul, show (2 * i) = 2 * i from rfl]; simp]
  rw [one_smul, cupQ_assoc K (p := 2 * i) (q := 2) (r := 2 * j) (m' := 2 * (j + 1)) (by ring)
    (by omega) (by ring) (by omega)]
  rfl

/-- **The binomial formula for cup powers.** -/
theorem cupPow_add (K : SSet.{0}) (A B : HQ K 2) (n : ℕ) :
    cupPow K (A + B) n = ∑ x ∈ antidiagonal n, (n.choose x.1 : ℚ) • mixTerm K A B n x.1 x.2 := by
  induction n with
  | zero =>
    simp only [Nat.antidiagonal_zero, sum_singleton, Nat.choose_self, Nat.cast_one, one_smul]
    rw [mixTerm_of_eq K A B (n := 0) (i := 0) (j := 0) rfl]
    exact (cupQ_one_left K (oneQ K)).symm
  | succ n ih =>
    rw [cupPow_succ, ih, map_sum]
    have hsum : ∀ (x : ℕ × ℕ), x ∈ antidiagonal n →
        cupQ K 2 (2 * n) (2 * (n + 1)) (by ring) (A + B)
          ((n.choose x.1 : ℚ) • mixTerm K A B n x.1 x.2) =
        (n.choose x.1 : ℚ) • (mixTerm K A B (n + 1) (x.1 + 1) x.2 +
          mixTerm K A B (n + 1) x.1 (x.2 + 1)) := by
      intro x hx
      have hx' : x.1 + x.2 = n := mem_antidiagonal.1 hx
      rw [map_smul, map_add, LinearMap.add_apply, cupQ_mixTerm_left K A B hx',
        cupQ_mixTerm_right K A B hx']
    rw [sum_congr rfl hsum]
    simp only [smul_add, sum_add_distrib]
    -- Pascal's rule
    have e1 : ∑ x ∈ antidiagonal (n + 1), ((n + 1).choose x.1 : ℚ) • mixTerm K A B (n + 1) x.1 x.2 =
        mixTerm K A B (n + 1) 0 (n + 1) +
          ∑ x ∈ antidiagonal n, ((n.choose x.1 : ℚ) + (n.choose (x.1 + 1) : ℚ)) •
            mixTerm K A B (n + 1) (x.1 + 1) x.2 := by
      rw [Nat.sum_antidiagonal_succ]
      congr 1
      · simp
      · refine sum_congr rfl fun x _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
    have e2 : ∑ x ∈ antidiagonal n, (n.choose x.1 : ℚ) • mixTerm K A B (n + 1) x.1 (x.2 + 1) =
        mixTerm K A B (n + 1) 0 (n + 1) +
          ∑ x ∈ antidiagonal n, (n.choose (x.1 + 1) : ℚ) • mixTerm K A B (n + 1) (x.1 + 1) x.2 := by
      have := Nat.sum_antidiagonal_succ' (f := fun x : ℕ × ℕ =>
        (n.choose x.1 : ℚ) • mixTerm K A B (n + 1) x.1 x.2) (n := n)
      have h' := Nat.sum_antidiagonal_succ (f := fun x : ℕ × ℕ =>
        (n.choose x.1 : ℚ) • mixTerm K A B (n + 1) x.1 x.2) (n := n)
      simp only [Nat.choose_succ_self, Nat.cast_zero, zero_smul, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_smul] at this h'
      rw [← this, h']
    rw [e1, e2]
    have e3 : ∑ x ∈ antidiagonal n, ((n.choose x.1 : ℚ) + (n.choose (x.1 + 1) : ℚ)) •
        mixTerm K A B (n + 1) (x.1 + 1) x.2 =
        ∑ x ∈ antidiagonal n, (n.choose x.1 : ℚ) • mixTerm K A B (n + 1) (x.1 + 1) x.2 +
          ∑ x ∈ antidiagonal n, (n.choose (x.1 + 1) : ℚ) • mixTerm K A B (n + 1) (x.1 + 1) x.2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ => add_smul _ _ _
    rw [e3]
    abel

/-! ### Scalar Kronecker pairings and cross products -/

/-- The Kronecker pairing `⟨α, a⟩ ∈ ℚ`. -/
def pairQ {K : SSet.{0}} {n : ℕ} (α : HQ K n) (a : HoQ K n) : ℚ := (kronQ K n α) a

lemma pairQ_naturality {K L : SSet.{0}} (f : K ⟶ L) {n : ℕ} (α : HQ L n) (a : HoQ K n) :
    pairQ (HQmap f n α) a = pairQ α (homologyMap (SSet.chainComplexMap f QU) n a) := by
  rw [pairQ, pairQ, kronQ_naturality]
  rfl

lemma pairQ_add_left {K : SSet.{0}} {n : ℕ} (α β : HQ K n) (a : HoQ K n) :
    pairQ (α + β) a = pairQ α a + pairQ β a := by
  rw [pairQ, pairQ, pairQ, map_add]
  rfl

lemma pairQ_smul_left {K : SSet.{0}} {n : ℕ} (r : ℚ) (α : HQ K n) (a : HoQ K n) :
    pairQ (r • α) a = r * pairQ α a := by
  rw [pairQ, pairQ, map_smul]
  rfl

lemma pairQ_zero_left {K : SSet.{0}} {n : ℕ} (a : HoQ K n) : pairQ (0 : HQ K n) a = 0 := by
  rw [pairQ, map_zero]
  rfl

lemma pairQ_sum_left {K : SSet.{0}} {n : ℕ} {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → HQ K n) (a : HoQ K n) : pairQ (∑ i ∈ s, α i) a = ∑ i ∈ s, pairQ (α i) a := by
  induction s using Finset.induction_on with
  | empty => simp [pairQ_zero_left]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, pairQ_add_left, ih]

/-- The cohomology cross product `α × β = pr₁^* α ⌣ pr₂^* β`. -/
abbrev crossH {K L : SSet.{0}} {p q n : ℕ} (h : p + q = n) (α : HQ K p) (β : HQ L q) :
    HQ (K ⊗ L) n :=
  cupQ (K ⊗ L) p q n h (HQmap (fst K L) p α) (HQmap (snd K L) q β)

/-- The homology cross product of two classes. -/
abbrev crossHo {K L : SSet.{0}} {p q n : ℕ} (h : p + q = n) (a : HoQ K p) (b : HoQ L q) :
    HoQ (K ⊗ L) n :=
  homCrossQ K L p q n h (a ⊗ₜ b)

lemma pairQ_cross {K L : SSet.{0}} {p q n : ℕ} (h : p + q = n) (α : HQ K p) (β : HQ L q)
    (a : HoQ K p) (b : HoQ L q) : pairQ (crossH h α β) (crossHo h a b) = pairQ α a * pairQ β b := by
  have := congrArg (fun φ => (ConcreteCategory.hom φ) (a ⊗ₜ b)) (homCrossQ_kronQ_cup K L p q n h α β)
  simp only [ConcreteCategory.comp_apply] at this
  refine this.trans ?_
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  rfl

lemma pairQ_cross_of_ne {K L : SSet.{0}} {p q p' q' n : ℕ} (h : p + q = n) (h' : p' + q' = n)
    (hp : p' ≠ p) (α : HQ K p) (β : HQ L q) (a : HoQ K p') (b : HoQ L q') :
    pairQ (crossH h α β) (crossHo h' a b) = 0 := by
  have := congrArg (fun φ => (ConcreteCategory.hom φ) (a ⊗ₜ b))
    (homCrossQ_kronQ_cup_of_ne K L p q p' q' n h h' hp α β)
  simp only [ConcreteCategory.comp_apply] at this
  exact this.trans rfl

end StableAdams.ConnectiveComplexKTheory
