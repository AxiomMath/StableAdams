module

public import Mathlib.Algebra.DirectSum.Algebra
public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.CupPower
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The even rational cohomology ring and the polynomial description of the torus bar

For a simplicial set `K`, the even rational cohomology `⨁ₖ H^{2k}(K; ℚ)` with the cup product is a
commutative graded `ℚ`-algebra (associativity, unit and graded commutativity of `cupQ`). For the
selected torus bar, the `ℚ`-algebra map `ℚ[X₀, …, X_{n-1}] → ⨁ₖ H^{2k}(B_sing Tⁿ; ℚ)` sending `X_j`
to the character class `y_j` is an isomorphism, for every `n ≥ 0`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite Finset DirectSum
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

variable (K : SSet.{0})

/-- The even cohomology, graded by half the degree. -/
abbrev EvC (k : ℕ) : Type := HQ K (2 * k)

instance (k : ℕ) : AddCommGroup (EvC K k) := inferInstanceAs (AddCommGroup (HQ K (2 * k)))

instance (k : ℕ) : Module ℚ (EvC K k) := inferInstanceAs (Module ℚ (HQ K (2 * k)))

instance : GradedMonoid.GOne (EvC K) := ⟨oneQ K⟩

instance : GradedMonoid.GMul (EvC K) :=
  ⟨fun {i j} a b => cupQ K (2 * i) (2 * j) (2 * (i + j)) (by ring) a b⟩

variable {K}

lemma cupQ_heq {p q N N' : ℕ} (hN : N = N') (h₁ : p + q = N) (h₂ : p + q = N')
    (α : HQ K p) (β : HQ K q) : HEq (cupQ K p q N h₁ α β) (cupQ K p q N' h₂ α β) := by
  subst hN; rfl

lemma gmul_def {i j : ℕ} (a : EvC K i) (b : EvC K j) :
    GradedMonoid.GMul.mul a b = cupQ K (2 * i) (2 * j) (2 * (i + j)) (by ring) a b := rfl

instance : GradedMonoid.GMonoid (EvC K) where
  one_mul a := by
    obtain ⟨i, x⟩ := a
    refine Sigma.ext (zero_add i) ?_
    change HEq (cupQ K (2 * 0) (2 * i) (2 * (0 + i)) _ (oneQ K) x) x
    exact (cupQ_heq (by ring) _ (zero_add (2 * i)) _ _).trans (heq_of_eq (cupQ_one_left K x))
  mul_one a := by
    obtain ⟨i, x⟩ := a
    refine Sigma.ext (add_zero i) ?_
    change HEq (cupQ K (2 * i) (2 * 0) (2 * (i + 0)) _ x (oneQ K)) x
    exact (cupQ_heq (by ring) _ (add_zero (2 * i)) _ _).trans (heq_of_eq (cupQ_one_right K x))
  mul_assoc a b c := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    obtain ⟨k, z⟩ := c
    refine Sigma.ext (add_assoc i j k) ?_
    change HEq (cupQ K (2 * (i + j)) (2 * k) (2 * (i + j + k)) _
        (cupQ K (2 * i) (2 * j) (2 * (i + j)) _ x y) z)
      (cupQ K (2 * i) (2 * (j + k)) (2 * (i + (j + k))) _ x
        (cupQ K (2 * j) (2 * k) (2 * (j + k)) _ y z))
    exact (cupQ_heq (by ring) _ (by ring) _ _).trans
      (heq_of_eq (cupQ_assoc K (by ring) (by ring) (by ring) (by ring) x y z))

instance : GradedMonoid.GCommMonoid (EvC K) where
  mul_comm a b := by
    obtain ⟨i, x⟩ := a
    obtain ⟨j, y⟩ := b
    refine Sigma.ext (add_comm i j) ?_
    change HEq (cupQ K (2 * i) (2 * j) (2 * (i + j)) _ x y)
      (cupQ K (2 * j) (2 * i) (2 * (j + i)) _ y x)
    refine (cupQ_heq (by ring) _ (by ring : 2 * i + 2 * j = 2 * (j + i)) _ _).trans (heq_of_eq ?_)
    rw [cupQ_comm K (p := 2 * i) (q := 2 * j) (n := 2 * (j + i)) (by ring) x y]
    rw [show ((-1 : ℤ) ^ (2 * i * (2 * j))) = 1 by
      rw [show 2 * i * (2 * j) = 2 * (2 * i * j) by ring, pow_mul]; simp, one_smul]

instance : DirectSum.GCommRing (EvC K) where
  mul_zero a := map_zero _
  zero_mul b := by rw [gmul_def, map_zero, LinearMap.zero_apply]
  mul_add a b c := map_add _ _ _
  add_mul a b c := by rw [gmul_def, map_add, LinearMap.add_apply]; rfl
  natCast n := (n : ℚ) • oneQ K
  natCast_zero := by simp
  natCast_succ n := by
    change ((n + 1 : ℕ) : ℚ) • oneQ K = (n : ℚ) • oneQ K + oneQ K
    rw [Nat.cast_succ, add_smul, one_smul]
  intCast z := (z : ℚ) • oneQ K
  intCast_ofNat n := by simp
  intCast_negSucc_ofNat n := by
    change ((Int.negSucc n : ℤ) : ℚ) • oneQ K = -(((n + 1 : ℕ) : ℚ) • oneQ K)
    rw [Int.cast_negSucc, neg_smul]

instance : DirectSum.GAlgebra ℚ (EvC K) where
  toFun := (LinearMap.toSpanSingleton ℚ (EvC K 0) (oneQ K)).toAddMonoidHom
  map_one := one_smul _ _
  map_mul r s := by
    refine Sigma.ext (add_zero 0).symm ?_
    change HEq ((r * s : ℚ) • oneQ K) (cupQ K (2 * 0) (2 * 0) (2 * (0 + 0)) _
      ((r : ℚ) • oneQ K) ((s : ℚ) • oneQ K))
    refine heq_of_eq ?_
    change ((r * s : ℚ) • oneQ K) = cupQ K 0 0 0 (by ring) ((r : ℚ) • oneQ K) ((s : ℚ) • oneQ K)
    rw [LinearMap.map_smul₂, map_smul, cupQ_one_left K (oneQ K), smul_smul]
  commutes r x := by
    obtain ⟨i, y⟩ := x
    refine Sigma.ext (add_comm 0 i) ?_
    change HEq (cupQ K (2 * 0) (2 * i) (2 * (0 + i)) _ ((r : ℚ) • oneQ K) y)
      (cupQ K (2 * i) (2 * 0) (2 * (i + 0)) _ y ((r : ℚ) • oneQ K))
    refine (cupQ_heq (by ring) _ (by ring : 2 * 0 + 2 * i = 2 * i) _ _).trans
      ((heq_of_eq ?_).trans (cupQ_heq (by ring) (by ring : 2 * i + 2 * 0 = 2 * i) _ _ _))
    rw [LinearMap.map_smul₂, map_smul]
    congr 1
    exact (cupQ_one_left K y).trans (cupQ_one_right K y).symm
  smul_def r x := by
    obtain ⟨i, y⟩ := x
    refine Sigma.ext (zero_add i).symm ?_
    change HEq (r • y) (cupQ K (2 * 0) (2 * i) (2 * (0 + i)) _ ((r : ℚ) • oneQ K) y)
    refine (heq_of_eq ?_).trans (cupQ_heq (by ring) (by ring : 2 * 0 + 2 * i = 2 * i) _ _ _)
    rw [LinearMap.map_smul₂, cupQ_one_left K y]

/-- The even rational cohomology ring `⨁ₖ H^{2k}(K; ℚ)`. -/
abbrev EvenCoh (K : SSet.{0}) := ⨁ k, EvC K k

/-- The class of a homogeneous element. -/
abbrev evOf (K : SSet.{0}) (k : ℕ) (a : HQ K (2 * k)) : EvenCoh K := DirectSum.of (EvC K) k a

lemma evOf_cupQ' {i j k : ℕ} (h : i + j = k) (h' : 2 * i + 2 * j = 2 * k) (a : HQ K (2 * i))
    (b : HQ K (2 * j)) :
    evOf K i a * evOf K j b = evOf K k (cupQ K (2 * i) (2 * j) (2 * k) h' a b) := by
  have e : evOf K i a * evOf K j b = DirectSum.of (EvC K) (i + j)
      (GradedMonoid.GMul.mul (A := EvC K) a b) := DirectSum.of_mul_of (A := EvC K) (i := i) (j := j) a b
  rw [e]
  refine DirectSum.of_eq_of_gradedMonoid_eq (Sigma.ext h ?_)
  exact cupQ_heq (by omega) _ _ a b

lemma evOf_cupPow (y : HQ K 2) (k : ℕ) : evOf K 1 y ^ k = evOf K k (cupPow K y k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', ih, evOf_cupQ' (i := 1) (j := k) (k := k + 1) (by ring) (by ring)]
    rfl

/-- Pull-back as a ring homomorphism of even cohomology rings. -/
def evMap {K L : SSet.{0}} (f : K ⟶ L) : EvenCoh L →+* EvenCoh K :=
  DirectSum.toSemiring (fun k => (DirectSum.of (EvC K) k).comp
      (HQmap f (2 * k)).hom.toAddMonoidHom)
    (by
      change DirectSum.of (EvC K) 0 (HQmap f 0 (oneQ L)) = 1
      rw [HQmap_oneQ]; rfl)
    (fun {i j} a b => by
      change DirectSum.of (EvC K) (i + j) (HQmap f _ (cupQ L _ _ _ _ a b)) =
        DirectSum.of (EvC K) i (HQmap f _ a) * DirectSum.of (EvC K) j (HQmap f _ b)
      rw [← cupQ_naturality]
      exact (DirectSum.of_mul_of _ _).symm)

lemma evMap_evOf {K L : SSet.{0}} (f : K ⟶ L) (k : ℕ) (a : HQ L (2 * k)) :
    evMap f (evOf L k a) = evOf K k (HQmap f (2 * k) a) :=
  DirectSum.toSemiring_of _ _ _ _ _

/-! ### The polynomial description of the torus bar -/

end StableAdams.ConnectiveComplexKTheory
