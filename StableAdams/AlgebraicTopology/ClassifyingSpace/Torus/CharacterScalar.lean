module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.PowerMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.EvenRing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory

private theorem cupPow_scale (K : SSet.{0}) (c : ℚ) (x : HQ K 2) (k : ℕ) :
    cupPow K (c • x) k = c ^ k • cupPow K x k := by
  induction k with
  | zero => simp only [cupPow_zero, pow_zero, one_smul]
  | succ k ih =>
    rw [cupPow_succ, cupPow_succ, ih, LinearMap.map_smul₂, map_smul, smul_smul, pow_succ']

/-- Scaling each degree-two character scales every ordered monomial by its total weight.
The two pullbacks can have any common source. -/
theorem HQmap_charMono_of_characterScalar {K : SSet.{0}} (c : ℚ) (n : ℕ) :
    ∀ (f g : K ⟶ BT n), (∀ i, HQmap f 2 (yT n i) = c • HQmap g 2 (yT n i)) →
      ∀ (k : ℕ) (a : Fin n → ℕ) (ha : ∑ i, a i = k),
        HQmap f (2 * k) (charMono n k a ha) = c ^ k • HQmap g (2 * k) (charMono n k a ha) := by
  induction n with
  | zero =>
    intro f g h k a ha
    have hk : k = 0 := by simpa using ha.symm
    subst k
    change HQmap f 0 (oneQ (BT 0)) = c ^ 0 • HQmap g 0 (oneQ (BT 0))
    rw [HQmap_oneQ, HQmap_oneQ, pow_zero, one_smul]
  | succ n ih =>
    intro f g h k a ha
    let t := singBarMap (tailHom n) (continuous_tailHom n)
    have ht (i : Fin n) :
        HQmap (f ≫ t) 2 (yT n i) = c • HQmap (g ≫ t) 2 (yT n i) := by
      rw [HQmap_comp, HQmap_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      exact (yT_succ n i ▸ h i.succ)
    have hk : a 0 + (k - a 0) = k := Nat.add_sub_of_le (head_le ha)
    have tail := ih (f ≫ t) (g ≫ t) ht (k - a 0) (Fin.tail a) (sum_tail_eq ha)
    rw [HQmap_comp, HQmap_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at tail
    simp only [charMono, ← cupQ_naturality, HQmap_cupPow]
    rw [h 0, cupPow_scale, tail, LinearMap.map_smul₂, map_smul, smul_smul, ← pow_add, hk]

/-- The character equations determine the scalar action in the entire even cohomology group. -/
theorem HQmap_BT_of_characterScalar {K : SSet.{0}} {n : ℕ} (f g : K ⟶ BT n) (c : ℚ)
    (h : ∀ i, HQmap f 2 (yT n i) = c • HQmap g 2 (yT n i)) (k : ℕ)
    (x : HQ (BT n) (2 * k)) :
    HQmap f (2 * k) x = c ^ k • HQmap g (2 * k) x := by
  have eq : (HQmap f (2 * k)).hom = c ^ k • (HQmap g (2 * k)).hom := by
    apply (charMonoBasis n k).ext
    intro a
    rw [LinearMap.smul_apply, charMonoBasis_apply]
    exact HQmap_charMono_of_characterScalar c n f g h k a.1 (Finset.Nat.mem_antidiagonalTuple.1 a.2)
  exact DFunLike.congr_fun eq x

/-- The actual coordinatewise q-power map acts by q^k in rational degree 2k. -/
theorem HQmap_torusBarPower_even (n q k : ℕ) (x : HQ (BT n) (2 * k)) :
    HQmap (torusBarPower n q) (2 * k) x = (q : ℚ) ^ k • x := by
  have h (i : Fin n) :
      HQmap (torusBarPower n q) 2 (yT n i) = (q : ℚ) • HQmap (𝟙 (BT n)) 2 (yT n i) := by
    rw [HQmap_id]
    exact HQmap_torusBarPower_yT n q i
  simpa only [HQmap_id, ConcreteCategory.id_apply] using
    HQmap_BT_of_characterScalar (torusBarPower n q) (𝟙 (BT n)) (q : ℚ) h k x

/-- Over the rationals, scaling a pullback on cohomology is equivalent to scaling
the corresponding push-forward on homology. The pairing is the actual Kronecker pairing. -/
theorem HQmap_scalar_iff_HoMap_scalar {K L : SSet.{0}} (f g : K ⟶ L) (n : ℕ) (c : ℚ) :
    (∀ x : HQ L n, HQmap f n x = c • HQmap g n x) ↔
      ∀ z : HoQ K n, HoMap f n z = c • HoMap g n z := by
  constructor
  · intro h z
    by_contra hn
    obtain ⟨x, hx⟩ := exists_pairQ_eq_one (sub_ne_zero.mpr hn)
    have eq : pairQ x (HoMap f n z) = pairQ x (c • HoMap g n z) := by
      rw [pairQ_smul_right, pairQ_push, pairQ_push, h, pairQ_smul_left]
    have hsub : pairQ x (HoMap f n z - c • HoMap g n z) = 0 := by
      change (kronQ L n x).hom (HoMap f n z - c • HoMap g n z) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr eq
    exact one_ne_zero (hx.symm.trans hsub)
  · intro h x
    apply (kronQ K n).injective
    apply ConcreteCategory.hom_ext
    intro z
    change pairQ (HQmap f n x) z = pairQ (c • HQmap g n x) z
    rw [← pairQ_push, pairQ_smul_left, ← pairQ_push, h, pairQ_smul_right]

end StableAdams.ConnectiveComplexKTheory
