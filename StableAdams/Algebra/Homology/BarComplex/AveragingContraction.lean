module

public import StableAdams.Algebra.Homology.BarComplex.Homogeneous
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The averaging contraction of the homogeneous bar complex of a finite group

First paragraph of `proof-s-torsion-eilenberg-maclane-acyclicity`, finite stage. For a finite
abelian group `H` whose order is a unit in the commutative ring `R`, the operator
`h[g_0,…,g_q] = |H|⁻¹ ∑_{c ∈ H} [c, g_0, …, g_q]` on the homogeneous bar complex
`HC R H = R[H^{•+1}]_H` is well defined on translation orbits (`contr_gen`) and satisfies
`d h + h d = id` in positive degrees (`d_contr_add_contr_d`); hence `H_{q+1}(HC R H) = 0`.

Route deviation (recorded): the record averages over an auxiliary product `C = ∏ ℤ/s_i` surjecting
onto `H`; here the indexing group is `H` itself, whose order divides `|C|` and is therefore also a
unit (`STorsionEM.Union` supplies this divisibility). The formula and the cancellation are the
record's.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.STorsionEM

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.HomogeneousBarChains

set_option linter.unusedSectionVars false

variable (R : Type u) [CommRing R] (H : Type u) [AddCommGroup H] [Fintype H]

/-- The averaging operator `h[g_0,…,g_q] = u ∑_{c ∈ H} [c, g_0, …, g_q]` on basis orbits, using
the zero-first representative of each orbit. -/
noncomputable def contrF (v : R) (q : ℕ) :
    ((B H) _⦋q⦌ →₀ R) →ₗ[R] ((B H) _⦋q + 1⦌ →₀ R) :=
  Finsupp.lsum R fun z => v • ∑ g : H,
    Finsupp.lsingle (orb (Fin.cons g (rep z) : Fin (q + 2) → H))

/-- The averaging operator as a map of chain modules `HC_q → HC_{q+1}`. -/
noncomputable def contr (v : R) (q : ℕ) : (HC R H).X q →ₗ[R] (HC R H).X (q + 1) :=
  contrF R H v q

variable {R H}

lemma cons_translate {q : ℕ} (g a : H) (x : Fin (q + 1) → H) :
    (Fin.cons g (fun i => x i + a) : Fin (q + 2) → H) =
      fun i => (Fin.cons (g - a) x : Fin (q + 2) → H) i + a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- **The averaging operator on an arbitrary representative**: it does not depend on the chosen
tuple of the orbit. -/
theorem contrF_single (v : R) {q : ℕ} (x : Fin (q + 1) → H) (r : R) :
    contrF R H v q (Finsupp.single (orb x) r) =
      v • ∑ g : H, Finsupp.single (orb (Fin.cons g x : Fin (q + 2) → H)) r := by
  rw [contrF, Finsupp.lsum_single, LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  obtain ⟨a, ha⟩ := (quot_eq_iff (n := op ⦋q⦌) x (rep (orb x))).1 (orb_rep (orb x)).symm
  rw [ha]
  have h : ∀ g : H, Finsupp.lsingle (R := R)
      (orb (Fin.cons g (fun i => x i + a) : Fin (q + 2) → H)) r =
      Finsupp.single (orb (Fin.cons (g - a) x : Fin (q + 2) → H)) r := fun g => by
    rw [Finsupp.lsingle_apply, cons_translate]
    exact gen_translate R _ a r
  rw [Finset.sum_congr rfl fun g _ => h g]
  exact (Equiv.subRight a).sum_comp
    (fun g => Finsupp.single (orb (Fin.cons g x : Fin (q + 2) → H)) r)

theorem contr_gen (v : R) {q : ℕ} (x : Fin (q + 1) → H) (r : R) :
    contr R H v q (gen R x r) = v • ∑ g : H, gen R (Fin.cons g x : Fin (q + 2) → H) r :=
  contrF_single v x r

lemma cons_comp_succAbove_zero {q : ℕ} (g : H) (x : Fin (q + 2) → H) :
    (Fin.cons g x : Fin (q + 3) → H) ∘ (0 : Fin (q + 3)).succAbove = x := by
  funext i
  simp

lemma cons_comp_succAbove_succ {q : ℕ} (g : H) (x : Fin (q + 2) → H) (j : Fin (q + 2)) :
    (Fin.cons g x : Fin (q + 3) → H) ∘ j.succ.succAbove =
      (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp
  · simp [Fin.succ_succAbove_succ]

/-- The differential of an averaged chain. -/
theorem d_contr_gen (v : R) {q : ℕ} (x : Fin (q + 2) → H) (r : R) :
    (HC R H).d (q + 2) (q + 1) (contr R H v (q + 1) (gen R x r)) =
      v • ((Fintype.card H) • gen R x r + ∑ j : Fin (q + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
        ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r) := by
  have h1 : contr R H v (q + 1) (gen R x r) =
      v • ∑ g : H, gen R (Fin.cons g x : Fin (q + 3) → H) r := contr_gen v x r
  rw [h1, map_smul, map_sum]
  congr 1
  have h2 : ∀ g : H, (HC R H).d (q + 2) (q + 1) (gen R (Fin.cons g x : Fin (q + 3) → H) r) =
      gen R x r + ∑ j : Fin (q + 2), (-1 : ℤ) ^ ((j : ℕ) + 1) •
        gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r := fun g => by
    rw [HC_d_gen, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
    rw [cons_comp_succAbove_zero]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cons_comp_succAbove_succ]
  rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Finset.sum_comm]
  simp only [Finset.smul_sum]

/-- **The contracting homotopy**: `d h + h d = id` in positive degrees, when `v |H| = 1`. -/
theorem d_contr_add_contr_d (v : R) (hv : v * (Fintype.card H : R) = 1) {q : ℕ}
    (x : Fin (q + 2) → H) (r : R) :
    (HC R H).d (q + 2) (q + 1) (contr R H v (q + 1) (gen R x r)) +
      contr R H v q ((HC R H).d (q + 1) q (gen R x r)) = gen R x r := by
  rw [d_contr_gen]
  have h3 : contr R H v q ((HC R H).d (q + 1) q (gen R x r)) =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        (v • ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r) := by
    rw [HC_d_gen, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul]
    exact congrArg _ (contr_gen v (x ∘ j.succAbove) r)
  rw [h3, smul_add, add_assoc, Finset.smul_sum, ← Finset.sum_add_distrib]
  have h4 : ∀ j : Fin (q + 2),
      v • ((-1 : ℤ) ^ ((j : ℕ) + 1) •
        ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r) +
      (-1 : ℤ) ^ (j : ℕ) • (v • ∑ g : H, gen R (Fin.cons g (x ∘ j.succAbove) : Fin (q + 2) → H) r)
        = 0 := fun j => by
    rw [pow_succ, mul_neg_one, neg_smul, smul_neg, smul_comm, neg_add_cancel]
  rw [Finset.sum_congr rfl fun j _ => h4 j, Finset.sum_const_zero, add_zero,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, hv, one_smul]

/-- The homotopy identity on every chain of positive degree. -/
theorem d_contr_add_contr_d_apply (v : R) (hv : v * (Fintype.card H : R) = 1) {q : ℕ}
    (y : (HC R H).X (q + 1)) :
    (HC R H).d (q + 2) (q + 1) (contr R H v (q + 1) y) +
      contr R H v q ((HC R H).d (q + 1) q y) = y := by
  have h : ((HC R H).d (q + 2) (q + 1)).hom ∘ₗ contr R H v (q + 1) +
      contr R H v q ∘ₗ ((HC R H).d (q + 1) q).hom = LinearMap.id := by
    refine Finsupp.lhom_ext fun z r => ?_
    obtain ⟨x, rfl⟩ := quot_surjective _ z
    exact d_contr_add_contr_d v hv x r
  exact congrArg (fun φ => φ y) h

/-- **Positive-degree homology of the homogeneous bar complex of a finite group of invertible
order vanishes**: `H_{q+1}(HC R H) = 0` whenever `|H|` is a unit in `R`. -/
theorem isZero_homology_succ_of_isUnit_card (hH : IsUnit (Fintype.card H : R)) (q : ℕ) :
    IsZero ((HC R H).homology (q + 1)) := by
  obtain ⟨v, hv⟩ := hH.exists_left_inv
  refine (HomologicalComplex.exactAt_iff_isZero_homology _ _).mp ?_
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro y hy
  refine ⟨contr R H v (q + 1) y, ?_⟩
  have h := d_contr_add_contr_d_apply v hv y
  change (HC R H).d (q + 1) q y = 0 at hy
  rw [hy, map_zero, add_zero] at h
  exact h

end StableAdams.ArithmeticFractureSquare.STorsionEM
