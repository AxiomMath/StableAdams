module

public import StableAdams.Algebra.Homology.BarComplex.AcyclicProduct
public import Mathlib.GroupTheory.Torsion
import Mathlib.Algebra.Order.Star.Int
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeProduct.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.Algebra.Homology.BarComplex.HomologyOfRationals
import StableAdams.Algebra.Homology.BarComplex.HomogeneousDirectedUnion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `K(A, 1)` of a uniquely `ℓ`-divisible group is acyclic in characteristic `ℓ`

Let `ℓ` be a prime and `R` a commutative ring with `ℓ = 0` in `R` in which every integer prime to `ℓ` is a unit
(e.g. `ZMod ℓ`). Let `A` be an abelian group on which multiplication by `ℓ` is bijective. Then
`H_{q+1}(HC R A) = 0` for every `q`, i.e. `H̃_*(K(A,1); R) = 0` (`hcAcyclic_of_bijective`).

* `isZero_homology_one_of_divisible`: `H_1 = A ⊗ R = 0` (Mathlib `H1AddEquivOfIsTrivial`);
* `divHull a = {x | ∃ N m, ℓ^N x = m a}` is the directed union of the infinite cyclic groups `ℤ · ℓ^{-N} a`, so is
  acyclic for `a` of infinite order (`hcAcyclic_divHull`, cf. `subsingleton_HC_homology_cyclic`);
* the torsion subgroup has `R`-invertible exponents (no `ℓ`-torsion), so is acyclic;
* a finitely generated subgroup `B ≅ ℤⁿ × T` maps into `A` through `∏ᵢ divHull aᵢ × torsion A`
  (`exists_acyclic_factor`), which is acyclic by the product lemma; every class of `HC R A` comes from such a
  `B` (directed unions).
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

open StableAdams.ArithmeticFractureSquare.HomogeneousBar StableAdams.ArithmeticFractureSquare.HomogeneousBarChains StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

variable {R : Type u} [CommRing R] {A : Type u} [AddCommGroup A]

/-- **`H_1(A; R) = A ⊗ R = 0`** for an `ℓ`-divisible `A` when `ℓ = 0` in `R`. -/
theorem isZero_homology_one_of_divisible (ℓ : ℕ) (hℓ : (ℓ : R) = 0) (hdiv : ∀ a : A, ∃ b, ℓ • b = a) :
    IsZero ((HC R A).homology 1) := by
  refine IsZero.of_iso ?_ (HomologicalComplex.homologyMapIso (inhomIso R A) 1)
  have hT : ∀ z : TensorProduct ℤ (Additive (Group.Abelianization (Multiplicative A))) R, z = 0 := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul x r =>
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (s := commutator (Multiplicative A)) (Additive.toMul x)
      obtain ⟨b, hb⟩ := hdiv (Multiplicative.toAdd g)
      have hx : x = ℓ • Additive.ofMul (Group.Abelianization.of (Multiplicative.ofAdd b)) := by
        rw [← ofMul_pow, ← map_pow, ← ofAdd_nsmul, hb, ofAdd_toAdd]
        have hg' : Group.Abelianization.of g = Additive.toMul x := hg
        rw [hg', ofMul_toMul]
      rw [hx, TensorProduct.smul_tmul, nsmul_eq_mul, hℓ, zero_mul, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  have : Subsingleton (TensorProduct ℤ (Additive (Group.Abelianization (Multiplicative A))) R) :=
    ⟨fun x y => by rw [hT x, hT y]⟩
  have h1 : Subsingleton ((groupHomology.inhomogeneousChains (trivRep R A)).homology 1) :=
    (groupHomology.H1AddEquivOfIsTrivial (trivRep R A)).toEquiv.subsingleton
  exact @ModuleCat.isZero_of_subsingleton _ _ _ h1

section Hull

variable (ℓ : ℕ)

/-- **The `ℓ`-divisible hull of `a`**: `{x | ∃ N m, ℓ^N • x = m • a}`. -/
def divHull (a : A) : AddSubgroup A where
  carrier := {x | ∃ N : ℕ, ∃ m : ℤ, ℓ ^ N • x = m • a}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨N, m, hx⟩ ⟨M, m', hy⟩
    refine ⟨N + M, ((ℓ ^ M : ℕ) : ℤ) * m + ((ℓ ^ N : ℕ) : ℤ) * m', ?_⟩
    have e1 : ℓ ^ (N + M) • x = (((ℓ ^ M : ℕ) : ℤ) * m) • a := by
      rw [pow_add, mul_comm, mul_smul, hx, mul_smul, natCast_zsmul, smul_comm]
    have e2 : ℓ ^ (N + M) • y = (((ℓ ^ N : ℕ) : ℤ) * m') • a := by
      rw [pow_add, mul_smul, hy, mul_smul, natCast_zsmul, smul_comm]
    rw [smul_add, e1, e2, add_smul]
  neg_mem' := by
    rintro x ⟨N, m, hx⟩
    exact ⟨N, -m, by rw [smul_neg, hx, neg_smul]⟩

variable {ℓ} (hb : Function.Bijective (fun x : A => ℓ • x))
include hb

/-- The `ℓ`-th roots `c N` with `ℓ^N • c N = a`. -/
def rootSeq (a : A) : ℕ → A
  | 0 => a
  | N + 1 => Function.surjInv hb.2 (rootSeq a N)

theorem rootSeq_succ (a : A) (N : ℕ) : ℓ • rootSeq hb a (N + 1) = rootSeq hb a N :=
  Function.surjInv_eq hb.2 _

theorem pow_smul_rootSeq (a : A) (N : ℕ) : ℓ ^ N • rootSeq hb a N = a := by
  induction N with
  | zero => simp [rootSeq]
  | succ N ih => rw [pow_succ, mul_smul, rootSeq_succ, ih]

theorem pow_smul_injective (N : ℕ) : Function.Injective (fun x : A => ℓ ^ N • x) := by
  induction N with
  | zero => intro x y h; simpa using h
  | succ N ih =>
    intro x y h
    simp only [pow_succ, mul_smul] at h
    exact hb.1 (ih h)

theorem rootSeq_mem (a : A) (N : ℕ) : rootSeq hb a N ∈ divHull ℓ a := ⟨N, 1, by rw [pow_smul_rootSeq, one_smul]⟩

/-- The stage `ℤ · ℓ^{-N} a` inside the hull. -/
def hullStage (a : A) (N : ℕ) : AddSubgroup (divHull ℓ a) :=
  AddSubgroup.zmultiples ⟨rootSeq hb a N, rootSeq_mem hb a N⟩

theorem hullStage_mono (a : A) {N M : ℕ} (h : N ≤ M) : hullStage hb a N ≤ hullStage hb a M := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [hullStage, AddSubgroup.zmultiples_le]
    refine ⟨(ℓ : ℤ), Subtype.ext ?_⟩
    change (ℓ : ℤ) • rootSeq hb a _ = rootSeq hb a _
    rw [natCast_zsmul, rootSeq_succ]

theorem mem_hullStage (a : A) (x : divHull ℓ a) : ∃ N, x ∈ hullStage hb a N := by
  obtain ⟨N, m, hx⟩ := x.2
  refine ⟨N, m, Subtype.ext ?_⟩
  change m • rootSeq hb a N = x.1
  apply pow_smul_injective hb N
  change ℓ ^ N • (m • rootSeq hb a N) = ℓ ^ N • x.1
  rw [hx, smul_comm, pow_smul_rootSeq]

theorem divHull_divisible (a : A) (x : divHull ℓ a) : ∃ y : divHull ℓ a, ℓ • y = x := by
  obtain ⟨N, m, hx⟩ := x.2
  refine ⟨⟨Function.surjInv hb.2 x.1, N + 1, m, ?_⟩, Subtype.ext (Function.surjInv_eq hb.2 _)⟩
  rw [pow_succ, mul_smul]
  change ℓ ^ N • (ℓ • Function.surjInv hb.2 x.1) = m • a
  rw [Function.surjInv_eq hb.2 _, hx]

theorem infinite_hullStage (a : A) (ha : addOrderOf a = 0) (N : ℕ) : Infinite (hullStage hb a N) := by
  have hc : addOrderOf (rootSeq hb a N) = 0 := by
    rw [addOrderOf_eq_zero_iff']
    intro k hk hkc
    have : k • a = 0 := by
      rw [← pow_smul_rootSeq hb a N, ← mul_smul, mul_comm, mul_smul, hkc, smul_zero]
    exact (addOrderOf_eq_zero_iff'.1 ha k hk) this
  refine Infinite.of_injective (fun n : ℕ => (⟨⟨(n : ℤ) • rootSeq hb a N,
    (divHull ℓ a).zsmul_mem (rootSeq_mem hb a N) _⟩, n, rfl⟩ : hullStage hb a N)) fun x y h => ?_
  have h' := congrArg (fun z : hullStage hb a N => ((z : divHull ℓ a) : A)) h
  simp only [natCast_zsmul] at h'
  exact (nsmul_inj_iff_of_addOrderOf_eq_zero hc).1 h'

variable (hℓ : (ℓ : R) = 0)
include hℓ

/-- **The `ℓ`-divisible hull of an element of infinite order is acyclic.** -/
theorem hcAcyclic_divHull (a : A) (ha : addOrderOf a = 0) : HCAcyclic R (divHull ℓ a) := by
  intro q
  rcases q with _ | q
  · exact isZero_homology_one_of_divisible ℓ hℓ (divHull_divisible hb a)
  · have key : ∀ z : (HC R (divHull ℓ a)).homology (q + 2), z = 0 := by
      intro z
      obtain ⟨N, h', rfl⟩ := homology_exists_stage R (S := hullStage hb a)
        (fun N M => ⟨max N M, hullStage_mono hb a (le_max_left N M), hullStage_mono hb a (le_max_right N M)⟩)
        (mem_hullStage hb a) (q + 2) z
      have := infinite_hullStage hb a ha N
      have hsub := subsingleton_HC_homology_cyclic R (C := hullStage hb a N)
        ⟨⟨rootSeq hb a N, rootSeq_mem hb a N⟩, AddSubgroup.mem_zmultiples _⟩ (fun x => by
          obtain ⟨m, hm⟩ := x.2
          exact ⟨m, Subtype.ext hm⟩) (q + 2) (by omega)
      rw [Subsingleton.elim h' 0, map_zero]
    have : Subsingleton ((HC R (divHull ℓ a)).homology (q + 2)) := ⟨fun x y => by rw [key x, key y]⟩
    exact ModuleCat.isZero_of_subsingleton _

end Hull

section Main

variable (ℓ : ℕ) [hp : Fact ℓ.Prime] (hℓ : (ℓ : R) = 0) (hunit : ∀ n : ℕ, ¬ ℓ ∣ n → IsUnit (n : R))
  (hb : Function.Bijective (fun x : A => ℓ • x))

include hb in
/-- Without `ℓ`-torsion, every finite order is prime to `ℓ`. -/
theorem not_dvd_addOrderOf (x : A) (hx : addOrderOf x ≠ 0) : ¬ ℓ ∣ addOrderOf x := by
  rintro ⟨k, hk⟩
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hx (by simpa using hk)
  have hkx : k • x = 0 := hb.1 (by
    change ℓ • k • x = ℓ • (0 : A)
    rw [← mul_smul, ← hk, addOrderOf_nsmul_eq_zero, smul_zero])
  have hle : addOrderOf x ≤ k := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (addOrderOf_dvd_of_nsmul_eq_zero hkx)
  have hl := hp.out.two_le
  rw [hk] at hle
  nlinarith [Nat.pos_of_ne_zero hk0]

include hunit hb in
/-- **The torsion subgroup is acyclic.** -/
theorem hcAcyclic_torsion : HCAcyclic R (AddCommGroup.torsion A) := by
  refine HCAcyclic.of_torsion _ fun x => ⟨addOrderOf x, addOrderOf_nsmul_eq_zero x, hunit _ ?_⟩
  have e : addOrderOf (x : A) = addOrderOf x :=
    addOrderOf_injective (AddCommGroup.torsion A).subtype Subtype.coe_injective x
  have hx : addOrderOf (x : A) ≠ 0 := ((AddCommGroup.mem_torsion _).1 x.2).addOrderOf_pos.ne'
  rw [← e]
  exact not_dvd_addOrderOf ℓ hb _ hx

include hℓ hunit hb in
/-- **A finitely generated subgroup maps into `A` through an acyclic group.** -/
theorem exists_acyclic_factor (B : AddSubgroup A) [AddGroup.FG B] :
    ∃ (G : Type u) (_ : AddCommGroup G), HCAcyclic R G ∧ ∃ (φ : B →+ G) (Φ : G →+ A), Φ.comp φ = B.subtype := by
  classical
  obtain ⟨n, ι, _, p, hpr, e, ⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod B
  let a : Fin n → A := fun i => (E.symm (Finsupp.single i 1, 0) : A)
  have ha : ∀ i, addOrderOf (a i) = 0 := fun i => by
    have hinj : Function.Injective (fun y => (E.symm y : A)) := Subtype.coe_injective.comp E.symm.injective
    rw [show addOrderOf (a i) = addOrderOf ((Finsupp.single i (1 : ℤ), (0 : DirectSum ι fun j => ZMod (p j ^ e j))))
      from addOrderOf_injective (B.subtype.comp E.symm.toAddMonoidHom) hinj _]
    rw [addOrderOf_eq_zero_iff']
    intro k hk h
    have := congrArg (fun z => z.1 i) h
    simp at this
    omega
  let N : ℕ := ∏ j, p j ^ e j
  have hN : 0 < N := Finset.prod_pos fun j _ => pow_pos (hpr j).pos _
  have hτ : ∀ τ : DirectSum ι (fun j => ZMod (p j ^ e j)), N • τ = 0 := fun τ => by
    ext j
    rw [DirectSum.smul_apply, DirectSum.zero_apply, nsmul_eq_mul]
    have : ((N : ℕ) : ZMod (p j ^ e j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    rw [this, zero_mul]
  have htor : ∀ τ, (E.symm (0, τ) : A) ∈ AddCommGroup.torsion A := fun τ => by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨N, hN, ?_⟩
    rw [← AddSubgroup.coe_nsmul, ← map_nsmul, Prod.smul_mk, smul_zero, hτ, ← Prod.zero_eq_mk, map_zero,
      AddSubgroup.coe_zero]
  let G := (∀ i : Fin n, divHull ℓ (a i)) × AddCommGroup.torsion A
  have hG : HCAcyclic R G := (HCAcyclic.pi n _ fun i => hcAcyclic_divHull hb hℓ (a i) (ha i)).prod
    (hcAcyclic_torsion ℓ hunit hb)
  let φ : B →+ G :=
    { toFun := fun b => (fun i => ⟨(E b).1 i • a i, 0, (E b).1 i, by simp⟩, ⟨E.symm (0, (E b).2), htor _⟩)
      map_zero' := by
        refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext ?_)
        · simp
        · simp
      map_add' := fun b b' => by
        refine Prod.ext (funext fun i => Subtype.ext ?_) (Subtype.ext ?_)
        · simp only [map_add, Prod.fst_add, Finsupp.add_apply, add_smul]
          rfl
        · rw [Prod.snd_add, AddSubgroup.coe_add]
          change (E.symm (0, (E (b + b')).2) : A) = (E.symm (0, (E b).2) : A) + (E.symm (0, (E b').2) : A)
          rw [← AddSubgroup.coe_add, ← map_add, Prod.mk_add_mk, add_zero, map_add, Prod.snd_add] }
  let Φ : G →+ A :=
    (∑ i : Fin n, ((divHull ℓ (a i)).subtype.comp (Pi.evalAddMonoidHom _ i)).comp (AddMonoidHom.fst _ _)) +
      (AddCommGroup.torsion A).subtype.comp (AddMonoidHom.snd _ _)
  refine ⟨G, inferInstance, hG, φ, Φ, ?_⟩
  have key : ∀ (c : Fin n →₀ ℤ) (τ : DirectSum ι fun j => ZMod (p j ^ e j)),
      (E.symm (c, τ) : A) = ∑ i, c i • a i + (E.symm (0, τ) : A) := by
    intro c τ
    have hdec : (c, τ) = (∑ i : Fin n, c i • (Finsupp.single i (1 : ℤ), (0 : DirectSum ι fun j => ZMod (p j ^ e j))))
        + (0, τ) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, add_zero]
        simp [Finsupp.univ_sum_single]
      · simp [Prod.snd_sum]
    rw [hdec, map_add, map_sum, AddSubgroup.coe_add]
    congr 1
    rw [AddSubgroup.val_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, AddSubgroup.coe_zsmul]
  ext b
  have hbA : (b : A) = ∑ i, (E b).1 i • a i + (E.symm (0, (E b).2) : A) := by
    rw [← key, Prod.mk.eta, E.symm_apply_apply]
  rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, hbA]
  simp [Φ, φ]
  rfl

include hℓ hunit hb in
/-- **`K(A, 1)` of a uniquely `ℓ`-divisible group is `R`-acyclic.** -/
theorem hcAcyclic_of_bijective : HCAcyclic R A := by
  classical
  intro q
  have hdir : Directed (· ≤ ·) (fun t : Finset A => AddSubgroup.closure (t : Set A)) := fun t t' =>
    ⟨t ∪ t', AddSubgroup.closure_mono (by simp), AddSubgroup.closure_mono (by simp)⟩
  have hcov : ∀ x : A, ∃ t : Finset A, x ∈ AddSubgroup.closure (t : Set A) := fun x =>
    ⟨{x}, AddSubgroup.subset_closure (by simp)⟩
  have key : ∀ z : (HC R A).homology (q + 1), z = 0 := by
    intro z
    obtain ⟨t, z', rfl⟩ := homology_exists_stage R hdir hcov (q + 1) z
    have : AddGroup.FG (AddSubgroup.closure (t : Set A)) := (AddGroup.fg_iff_addSubgroup_fg _).2 inferInstance
    obtain ⟨G, _, hG, φ, Φ, hφ⟩ := exists_acyclic_factor ℓ hℓ hunit hb (AddSubgroup.closure (t : Set A))
    have e : stage R (fun t : Finset A => AddSubgroup.closure (t : Set A)) t = HCMap R φ ≫ HCMap R Φ := by
      rw [← HCMap_comp, hφ]
    rw [e, HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply,
      (ModuleCat.isZero_iff_subsingleton.1 (hG q)).elim (HomologicalComplex.homologyMap (HCMap R φ) (q + 1) z') 0,
      map_zero]
  have : Subsingleton ((HC R A).homology (q + 1)) := ⟨fun x y => by rw [key x, key y]⟩
  exact ModuleCat.isZero_of_subsingleton _

end Main

end StableAdams.ArithmeticFractureSquare.SerreLocal
