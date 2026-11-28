module

public import StableAdams.Algebra.Homology.ConcentratedHomology
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The upper truncation `τ_{≤ m}` of a chain complex of modules

For a chain complex `C` of `S`-modules (`S` any commutative ring) and `m : ℕ`:

* `tq C m`: the quotient complex `C_0 ← ⋯ ← C_{m-1} ← C_m / B_m ← 0 ← ⋯`;
* `tqπ C m : C ⟶ tq C m`, the quotient map;
* **`isIso_homologyMap_tqπ`**: `tqπ` is an isomorphism on `H_k` for `k ≤ m`;
* `subsingleton_homology_tq`: `H_k(tq C m) = 0` for `k > m`.
-/

open CategoryTheory Limits

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.EMC

variable {S : Type u} [CommRing S] (C : ChainComplex (ModuleCat.{u} S) ℕ) (m : ℕ)

/-- The submodule divided out in degree `k`. -/
def tQ (k : ℕ) : Submodule S (C.X k) :=
  if k < m then ⊥ else if k = m then LinearMap.range (C.d (k + 1) k).hom else ⊤

lemma mem_tQ_lt {k : ℕ} (hk : k < m) (x : C.X k) : x ∈ tQ C m k ↔ x = 0 := by
  simp [tQ, hk]

lemma mem_tQ_self (x : C.X m) : x ∈ tQ C m m ↔ x ∈ LinearMap.range (C.d (m + 1) m).hom := by
  simp [tQ]

lemma mem_tQ_gt {k : ℕ} (hk : m < k) (x : C.X k) : x ∈ tQ C m k := by
  simp [tQ, not_lt.2 hk.le, hk.ne']

lemma d_mem_tQ (i j : ℕ) (x : C.X i) (hx : x ∈ tQ C m i) : (C.d i j).hom x ∈ tQ C m j := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · obtain rfl : i = j + 1 := hij.symm
    rcases lt_trichotomy (j + 1) m with h | h | h
    · rw [(mem_tQ_lt C m h x).1 hx, map_zero]
      exact zero_mem _
    · subst h
      rw [mem_tQ_lt C (j + 1) (Nat.lt_succ_self j)]
      obtain ⟨y, rfl⟩ := (mem_tQ_self C (j + 1) x).1 hx
      have := congrArg (fun φ => ModuleCat.Hom.hom φ y) (C.d_comp_d (j + 1 + 1) (j + 1) j)
      simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
        LinearMap.zero_apply] at this
      exact this
    · rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
      · exact mem_tQ_gt C m h' _
      · subst h'
        exact (mem_tQ_self C m _).2 ⟨x, rfl⟩
  · rw [C.shape i j hij, ModuleCat.hom_zero, LinearMap.zero_apply]
    exact zero_mem _

/-- **The upper truncation** `C_0 ← ⋯ ← C_m / B_m ← 0`. -/
def tq : ChainComplex (ModuleCat.{u} S) ℕ where
  X k := ModuleCat.of S (C.X k ⧸ tQ C m k)
  d i j := ModuleCat.ofHom (Submodule.mapQ _ _ (C.d i j).hom fun x hx => d_mem_tQ C m i j x hx)
  shape i j h := by
    ext y
    change Submodule.Quotient.mk ((C.d i j).hom y) = 0
    rw [C.shape i j h, ModuleCat.hom_zero, LinearMap.zero_apply, Submodule.Quotient.mk_zero]
  d_comp_d' i j k _ _ := by
    ext y
    change Submodule.Quotient.mk ((C.d j k).hom ((C.d i j).hom y)) = 0
    have := congrArg (fun φ => ModuleCat.Hom.hom φ y) (C.d_comp_d i j k)
    simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at this
    rw [this, Submodule.Quotient.mk_zero]

/-- The quotient map `C ⟶ τ_{≤ m} C`. -/
def tqπ : C ⟶ tq C m where
  f k := ModuleCat.ofHom (tQ C m k).mkQ
  comm' i j _ := by
    ext x
    rfl

lemma tq_d_mk (i j : ℕ) (x : C.X i) :
    ((tq C m).d i j).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk ((C.d i j).hom x) := rfl

variable {C m}

lemma d_eq_zero_of_mem_tQ {k : ℕ} (hk : k ≤ m) (z : C.X k)
    (h : (C.d k (k - 1)).hom z ∈ tQ C m (k - 1)) : (C.d k (k - 1)).hom z = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hpos
  · rw [C.shape 0 (0 - 1) (by simp), ModuleCat.hom_zero, LinearMap.zero_apply]
  · exact (mem_tQ_lt C m (by omega) _).1 h

/-- **`tqπ` is bijective on concrete `H_k` for `k ≤ m`.** -/
theorem bijective_Hmapc_tqπ {k : ℕ} (hk : k ≤ m) : Function.Bijective (Hmapc (tqπ C m) k) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Hmapc_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨w, hw⟩ := hx
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    rw [Submodule.Quotient.mk_eq_zero]
    change Submodule.Quotient.mk ((C.d (k + 1) k).hom w) = Submodule.Quotient.mk z.1 at hw
    rw [Submodule.Quotient.eq] at hw
    rcases hk.lt_or_eq with h | rfl
    · exact ⟨w, sub_eq_zero.1 ((mem_tQ_lt C m h _).1 hw)⟩
    · obtain ⟨v, hv⟩ := (mem_tQ_self C k _).1 hw
      refine ⟨w - v, ?_⟩
      change (C.d (k + 1) k).hom (w - v) = z.1
      rw [map_sub, hv, sub_sub_cancel]
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨z₀, hz₀⟩ := Submodule.Quotient.mk_surjective _ w.1
    have hd : (C.d k (k - 1)).hom z₀ = 0 := by
      refine d_eq_zero_of_mem_tQ hk z₀ ?_
      have h1 : ((tq C m).d k (k - 1)).hom w.1 = 0 := w.2
      rw [← hz₀, tq_d_mk] at h1
      exact (Submodule.Quotient.mk_eq_zero _).1 h1
    refine ⟨Submodule.Quotient.mk ⟨z₀, hd⟩, ?_⟩
    rw [Hmapc_mk]
    congr 1
    exact Subtype.ext hz₀

variable (C m) in
/-- **`tqπ` is an isomorphism on `H_k` for `k ≤ m`.** -/
theorem isIso_homologyMap_tqπ {k : ℕ} (hk : k ≤ m) :
    IsIso (HomologicalComplex.homologyMap (tqπ C m) k) :=
  (isIso_homologyMap_iff _ k).2 (bijective_Hmapc_tqπ hk)

variable (C m) in
/-- **`H_k(τ_{≤ m} C) = 0` for `k > m`.** -/
theorem subsingleton_homology_tq {k : ℕ} (hk : m < k) : Subsingleton ((tq C m).homology k) := by
  refine (subsingleton_homology_iff _ k).2 (subsingleton_HcR_of_X ⟨fun a b => ?_⟩)
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  exact (Submodule.Quotient.eq _).2 (mem_tQ_gt C m hk _)

end StableAdams.ArithmeticFractureSquare.ModP.EMC
