module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.Wang.Basic
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Linter.Style

/-!
# The Wang differential `d^n : E²_{n,q} ⟶ E²_{0,q+n-1}`

Let `C` be a filtered couple whose `E²`-page is concentrated in the columns `0` and `n ≥ 2`
(`hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)`).  For `M + 1 = n + q` the connecting map
`E2conn n q M : E²_{n,q} ⟶ D n M` takes values in the image of `transPhiW n M : E²_{0,M} ⟶ D n M`,
which is injective; the differential is `wangθAt = transPhiW⁻¹ ∘ E2conn`.  We prove
`transPhiW ∘ wangθAt = E2conn`, `ker wangθAt = ker E2conn`, and
`range wangθAt = ker (edgeFib M)`.
-/

@[expose] public section

universe u

namespace StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre

open CategoryTheory Limits

variable {R : Type u} [Ring R]

namespace FilteredCouple

open ExactCouple

variable (C : FilteredCouple R)

/-! ### Descending to `D 1` -/

/-- In a couple whose `E²` is concentrated in the columns `0` and `n`, every element of
`H_M(F_b)` (`1 ≤ b < n ≤ M + 1`) has the same image in `H_M(F_n)` as an element of `H_M(F_1)`. -/
theorem exists_lift_to_one {n : ℕ} (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (M : ℕ)
    (hM : n ≤ M + 1) (b : ℕ) (hb : 1 ≤ b) (hbn : b < n) (x : C.D b M) :
    ∃ x' : C.D 1 M, C.tr (hb.trans hbn.le) M x' = C.tr hbn.le M x := by
  induction b, hb using Nat.le_induction with
  | base => exact ⟨x, rfl⟩
  | succ b hb ih =>
    obtain ⟨w, x', hx⟩ := C.exists_split_of_isZero_E2 (p := b) (s := M - b) (M := M) (N := M + 1)
      (by omega) (by omega) (hcol b _ (by omega) (by omega)) x
    obtain ⟨x'', hx''⟩ := ih (by omega) x'
    refine ⟨x'', ?_⟩
    rw [hx'']
    have h1 : C.tr hbn.le M (C.k (b + 1) (M + 1) M (by omega) w) = 0 := by
      have : C.tr hbn.le M (C.k (b + 1) (M + 1) M (by omega) w) =
          C.tr (by omega : b + 1 + 1 ≤ n) M
            (C.tr (Nat.le_succ (b + 1)) M (C.k (b + 1) (M + 1) M (by omega) w)) := by
        rw [C.tr_tr_apply]
      rw [this, C.tr_k, map_zero]
    conv_rhs => rw [hx]
    rw [map_add, h1, zero_add, C.tr_tr_apply]

/-- The connecting map of a cycle of `E¹_{n,q}` lies in the image of `H_M(F₁) → H_M(F_n)`
(where `M + 1 = n + q`), provided `E²` is concentrated in the columns `0` and `n ≥ 2`. -/
theorem exists_lift_of_cycle {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q M : ℕ) (hM : M + 1 = n + q)
    (z : ↥(LinearMap.ker (C.E2cx n q).g.hom)) :
    ∃ x : C.D 1 M, C.tr (by omega : 1 ≤ n) M x = C.k n (n + q) M hM z.1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain rfl : M = m + 1 + q := by omega
  have hz : C.j (m + 1) (m + 1 + q) (C.k (m + 2) (m + 2 + q) (m + 1 + q) hM z.1) = 0 := by
    have := z.2
    rw [LinearMap.mem_ker] at this
    exact this
  obtain ⟨y, hy⟩ := C.exact_j (m + 1) (m + 1 + q) _ hz
  obtain ⟨x, hx⟩ := C.exists_lift_to_one hcol (m + 1 + q) (by omega) (m + 1) (by omega) (by omega) y
  exact ⟨x, by rw [hx, ← hy]⟩

/-! ### The differential -/

/-- The connecting map takes values in the image of `transPhiW`. -/
theorem E2conn_mem_range_transPhiW {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q M : ℕ) (hM : M + 1 = n + q)
    (e : C.E2 n q) : C.E2conn n q M hM e ∈ LinearMap.range (C.transPhiW n M hn).hom := by
  obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx n q) e
  obtain ⟨x, hx⟩ := C.exists_lift_of_cycle hn hcol q M hM z
  obtain ⟨e', he'⟩ := C.exists_eq_transPhiW n M hn x
  exact ⟨e', he'.trans (hx.trans (C.E2conn_cycleClass n q M hM z).symm)⟩

/-- **The Wang differential** `d^n : E²_{n,q} ⟶ E²_{0,M}` (`M + 1 = n + q`), for a couple whose `E²`
is concentrated in the columns `0` and `n ≥ 2`: it is the unique map with
`transPhiW ∘ wangθAt = E2conn`, where `transPhiW : E²_{0,M} ⟶ H_M(F_n)` is injective. -/
noncomputable def wangθAt {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q M : ℕ) (hM : M + 1 = n + q) :
    C.E2 n q ⟶ C.E2 0 M :=
  ModuleCat.ofHom
    ((LinearEquiv.ofInjective (C.transPhiW n M hn).hom
      (C.transPhiW_injective n M hn
        (C.Kfib_pred_pred_eq_bot_of_col hn hcol M (by omega)))).symm.toLinearMap ∘ₗ
      (C.E2conn n q M hM).hom.codRestrict (LinearMap.range (C.transPhiW n M hn).hom)
        (fun e => C.E2conn_mem_range_transPhiW hn hcol q M hM e))

/-- Defining property of the Wang differential: `transPhiW ∘ wangθAt = E2conn`. -/
theorem transPhiW_wangθAt {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q M : ℕ) (hM : M + 1 = n + q)
    (e : C.E2 n q) :
    C.transPhiW n M hn (C.wangθAt hn hcol q M hM e) = C.E2conn n q M hM e := by
  have h := (LinearEquiv.ofInjective (C.transPhiW n M hn).hom
    (C.transPhiW_injective n M hn
      (C.Kfib_pred_pred_eq_bot_of_col hn hcol M (by omega)))).apply_symm_apply
    ⟨C.E2conn n q M hM e, C.E2conn_mem_range_transPhiW hn hcol q M hM e⟩
  exact congrArg Subtype.val h

/-- `transPhiW` is injective for a two-column couple. -/
theorem transPhiW_injective_of_col {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (M : ℕ) (hM : n ≤ M + 1) :
    Function.Injective (C.transPhiW n M hn).hom :=
  C.transPhiW_injective n M hn (C.Kfib_pred_pred_eq_bot_of_col hn hcol M hM)

/-- The kernel of the Wang differential is the kernel of the connecting map. -/
theorem ker_wangθAt {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q M : ℕ) (hM : M + 1 = n + q) :
    LinearMap.ker (C.wangθAt hn hcol q M hM).hom = LinearMap.ker (C.E2conn n q M hM).hom := by
  ext e
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro h
    have h' := C.transPhiW_wangθAt hn hcol q M hM e
    have h0 : C.wangθAt hn hcol q M hM e = 0 := h
    rw [h0, map_zero] at h'
    exact h'.symm
  · intro h
    apply C.transPhiW_injective_of_col hn hcol M (by omega)
    show C.transPhiW n M hn (C.wangθAt hn hcol q M hM e) = C.transPhiW n M hn 0
    rw [C.transPhiW_wangθAt hn hcol q M hM e, map_zero]
    exact h

/-- **Exactness at `E²_{0,M}`**: the image of the Wang differential is the kernel of the edge map
`E²_{0,M} ⟶ H_M`. -/
theorem range_wangθAt {n : ℕ} (hn : 2 ≤ n)
    (hcol : ∀ p q, p ≠ 0 → p ≠ n → IsZero (C.E2 p q)) (q M : ℕ) (hM : M + 1 = n + q) :
    LinearMap.range (C.wangθAt hn hcol q M hM).hom = LinearMap.ker (C.edgeFib M).hom := by
  rw [← C.Kfib_top M, C.Kfib_self_eq_Kfib_pred_of_col hn hcol M (by omega)]
  ext e
  rw [LinearMap.mem_range, C.mem_Kfib_pred_iff_transPhiW n M hn e]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨z, rfl⟩ := cycleClass_surjective (C.E2cx n q) x
    have h1 := C.transPhiW_wangθAt hn hcol q M hM (cycleClass (C.E2cx n q) z)
    have h2 := C.E2conn_cycleClass n q M hM z
    show C.tr (Nat.le_succ n) M
      (C.transPhiW n M hn (C.wangθAt hn hcol q M hM (cycleClass (C.E2cx n q) z))) = 0
    rw [h1, h2]
    exact C.tr_k n (n + q) M hM z.1
  · intro he
    obtain ⟨w, hw⟩ := C.exact_tr n (n + q) M hM (C.transPhiW n M hn e) he
    obtain ⟨x₁, hx₁⟩ := C.exists_transPhiW_eq n M hn e
    have hcyc : (C.E2cx n q).g w = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
      obtain rfl : M = m + 1 + q := by omega
      show C.d1 (m + 1) q w = 0
      rw [d1_apply]
      have hkw : C.k (m + 2) (m + 2 + q) (m + 1 + q) hM w =
          C.tr (by omega : 1 ≤ m + 2) (m + 1 + q) x₁ := by
        rw [hw, hx₁]
      rw [hkw, ← C.tr_tr_apply (show 1 ≤ m + 1 by omega) (Nat.le_succ (m + 1)) (m + 1 + q) x₁]
      exact C.j_tr (m + 1) (m + 1 + q) _
    refine ⟨cycleClass (C.E2cx n q) ⟨w, hcyc⟩, ?_⟩
    apply C.transPhiW_injective_of_col hn hcol M (by omega)
    have h1 := C.transPhiW_wangθAt hn hcol q M hM (cycleClass (C.E2cx n q) ⟨w, hcyc⟩)
    have h2 := C.E2conn_cycleClass n q M hM ⟨w, hcyc⟩
    show C.transPhiW n M hn (C.wangθAt hn hcol q M hM (cycleClass (C.E2cx n q) ⟨w, hcyc⟩)) =
      C.transPhiW n M hn e
    rw [h1, h2]
    exact hw

end FilteredCouple

end StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre
