module

public import StableAdams.Algebra.Homology.EilenbergZilber.AcyclicModels
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.EilenbergZilber.AlternatingDoubleSum

@[expose] public section

/-!
# The natural homotopy `∇ ∘ AW ≃ id` on diagonal chains

* `eta n ∈ CD (M n n) (n + 1)`: the model chains of the homotopy;
* **`homotopy_zero`**: `dD (η₀ c) = c - ∇ (AW c)` on `0`-chains;
* **`homotopy_succ`**: `dD (η_{n+1} c) + η_n (dD c) = c - ∇ (AW c)` on `(n + 1)`-chains.

The model chains are boundary preimages on the contractible diagonal chains of `M n n`. The cycle
condition at each stage is the homotopy identity of the previous stage.
-/

noncomputable section

open Classical

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

variable {S : Bis}

/-- `∇ ∘ AW` of the universal cell, evaluated at a cell. -/
lemma ev_nablaAW_univ (n : ℕ) (s : cell S n n) :
    ev s n (nabla (zz n) (M n n) (aw (ww n) (M n n) (single (univ n n) 1))) =
      nabla (zz n) S (aw (ww n) S (single s 1)) := by
  rw [← nabla_CTmap_chi, aw_single, aw_single, chi_univ_eq, CTmap_id, one_smul, one_smul]

/-- The universal right-hand side of the homotopy equation in degree `n + 1`. -/
def etaR (n : ℕ) (e : CD (M n n) (n + 1)) : CD (M (n + 1) (n + 1)) (n + 1) :=
  single (univ (n + 1) (n + 1)) 1 -
    nabla (zz (n + 1)) _ (aw (ww (n + 1)) _ (single (univ (n + 1) (n + 1)) 1)) -
      etaOp e _ (dD _ n (single (univ (n + 1) (n + 1)) 1))

/-- The model chains of the homotopy. -/
def eta : (n : ℕ) → CD (M n n) (n + 1)
  | 0 =>
      if hex : ∃ y : CD (M 0 0) 1,
          dD _ 0 y = single (univ 0 0) 1 - nabla (zz 0) _ (aw (ww 0) _ (single (univ 0 0) 1))
      then hex.choose else 0
  | n + 1 =>
      if hex : ∃ y : CD (M (n + 1) (n + 1)) (n + 2), dD _ (n + 1) y = etaR n (eta n)
      then hex.choose else 0

theorem eta_spec_zero :
    dD _ 0 (eta 0) = single (univ 0 0) 1 - nabla (zz 0) _ (aw (ww 0) _ (single (univ 0 0) 1)) := by
  have hex : ∃ y : CD (M 0 0) 1,
      dD _ 0 y = single (univ 0 0) 1 - nabla (zz 0) _ (aw (ww 0) _ (single (univ 0 0) 1)) := by
    refine exists_dD_eq_of_aug _ ?_
    rw [map_sub, nabla_zero_aug, aw_zero_aug, sub_self]
  have e : eta 0 = hex.choose := dite_eq_left hex
  rw [e]
  exact hex.choose_spec

/-- **The homotopy in degree `0`.** -/
theorem homotopy_zero (c : CD S 0) :
    dD S 0 (etaOp (eta 0) S c) = c - nabla (zz 0) S (aw (ww 0) S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]; abel
  | single s z =>
    rw [show single s z = z • single s 1 from (smul_single_one _ _).symm, map_zsmul, map_zsmul,
      map_zsmul, map_zsmul, ← smul_sub]
    congr 1
    rw [etaOp_single, one_smul, ← ev_dD, eta_spec_zero, map_sub, ev_univ, ev_nablaAW_univ]

lemma homotopy_succ_of_spec (n : ℕ) (hs : dD _ (n + 1) (eta (n + 1)) = etaR n (eta n))
    (c : CD S (n + 1)) :
    dD S (n + 1) (etaOp (eta (n + 1)) S c) + etaOp (eta n) S (dD S n c) =
      c - nabla (zz (n + 1)) S (aw (ww (n + 1)) S c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    rw [map_add, map_add, map_add, map_add, add_add_add_comm, hc, hc', map_add, map_add]; abel
  | single s z =>
    rw [show single s z = z • single s 1 from (smul_single_one _ _).symm, map_zsmul, map_zsmul,
      map_zsmul, map_zsmul, map_zsmul, map_zsmul, ← smul_add, ← smul_sub]
    congr 1
    rw [etaOp_single, one_smul, ← ev_dD, hs, etaR, map_sub, map_sub, ev_univ, ev_nablaAW_univ,
      etaOp_dD_single (S := S) (eta n) s]
    abel

/-- The cycle condition for the model chains in degree `n + 1`. -/
lemma etaR_cycle (n : ℕ)
    (hprev : ∀ y : CD (M (n + 1) (n + 1)) (n + 1),
      dD _ n (etaOp (eta n) _ (dD _ n y)) =
        dD _ n y - nabla (zz n) _ (aw (ww n) _ (dD _ n y))) :
    dD _ n (etaR n (eta n)) = 0 := by
  rw [etaR, map_sub, map_sub, nabla_chain, aw_chain, hprev]
  abel

lemma eta_spec_succ_of (n : ℕ)
    (hprev : ∀ y : CD (M (n + 1) (n + 1)) (n + 1),
      dD _ n (etaOp (eta n) _ (dD _ n y)) =
        dD _ n y - nabla (zz n) _ (aw (ww n) _ (dD _ n y))) :
    dD _ (n + 1) (eta (n + 1)) = etaR n (eta n) := by
  have hex : ∃ y : CD (M (n + 1) (n + 1)) (n + 2), dD _ (n + 1) y = etaR n (eta n) :=
    exists_dD_eq _ (etaR_cycle n hprev)
  have e : eta (n + 1) = hex.choose := dite_eq_left hex
  rw [e]
  exact hex.choose_spec

/-- **The homotopy in positive degrees**: `dD (η_{n+1} c) + η_n (dD c) = c - ∇ (AW c)`. -/
theorem homotopy_succ : ∀ (n : ℕ) {S : Bis} (c : CD S (n + 1)),
    dD S (n + 1) (etaOp (eta (n + 1)) S c) + etaOp (eta n) S (dD S n c) =
      c - nabla (zz (n + 1)) S (aw (ww (n + 1)) S c)
  | 0, _, c => homotopy_succ_of_spec 0 (eta_spec_succ_of 0 fun _ => homotopy_zero _) c
  | k + 1, _, c => homotopy_succ_of_spec (k + 1) (eta_spec_succ_of (k + 1) fun y => by
      have h := homotopy_succ k (dD _ (k + 1) y)
      rwa [dD_dD, map_zero, add_zero] at h) c

end Diag

end StableAdams.EtaleHomotopyType
