module

public import StableAdams.Algebra.Homology.EilenbergZilber.UniversalElement
public import StableAdams.Algebra.Homology.EilenbergZilber.ModelContraction
import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Lemma
import StableAdams.Algebra.Homology.EilenbergZilber.AlternatingDoubleSum

@[expose] public section

/-!
# The Eilenberg–Zilber retract by acyclic models

For bisimplicial sets, the diagonal chains `CD S` are a natural retract, up to natural chain
homotopy, of the total chains `CT S`.

* `zz n p q ∈ CD (M p q) n`, and `∇ = nabla (zz n)`: **`nabla_chain`**, a natural chain map
  `CT S ⟶ CD S` preserving augmentations (`nabla_zero_aug`). It is constructed from the
  contractibility of `CD (M p q)` (`exists_dD_eq`).
* `ww n ∈ CT (M n n) n`, and `AW = aw (ww n)`: **`aw_chain`**, a natural chain map `CD S ⟶ CT S`
  preserving augmentations (`aw_zero_aug`). It is constructed from the contractibility of
  `CT (M n n)` (`exists_dT_eq`).
* `eta n ∈ CD (M n n) (n + 1)`: **`homotopy_zero`**, **`homotopy_succ`**, a natural chain homotopy
  `∇ ∘ AW ≃ id` on `CD S`.

Every construction is by recursion on the degree, choosing a boundary preimage on the models. The
specifications are proved by simultaneous induction (the method of acyclic models).
-/

noncomputable section

open Classical

open CategoryTheory Opposite Simplicial SimplexCategory Finsupp

namespace StableAdams.EtaleHomotopyType

namespace Diag

variable {S : Bis}

lemma chi_univ_eq (p q : ℕ) : chi (M p q) (univ p q) = 𝟙 _ := by
  ext m m' x <;> simp [chi, act_M, univ]

lemma CTmap_id (n : ℕ) (c : CT S n) : CTmap (𝟙 S) n c = c := by
  simp only [CTmap, mapDomain.addMonoidHom_apply]
  exact mapDomain_id

/-! ### The shuffle-type map `∇` -/

/-- The model chains of `∇`. -/
def zz : (n : ℕ) → (∀ p q, p + q = n → CD (M p q) n)
  | 0 => fun p q _ => single (vtx p q) 1
  | n + 1 => fun p q h =>
      if hex : ∃ y : CD (M p q) (n + 1),
          dD _ n y = nabla (zz n) (M p q) (dTgen n p q h (univ p q))
      then hex.choose else 0

/-- **`∇` preserves augmentations.** -/
lemma nabla_zero_aug (c : CT S 0) : aug S (nabla (zz 0) S c) = augT S c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change aug S (nabla (zz 0) S (single (mkT p q h s) z)) = augT S (single (mkT p q h s) z)
    have hp : p = 0 := by simp at h; omega
    have hq : q = 0 := by simp at h; omega
    subst hp hq
    rw [nabla_mkT, map_zsmul, augT_mkT]
    simp [zz, ev_single, aug_single]

lemma nabla_chain_of_spec (n : ℕ)
    (hs : ∀ p q (h : p + q = n + 1),
      dD _ n (zz (n + 1) p q h) = nabla (zz n) (M p q) (dTgen n p q h (univ p q)))
    (c : CT S (n + 1)) : dD S n (nabla (zz (n + 1)) S c) = nabla (zz n) S (dT S n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single g z =>
    obtain ⟨⟨⟨p, q⟩, h⟩, s⟩ := g
    change dD S n (nabla (zz (n + 1)) S (single (mkT p q h s) z)) =
      nabla (zz n) S (dT S n (single (mkT p q h s) z))
    rw [nabla_mkT, map_zsmul, ← ev_dD, hs, dT_mkT, map_zsmul, nabla_dTgen (S := S) (zz n) h s]

/-- The specification of the model chains of `∇`. -/
theorem zz_spec : ∀ (n p q : ℕ) (h : p + q = n + 1),
    dD _ n (zz (n + 1) p q h) = nabla (zz n) (M p q) (dTgen n p q h (univ p q))
  | 0, p, q, h => by
    have hex : ∃ y : CD (M p q) 1, dD _ 0 y = nabla (zz 0) (M p q) (dTgen 0 p q h (univ p q)) := by
      refine exists_dD_eq_of_aug _ ?_
      rw [nabla_zero_aug, ← one_smul ℤ (dTgen 0 p q h (univ p q)), ← dT_mkT, augT_dT]
    have e : zz (0 + 1) p q h = hex.choose := dite_eq_left hex
    rw [e]
    exact hex.choose_spec
  | m + 1, p, q, h => by
    have hex : ∃ y : CD (M p q) (m + 2),
        dD _ (m + 1) y = nabla (zz (m + 1)) (M p q) (dTgen (m + 1) p q h (univ p q)) := by
      refine exists_dD_eq _ ?_
      rw [nabla_chain_of_spec m (zz_spec m), ← one_smul ℤ (dTgen (m + 1) p q h (univ p q)),
        ← dT_mkT, dT_dT, map_zero]
    have e : zz (m + 1 + 1) p q h = hex.choose := dite_eq_left hex
    rw [e]
    exact hex.choose_spec

/-- **`∇` is a natural chain map.** -/
theorem nabla_chain (n : ℕ) (c : CT S (n + 1)) :
    dD S n (nabla (zz (n + 1)) S c) = nabla (zz n) S (dT S n c) :=
  nabla_chain_of_spec n (zz_spec n) c

/-! ### The Alexander–Whitney-type map -/

/-- The model chains of `AW`. -/
def ww : (n : ℕ) → CT (M n n) n
  | 0 => single (mkT 0 0 rfl (univ 0 0)) 1
  | n + 1 =>
      if hex : ∃ y : CT (M (n + 1) (n + 1)) (n + 1),
          dT _ n y = aw (ww n) _ (dD _ n (single (univ (n + 1) (n + 1)) 1))
      then hex.choose else 0

/-- **`AW` preserves augmentations.** -/
lemma aw_zero_aug (c : CD S 0) : augT S (aw (ww 0) S c) = aug S c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add]
  | single s z =>
    rw [aw_single, map_zsmul, aug_single]
    simp [ww, CTmap_mkT, augT_mkT]

lemma aw_chain_of_spec (n : ℕ)
    (hs : dT _ n (ww (n + 1)) = aw (ww n) _ (dD _ n (single (univ (n + 1) (n + 1)) 1)))
    (c : CD S (n + 1)) : dT S n (aw (ww (n + 1)) S c) = aw (ww n) S (dD S n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [map_add, map_add, hc, hc', map_add, map_add]
  | single s z =>
    rw [aw_single, map_zsmul, ← CTmap_dT, hs, ← aw_dD_single,
      show single s z = z • single s 1 from (smul_single_one _ _).symm, map_zsmul, map_zsmul]

/-- The specification of the model chains of `AW`. -/
theorem ww_spec : ∀ n : ℕ,
    dT _ n (ww (n + 1)) = aw (ww n) _ (dD _ n (single (univ (n + 1) (n + 1)) 1))
  | 0 => by
    have hex : ∃ y : CT (M 1 1) 1, dT _ 0 y = aw (ww 0) _ (dD _ 0 (single (univ 1 1) 1)) := by
      refine exists_dT_eq_of_aug _ ?_
      rw [aw_zero_aug, aug_dD]
    have e : ww (0 + 1) = hex.choose := dite_eq_left hex
    rw [e]
    exact hex.choose_spec
  | m + 1 => by
    have hex : ∃ y : CT (M (m + 2) (m + 2)) (m + 2),
        dT _ (m + 1) y = aw (ww (m + 1)) _ (dD _ (m + 1) (single (univ (m + 2) (m + 2)) 1)) := by
      refine exists_dT_eq _ ?_
      rw [aw_chain_of_spec m (ww_spec m), dD_dD, map_zero]
    have e : ww (m + 1 + 1) = hex.choose := dite_eq_left hex
    rw [e]
    exact hex.choose_spec

/-- **`AW` is a natural chain map.** -/
theorem aw_chain (n : ℕ) (c : CD S (n + 1)) :
    dT S n (aw (ww (n + 1)) S c) = aw (ww n) S (dD S n c) :=
  aw_chain_of_spec n (ww_spec n) c

end Diag

end StableAdams.EtaleHomotopyType
