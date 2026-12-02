module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.CoordinatePermutation
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.SwapCoordinates
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every block relabelling of the actual iterated `𝒟` tensor

* `liftPerm`: a permutation of the tail blocks, extended by fixing the first block;
* **`cP_lift`**: its coordinate permutation is the block sum of the identity and the tail's coordinate permutation;
* `heq_tXR2`: heterogeneous congruence of the realized tensor in its second factor;
* **`relD_lift`**: `RelD` lifts from the tail (`tXR_act`, `actR_one`, `glPtMulEquiv_tGAn`);
* `tensN_heq_of_funext`, `swE_eq`, **`cP_swap01`**, **`relD_swap01`**: `RelD` for the exchange of the first two blocks
  (`tensN_swap01`, `concatIdx_val`, `swPerm_val`);
* **`relD_adj`**: `RelD` for every adjacent transposition;
* **`relD_all`**: `RelD` for every block permutation (Mathlib `Equiv.Perm.mclosure_swap_castSucc_succ`, with `relD_one`, `relD_mul`) — the realized symmetric-monoidal coherence of the actual iterated tensor.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval
  Matrix

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n : ℕ}

/-- A tail permutation extended by fixing the first block. -/
def liftPerm (ρ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n + 2)) where
  toFun := Fin.cases 0 fun c => (ρ c).succ
  invFun := Fin.cases 0 fun c => (ρ.symm c).succ
  left_inv b := by
    induction b using Fin.cases with
    | zero => rfl
    | succ c => simp
  right_inv b := by
    induction b using Fin.cases with
    | zero => rfl
    | succ c => simp

theorem cP_lift (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 2) → ℕ) :
    cP (liftPerm ρ) e =
      Equiv.Perm.blockSum₂ (1 : Equiv.Perm (Fin (e 0 + 1))) (cP ρ (Fin.tail e)) := by
  ext1 k
  apply (cIdx (n + 1) e).injective
  rw [cP_apply, Equiv.apply_symm_apply]
  refine Fin.addCases (m := e 0 + 1) (n := gradeN n (Fin.tail e) + 1)
    (motive := fun k : Fin (e 0 + 1 + (gradeN n (Fin.tail e) + 1)) =>
      relL (liftPerm ρ) e (cIdx (n + 1) (e ∘ liftPerm ρ)
        (Fin.cast (congrArg (· + 1) (gradeN_comp (liftPerm ρ) e).symm) k)) =
      cIdx (n + 1) e (Equiv.Perm.blockSum₂ (1 : Equiv.Perm (Fin (e 0 + 1))) (cP ρ (Fin.tail e)) k))
      (fun i => ?_) (fun j => ?_) k
  · rw [Equiv.Perm.blockSum₂_castAdd, Equiv.Perm.coe_one, id_eq]
    have hc : (Fin.cast (congrArg (· + 1) (gradeN_comp (liftPerm ρ) e).symm)
        (Fin.castAdd (gradeN n (Fin.tail e) + 1) i) : Fin (gradeN (n + 1) (e ∘ liftPerm ρ) + 1)) =
        Fin.castAdd (gradeN n (Fin.tail (e ∘ liftPerm ρ)) + 1) i := Fin.ext rfl
    rw [hc]
    show relL (liftPerm ρ) e (concatIdx (n + 1) (e ∘ liftPerm ρ)
        (Fin.castAdd (gradeN n (Fin.tail (e ∘ liftPerm ρ)) + 1) i)) =
      concatIdx (n + 1) e (Fin.castAdd (gradeN n (Fin.tail e) + 1) i)
    rw [concatIdx_castAdd]
    exact congrArg (relL (liftPerm ρ) e) (concatIdx_castAdd n (e ∘ liftPerm ρ) i)
  · rw [Equiv.Perm.blockSum₂_natAdd]
    have hc : (Fin.cast (congrArg (· + 1) (gradeN_comp (liftPerm ρ) e).symm)
        (Fin.natAdd (e 0 + 1) j) : Fin (gradeN (n + 1) (e ∘ liftPerm ρ) + 1)) =
        Fin.natAdd ((e ∘ liftPerm ρ) 0 + 1)
          (Fin.cast (congrArg (· + 1) (gradeN_comp ρ (Fin.tail e)).symm) j :
            Fin (gradeN n (Fin.tail (e ∘ liftPerm ρ)) + 1)) := Fin.ext rfl
    rw [hc]
    show relL (liftPerm ρ) e (concatIdx (n + 1) (e ∘ liftPerm ρ) (Fin.natAdd ((e ∘ liftPerm ρ) 0 + 1)
        (Fin.cast (congrArg (· + 1) (gradeN_comp ρ (Fin.tail e)).symm) j :
          Fin (gradeN n (Fin.tail (e ∘ liftPerm ρ)) + 1)))) =
      concatIdx (n + 1) e (Fin.natAdd (e 0 + 1) (cP ρ (Fin.tail e) j))
    rw [concatIdx_natAdd, concatIdx_natAdd]
    have hT : concatIdx n (Fin.tail e) (cP ρ (Fin.tail e) j) =
        relL ρ (Fin.tail e) (concatIdx n (Fin.tail e ∘ ρ)
          (Fin.cast (congrArg (· + 1) (gradeN_comp ρ (Fin.tail e)).symm) j)) := by
      rw [cP_apply]
      exact (cIdx n (Fin.tail e)).apply_symm_apply _
    rw [hT]
    rfl

theorem heq_tXR2 {i k k' : ℕ} (h : k = k') (x : dglBlock.Xr i) {R : dglBlock.Xr k} {R' : dglBlock.Xr k'}
    (hR : HEq R R') : HEq (dglBlock.tXR i k x R) (dglBlock.tXR i k' x R') := by
  subst h
  cases hR
  rfl

/-- **`RelD` lifts from the tail blocks.** -/
theorem relD_lift {ρ : Equiv.Perm (Fin (n + 1))} (hρ : RelD ρ) : RelD (liftPerm ρ) := by
  intro e X
  show HEq (dglBlock.tXR (e 0 + 1) (gradeN n (Fin.tail e ∘ ρ) + 1) (X 0)
      (tensN n (Fin.tail e ∘ ρ) fun c => (X (ρ c).succ : dglBlock.Xr (Fin.tail e (ρ c) + 1)))) _
  have h := hρ (Fin.tail e) fun c => (X c.succ : dglBlock.Xr (Fin.tail e c + 1))
  have s1 := heq_tXR2 (congrArg (· + 1) (gradeN_comp ρ (Fin.tail e))) (X 0) h
  refine s1.trans (heq_of_eq ?_)
  have s2 : dglBlock.tXR (e 0 + 1) (gradeN n (Fin.tail e) + 1) (X 0)
      (dglBlock.actR (gradeN n (Fin.tail e) + 1) (tensN n (Fin.tail e) fun c => X c.succ)
        ((glPtMulEquiv (gradeN n (Fin.tail e) + 1)).symm (monoGL (cP ρ (Fin.tail e)) fun _ => 1))) =
      dglBlock.actR (e 0 + 1 + (gradeN n (Fin.tail e) + 1))
        (dglBlock.tXR (e 0 + 1) (gradeN n (Fin.tail e) + 1) (X 0) (tensN n (Fin.tail e) fun c => X c.succ))
        (tGAn (1 : PDGL.GP (e 0 + 1))
          ((glPtMulEquiv (gradeN n (Fin.tail e) + 1)).symm (monoGL (cP ρ (Fin.tail e)) fun _ => 1))) := by
    conv_lhs => rw [← BlockPres.actR_one (B := dglBlock) (e 0 + 1) (X 0)]
    exact BlockPres.tXR_act (B := dglBlock) _ _ _ _ _ _
  rw [s2]
  congr 1
  apply (glPtMulEquiv (e 0 + 1 + (gradeN n (Fin.tail e) + 1))).injective
  erw [glPtMulEquiv_tGAn, map_one, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  rw [cP_lift]
  apply Units.ext
  show StableAdams.AlgebraicPermutativeCategories.blockMat (1 : Matrix (Fin (e 0 + 1)) (Fin (e 0 + 1)) ℂ)
    (monoMat (cP ρ (Fin.tail e)) fun _ => (1 : ℂ)) = _
  rw [one_eq_monoMat, blockMat_monoMat_one]
  rfl

theorem tensN_heq_of_funext {e₁ e₂ : Fin (n + 1) → ℕ} (h : e₁ = e₂) {X₁ : ∀ b, dglBlock.Xr (e₁ b + 1)}
    {X₂ : ∀ b, dglBlock.Xr (e₂ b + 1)} (hX : ∀ b, HEq (X₁ b) (X₂ b)) : HEq (tensN n e₁ X₁) (tensN n e₂ X₂) := by
  subst h
  have : X₁ = X₂ := funext fun b => eq_of_heq (hX b)
  subst this
  rfl

theorem swE_eq (e : Fin (n + 2) → ℕ) : e ∘ Equiv.swap 0 1 = swE e := by
  funext b
  induction b using Fin.cases with
  | zero => simp [swE]
  | succ c =>
    induction c using Fin.cases with
    | zero =>
      show e (Equiv.swap 0 1 (0 : Fin (n + 1)).succ) = e 0
      rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
    | succ i =>
      show e (Equiv.swap 0 1 i.succ.succ) = e i.succ.succ
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
        intro h; exact Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm)))]

theorem offN_swap_comp (m : ℕ) (e : Fin (m + 2) → ℕ) (b : Fin (m + 2)) (j : ℕ) (hj : j < e (Equiv.swap 0 1 b) + 1) :
    offN (m + 1) e (Equiv.swap 0 1 b) + j =
      (if offN (m + 1) (e ∘ Equiv.swap 0 1) b + j < e 1 + 1 then offN (m + 1) (e ∘ Equiv.swap 0 1) b + j + (e 0 + 1)
      else if offN (m + 1) (e ∘ Equiv.swap 0 1) b + j < e 0 + 1 + (e 1 + 1) then
        offN (m + 1) (e ∘ Equiv.swap 0 1) b + j - (e 1 + 1)
      else offN (m + 1) (e ∘ Equiv.swap 0 1) b + j) := by
  have hs : e ∘ Equiv.swap 0 1 = swE e := swE_eq e
  rw [hs]
  induction b using Fin.cases with
  | zero =>
    rw [Equiv.swap_apply_left] at hj ⊢
    have h1 : offN (m + 1) e 1 = e 0 + 1 := by rw [← Fin.succ_zero_eq_one]; exact offN_succ_zero m e
    rw [h1, offN_zero]
    split_ifs <;> omega
  | succ c =>
    induction c using Fin.cases with
    | zero =>
      have hsw : Equiv.swap (0 : Fin (m + 2)) 1 (0 : Fin (m + 1)).succ = 0 := by
        rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right]
      rw [hsw] at hj ⊢
      rw [offN_zero, offN_succ_zero]
      show 0 + j = if e 1 + 1 + j < e 1 + 1 then e 1 + 1 + j + (e 0 + 1)
        else if e 1 + 1 + j < e 0 + 1 + (e 1 + 1) then e 1 + 1 + j - (e 1 + 1) else e 1 + 1 + j
      split_ifs <;> omega
    | succ i =>
      have hne : Equiv.swap (0 : Fin (m + 2)) 1 i.succ.succ = i.succ.succ :=
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
          intro h; exact Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm)))
      rw [hne]
      cases m with
      | zero => exact i.elim0
      | succ m =>
        show e 0 + 1 + (e 1 + 1 + offN m (fun i => e i.succ.succ) i) + j =
          if e 1 + 1 + (e 0 + 1 + offN m (fun i => e i.succ.succ) i) + j < e 1 + 1 then _
          else if e 1 + 1 + (e 0 + 1 + offN m (fun i => e i.succ.succ) i) + j < e 0 + 1 + (e 1 + 1) then _
          else e 1 + 1 + (e 0 + 1 + offN m (fun i => e i.succ.succ) i) + j
        split_ifs <;> omega

/-- **The coordinate permutation of the first-two exchange is `swPerm`.** -/
theorem cP_swap01 (m : ℕ) (e : Fin (m + 2) → ℕ) : cP (Equiv.swap 0 1) e = swPerm m e := by
  ext1 k
  apply (cIdx (m + 1) e).injective
  rw [cP_apply, Equiv.apply_symm_apply]
  refine concatIdx_eq_of_val (m + 1) e _ _ ?_
  rw [show cIdx (m + 1) e (swPerm m e k) = concatIdx (m + 1) e (swPerm m e k) from rfl, concatIdx_val, swPerm_val]
  have hv : offN (m + 1) (e ∘ Equiv.swap 0 1) (cIdx (m + 1) (e ∘ Equiv.swap 0 1)
      (Fin.cast (congrArg (· + 1) (gradeN_comp (Equiv.swap 0 1) e).symm) k)).1 +
      ((cIdx (m + 1) (e ∘ Equiv.swap 0 1) (Fin.cast (congrArg (· + 1) (gradeN_comp (Equiv.swap 0 1) e).symm) k)).2 : ℕ) =
      (k : ℕ) :=
    concatIdx_val (m + 1) (e ∘ Equiv.swap 0 1) (Fin.cast (congrArg (· + 1) (gradeN_comp (Equiv.swap 0 1) e).symm) k)
  rw [← hv]
  generalize cIdx (m + 1) (e ∘ Equiv.swap 0 1)
    (Fin.cast (congrArg (· + 1) (gradeN_comp (Equiv.swap 0 1) e).symm) k) = p
  obtain ⟨b, j⟩ := p
  exact offN_swap_comp m e b j j.isLt

/-- **`RelD` for the exchange of the first two blocks.** -/
theorem relD_swap01 (m : ℕ) : RelD (Equiv.swap (0 : Fin (m + 2)) 1) := by
  intro e X
  have hA : HEq (tensN (m + 1) (e ∘ Equiv.swap 0 1) fun b => X (Equiv.swap 0 1 b)) (tensN (m + 1) (swE e) (swX X)) := by
    refine tensN_heq_of_funext (swE_eq e) fun b => ?_
    induction b using Fin.cases with
    | zero => exact congr_arg_heq X (Equiv.swap_apply_left 0 1)
    | succ c =>
      induction c using Fin.cases with
      | zero =>
        show HEq (X (Equiv.swap 0 1 (0 : Fin (m + 1)).succ)) (X 0)
        exact congr_arg_heq X (by rw [Fin.succ_zero_eq_one, Equiv.swap_apply_right])
      | succ i =>
        exact congr_arg_heq X (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
          intro h; exact Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))))
  rw [cP_swap01]
  exact hA.trans (tensN_swap01 m e X)

/-- **`RelD` for every adjacent transposition.** -/
theorem relD_adj : ∀ (n : ℕ) (i : Fin n), RelD (Equiv.swap i.castSucc i.succ : Equiv.Perm (Fin (n + 1)))
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero => exact relD_swap01 m
    | succ i' =>
      have h : (Equiv.swap i'.succ.castSucc i'.succ.succ : Equiv.Perm (Fin (m + 2))) =
          liftPerm (Equiv.swap i'.castSucc i'.succ) := by
        ext b
        induction b using Fin.cases with
        | zero =>
          show (Equiv.swap i'.succ.castSucc i'.succ.succ 0 : ℕ) = 0
          rw [Equiv.swap_apply_of_ne_of_ne (by
            rw [← Fin.succ_castSucc]; exact (Fin.succ_ne_zero _).symm) (Fin.succ_ne_zero _).symm]
          rfl
        | succ c =>
          show (Equiv.swap i'.succ.castSucc i'.succ.succ c.succ : ℕ) = ((Equiv.swap i'.castSucc i'.succ c).succ : ℕ)
          rw [← Fin.succ_castSucc, (Fin.succ_injective _).swap_apply]
      rw [h]
      exact relD_lift (relD_adj m i')

/-- **`RelD` for every block permutation.** -/
theorem relD_all (ρ : Equiv.Perm (Fin (n + 1))) : RelD ρ := by
  have hρ : ρ ∈ Submonoid.closure (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top ρ
  induction hρ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact relD_adj n i
  | one => exact relD_one
  | mul x y _ _ hx hy => exact relD_mul hx hy

end StableAdams.ArithmeticFractureSquare.Coherent
