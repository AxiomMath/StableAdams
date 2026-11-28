module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.RelabellingMove
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.ParameterAction
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.BlockDiagonalMove
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.FusionMove
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The substring swap of a juxtaposition

* `relFrameE`, **`zRelP_relabelE`**: relabelling along an equivalence of block indices between possibly different
  (but necessarily equal) block counts is a relabelling move (`ZRelP.relabel`);
* `castP`, `castP_rfl`, `zRelP_castP`: transport of the positive pre-space along a grade identity;
* `swB`, `swB_left`, `swB_right`, `appE_swB`, `appStr_swB`, `parTens_swB`: the substring swap of block
  indices and its effect on the dims, strings and cube parameters of a juxtaposition (`appE`, `appStr`, `parTens`);
* `blockSwap_val`, `relFrameE_swB_val`, **`relFrameE_swB`**: the induced frame permutation of the substring swap is the
  inverse of the block swap `blockSwap (M + 1) (M' + 1)` of coordinates;
* `blockGL_mul_permGL_swap`: block sums commute with the block swap up to exchanging the blocks;
* **`zRelP_tens_swap`**: `p' ⊗ p`, transported to grade `M + 1 + M'` and translated by the inverse of the block-swap
  permutation matrix, is a relabelling move of `p ⊗ p'` — the symmetry of the tensor, with the constant
  block-transposition label of the realized `(𝒟, GL)` symmetry (`glPt_sigR`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

/-- The frame permutation induced by relabelling along an equivalence of block indices. -/
def relFrameE {m m' N : ℕ} (φ : Fin (m' + 1) ≃ Fin (m + 1)) (e : Fin (m + 1) → ℕ) (hN : gradeN m e = N)
    (hN' : gradeN m' (e ∘ φ) = N) : Equiv.Perm (Fin (N + 1)) :=
  (epsP (⟨m, e, hN⟩ : CompP N)).symm.trans ((Equiv.sigmaCongrLeft (β := fun b => Fin (e b + 1)) φ).symm.trans
    (epsP (⟨m', e ∘ φ, hN'⟩ : CompP N)))

/-- **Relabelling along an equivalence of block indices is a relabelling move.** -/
theorem zRelP_relabelE {m m' N : ℕ} (φ : Fin (m' + 1) ≃ Fin (m + 1)) (e : Fin (m + 1) → ℕ) (hN : gradeN m e = N)
    (hN' : gradeN m' (e ∘ φ) = N) (u : GL (Fin (N + 1)) ℂ) (x : BStr fun b => e b + 1) (s : Par (m + 1)) :
    ZRelP N ⟨⟨m', e ∘ φ, hN'⟩, ((u * permGL (relFrameE φ e hN hN'), fun b => x (φ b)), fun j k => s (φ j) (φ k))⟩
      ⟨⟨m, e, hN⟩, ((u, x), s)⟩ := by
  have hm : m' = m := by simpa using Fintype.card_congr φ
  subst hm
  exact ZRelP.relabel m' e hN φ u x s

/-- Transport of the positive pre-space along a grade identity. -/
def castP {A B : ℕ} (h : A = B) (p : PreP A) : PreP B :=
  ⟨⟨p.1.1, p.1.2.1, p.1.2.2.trans h⟩, ((reindexG (finCongr (congrArg (· + 1) h)).symm p.2.1.1, p.2.1.2), p.2.2)⟩

theorem castP_rfl {A : ℕ} (p : PreP A) : castP rfl p = p := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show (⟨⟨c.1, c.2.1, c.2.2.trans rfl⟩, ((reindexG (finCongr (congrArg (· + 1) (rfl : A = A))).symm u, x), s)⟩ :
    PreP A) = _
  rw [show reindexG (finCongr (congrArg (· + 1) (rfl : A = A))).symm u = u from Units.ext rfl]

theorem zRelP_castP {A B : ℕ} (h : A = B) {p q : PreP A} (r : ZRelP A p q) : ZRelP B (castP h p) (castP h q) := by
  subst h
  rw [castP_rfl, castP_rfl]
  exact r

/-- The substring swap of block indices: the blocks of `p' ⊗ p` read as those of `p ⊗ p'`. -/
def swB (n n' : ℕ) : Fin (n + n' + 1 + 1) ≃ Fin (n' + n + 1 + 1) :=
  (appCast n' n).trans (finAddFlip.trans (appCast n n').symm)

theorem swB_left (n n' : ℕ) (j : Fin (n' + 1)) :
    swB n n' ((appCast n' n).symm (Fin.castAdd (n + 1) j)) = (appCast n n').symm (Fin.natAdd (n + 1) j) := by
  simp only [swB, Equiv.trans_apply, Equiv.apply_symm_apply, finAddFlip_apply_castAdd]

theorem swB_right (n n' : ℕ) (b : Fin (n + 1)) :
    swB n n' ((appCast n' n).symm (Fin.natAdd (n' + 1) b)) = (appCast n n').symm (Fin.castAdd (n' + 1) b) := by
  simp only [swB, Equiv.trans_apply, Equiv.apply_symm_apply, finAddFlip_apply_natAdd]

theorem swB_symm_left (n n' : ℕ) (b : Fin (n + 1)) :
    (swB n n').symm ((appCast n n').symm (Fin.castAdd (n' + 1) b)) = (appCast n' n).symm (Fin.natAdd (n' + 1) b) := by
  rw [Equiv.symm_apply_eq, swB_right]

theorem swB_symm_right (n n' : ℕ) (j : Fin (n' + 1)) :
    (swB n n').symm ((appCast n n').symm (Fin.natAdd (n + 1) j)) = (appCast n' n).symm (Fin.castAdd (n + 1) j) := by
  rw [Equiv.symm_apply_eq, swB_left]

theorem appE_swB (n n' : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) :
    appE n e e' ∘ swB n n' = appE n' e' e := by
  funext k
  obtain ⟨K, rfl⟩ := (appCast n' n).symm.surjective k
  refine Fin.addCases (fun j => ?_) (fun b => ?_) K
  · rw [Function.comp_apply, swB_left, appE_right, appE_left]
  · rw [Function.comp_apply, swB_right, appE_left, appE_right]

theorem appStr_swB (n n' : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) :
    HEq (fun b => appStr n e e' x x' (swB n n' b)) (appStr n' e' e x' x) := by
  refine Function.hfunext rfl fun k k' hk => ?_
  cases hk
  obtain ⟨K, rfl⟩ := (appCast n' n).symm.surjective k
  refine Fin.addCases (fun j => ?_) (fun b => ?_) K
  · refine (congr_arg_heq (appStr n e e' x x') (swB_left n n' j)).trans ?_
    exact (appStr_right n e e' x x' j).trans (appStr_left n' e' e x' x j).symm
  · refine (congr_arg_heq (appStr n e e' x x') (swB_right n n' b)).trans ?_
    exact (appStr_left n e e' x x' b).trans (appStr_right n' e' e x' x b).symm

theorem parTens_swB {n n' : ℕ} (s : Par (n + 1)) (s' : Par (n' + 1)) :
    (fun j k => parTens s s' (swB n n' j) (swB n n' k)) = parTens s' s := by
  funext j k
  show blockU s s' (appCast n n' (swB n n' j)) (appCast n n' (swB n n' k)) = blockU s' s (appCast n' n j) (appCast n' n k)
  simp only [swB, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (blockU_flip s' s _ _).symm

theorem blockSwap_val {a b : ℕ} (x : Fin (a + b)) :
    ((blockSwap a b x : Fin (a + b)) : ℕ) = if (x : ℕ) < b then a + x else x - b := by
  unfold blockSwap
  rw [Equiv.trans_apply]
  split_ifs with h
  · rw [show finCongr (Nat.add_comm a b) x = (⟨x, by omega⟩ : Fin (b + a)) from rfl, finAddFlip_apply_mk_left h]
  · rw [show finCongr (Nat.add_comm a b) x = (⟨x, by omega⟩ : Fin (b + a)) from rfl,
      finAddFlip_apply_mk_right (by omega)]

theorem sigmaCongrLeft_symm_fst {α α' : Type*} {β : α → Type*} (φ : α' ≃ α) (p : Σ a, β a) :
    ((Equiv.sigmaCongrLeft (β := β) φ).symm p).1 = φ.symm p.1 := by
  have h := congrArg Sigma.fst ((Equiv.sigmaCongrLeft (β := β) φ).apply_symm_apply p)
  rw [← h]
  show ((Equiv.sigmaCongrLeft (β := β) φ).symm p).1 = φ.symm (φ ((Equiv.sigmaCongrLeft (β := β) φ).symm p).1)
  rw [Equiv.symm_apply_apply]

theorem sigmaCongrLeft_symm_snd_val {k k' : ℕ} (φ : Fin k' ≃ Fin k) (e : Fin k → ℕ)
    (p : Σ b : Fin k, Fin (e b + 1)) :
    ((((Equiv.sigmaCongrLeft (β := fun b => Fin (e b + 1)) φ).symm p).2 : Fin _) : ℕ) = (p.2 : ℕ) := by
  have h := (Equiv.sigmaCongrLeft (β := fun b => Fin (e b + 1)) φ).apply_symm_apply p
  generalize (Equiv.sigmaCongrLeft (β := fun b => Fin (e b + 1)) φ).symm p = q at h
  subst h
  rfl

variable {n n' M M' : ℕ}

theorem appHs (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M') :
    gradeN (n + n' + 1) (appE n e e' ∘ swB n n') = M + 1 + M' := by
  rw [appE_swB, gradeN_app, hM, hM']
  omega

/-- **Positions of the induced frame permutation of the substring swap.** -/
theorem relFrameE_swB_val (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M)
    (hM' : gradeN n' e' = M') (k : Fin (M + 1 + (M' + 1))) :
    ((relFrameE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM') k : Fin (M + 1 + M' + 1)) : ℕ) =
      if (k : ℕ) < M + 1 then (k : ℕ) + (M' + 1) else (k : ℕ) - (M + 1) := by
  refine Fin.addCases (m := M + 1) (n := M' + 1) (fun i => ?_) (fun j => ?_) k
  · obtain ⟨q, rfl⟩ := (epsP (⟨n, e, hM⟩ : CompP M)).surjective i
    have hP : (epsT e e' hM hM').symm (Fin.castAdd (M' + 1) (epsP (⟨n, e, hM⟩ : CompP M) q)) =
        ⟨(appCast n n').symm (Fin.castAdd (n' + 1) q.1), Fin.cast (appDimL' e e' q.1) q.2⟩ := by
      rw [Equiv.symm_apply_eq, epsP_app_left]
      rfl
    show ((epsP (⟨n + n' + 1, appE n e e' ∘ swB n n', appHs e e' hM hM'⟩ : CompP (M + 1 + M'))
      ((Equiv.sigmaCongrLeft (β := fun b => Fin (appE n e e' b + 1)) (swB n n')).symm
        ((epsT e e' hM hM').symm (Fin.castAdd (M' + 1) (epsP (⟨n, e, hM⟩ : CompP M) q))))) : ℕ) = _
    rw [hP, epsP_val]
    simp only [sigmaCongrLeft_symm_fst, sigmaCongrLeft_symm_snd_val]
    simp only [Fin.val_cast, Fin.val_castAdd]
    rw [swB_symm_left, appE_swB, offN_app_right, hM', epsP_val]
    have hq := (epsP (⟨n, e, hM⟩ : CompP M) q).2
    rw [epsP_val] at hq
    dsimp only at hq ⊢
    split_ifs
    omega
  · obtain ⟨q, rfl⟩ := (epsP (⟨n', e', hM'⟩ : CompP M')).surjective j
    have hP : (epsT e e' hM hM').symm (Fin.natAdd (M + 1) (epsP (⟨n', e', hM'⟩ : CompP M') q)) =
        ⟨(appCast n n').symm (Fin.natAdd (n + 1) q.1), Fin.cast (appDimR' e e' q.1) q.2⟩ := by
      rw [Equiv.symm_apply_eq, epsP_app_right]
      rfl
    show ((epsP (⟨n + n' + 1, appE n e e' ∘ swB n n', appHs e e' hM hM'⟩ : CompP (M + 1 + M'))
      ((Equiv.sigmaCongrLeft (β := fun b => Fin (appE n e e' b + 1)) (swB n n')).symm
        ((epsT e e' hM hM').symm (Fin.natAdd (M + 1) (epsP (⟨n', e', hM'⟩ : CompP M') q))))) : ℕ) = _
    rw [hP, epsP_val]
    simp only [sigmaCongrLeft_symm_fst, sigmaCongrLeft_symm_snd_val]
    simp only [Fin.val_cast, Fin.val_natAdd]
    rw [swB_symm_right, appE_swB, offN_app_left, epsP_val]
    dsimp only
    split_ifs with h0 <;> omega

/-- **The induced frame permutation of the substring swap is the inverse block swap of coordinates.** -/
theorem relFrameE_swB (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M)
    (hM' : gradeN n' e' = M') :
    (relFrameE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM') : Equiv.Perm (Fin (M + 1 + (M' + 1)))) =
      (blockSwap (M + 1) (M' + 1)).symm := by
  refine Equiv.ext fun k => ?_
  rw [Equiv.eq_symm_apply]
  apply Fin.ext
  have hv : ((relFrameE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM') k :
      Fin (M + 1 + (M' + 1))) : ℕ) = if (k : ℕ) < M + 1 then (k : ℕ) + (M' + 1) else (k : ℕ) - (M + 1) :=
    relFrameE_swB_val e e' hM hM' k
  rw [blockSwap_val]
  generalize ((relFrameE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM') k :
      Fin (M + 1 + (M' + 1))) : ℕ) = v at hv ⊢
  have hk : (k : ℕ) < M + 1 + (M' + 1) := k.2
  split_ifs at hv ⊢ <;> omega

theorem blockGL_mul_permGL_swap {a b : ℕ} (h : b + a = a + b) (u : GL (Fin a) ℂ) (u' : GL (Fin b) ℂ) :
    StableAdams.AlgebraicPermutativeCategories.blockGL (i := a) (j := b) (u, u') * permGL (blockSwap a b).symm =
      permGL (blockSwap a b).symm * reindexG (finCongr h).symm (StableAdams.AlgebraicPermutativeCategories.blockGL (i := b) (j := a) (u', u)) := by
  apply Units.ext
  show StableAdams.AlgebraicPermutativeCategories.blockMat (u : Matrix (Fin a) (Fin a) ℂ) (u' : Matrix (Fin b) (Fin b) ℂ) *
      ((blockSwap a b).symm.toPEquiv.toMatrix : Matrix (Fin (a + b)) (Fin (a + b)) ℂ) =
    ((blockSwap a b).symm.toPEquiv.toMatrix : Matrix (Fin (a + b)) (Fin (a + b)) ℂ) *
      (StableAdams.AlgebraicPermutativeCategories.blockMat (u' : Matrix (Fin b) (Fin b) ℂ) (u : Matrix (Fin a) (Fin a) ℂ)).submatrix
        (finCongr h).symm (finCongr h).symm
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul, Equiv.symm_symm]
  ext P Q
  obtain ⟨i, rfl⟩ := (blockSwap a b).surjective P
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]
  have hc : ∀ x : Fin (a + b), (finCongr h).symm x = finCongr (Nat.add_comm a b) x := fun x => Fin.ext rfl
  rw [hc, hc]
  unfold blockSwap
  rw [Equiv.trans_apply, Equiv.trans_apply]
  generalize finCongr (Nat.add_comm a b) i = w
  generalize finCongr (Nat.add_comm a b) Q = w'
  refine Fin.addCases (fun r => ?_) (fun r => ?_) w <;> refine Fin.addCases (fun r' => ?_) (fun r' => ?_) w'
  · rw [finAddFlip_apply_castAdd, finAddFlip_apply_castAdd, bMat_rr, bMat_ll]
  · rw [finAddFlip_apply_castAdd, finAddFlip_apply_natAdd, bMat_rl, bMat_lr]
  · rw [finAddFlip_apply_natAdd, finAddFlip_apply_castAdd, bMat_lr, bMat_rl]
  · rw [finAddFlip_apply_natAdd, finAddFlip_apply_natAdd, bMat_ll, bMat_rr]

theorem tens_swap_grade (M M' : ℕ) : M' + 1 + M = M + 1 + M' := by omega

/-- **The symmetry of the tensor.** -/
theorem zRelP_tens_swap (p : PreP M) (p' : PreP M') :
    ZRelP (M + 1 + M') (gPreP (permGL (blockSwap (M + 1) (M' + 1)).symm)
      (castP (tens_swap_grade M M') (preTens p' p))) (preTens p p') := by
  obtain ⟨⟨n, e, hM⟩, ⟨⟨u, x⟩, s⟩⟩ := p
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := p'
  have hbig := zRelP_relabelE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM')
    (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u')) (appStr n e e' x x') (parTens s s')
  have hF : permGL (blockSwap (M + 1) (M' + 1)).symm *
      reindexG (finCongr (congrArg (· + 1) (tens_swap_grade M M'))).symm
        (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M' + 1) (j := M + 1) (u', u)) =
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u') *
        permGL (relFrameE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM')) := by
    rw [relFrameE_swB e e' hM hM']
    exact (blockGL_mul_permGL_swap (a := M + 1) (b := M' + 1) _ u u').symm
  have hL : gPreP (permGL (blockSwap (M + 1) (M' + 1)).symm) (castP (tens_swap_grade M M')
      (preTens (⟨⟨n', e', hM'⟩, ((u', x'), s')⟩ : PreP M') (⟨⟨n, e, hM⟩, ((u, x), s)⟩ : PreP M))) =
      ⟨⟨n + n' + 1, appE n e e' ∘ swB n n', appHs e e' hM hM'⟩,
        ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u') *
          permGL (relFrameE (swB n n') (appE n e e') (appHb e e' hM hM') (appHs e e' hM hM')),
          fun b => appStr n e e' x x' (swB n n' b)), fun j k => parTens s s' (swB n n' j) (swB n n' k))⟩ := by
    show (⟨⟨n + n' + 1, appE n' e' e, _⟩, ((permGL (blockSwap (M + 1) (M' + 1)).symm *
      reindexG (finCongr (congrArg (· + 1) (tens_swap_grade M M'))).symm
        (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M' + 1) (j := M + 1) (u', u)), appStr n' e' e x' x), parTens s' s)⟩ :
        PreP (M + 1 + M')) = _
    rw [hF, parTens_swB]
    exact (preP_congr (appE_swB n n' e e') _ _ _ (appStr_swB n n' e e' x x') _).symm
  rw [hL]
  exact hbig

end StableAdams.ArithmeticFractureSquare.Coherent
