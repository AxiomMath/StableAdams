module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.SwapCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.PositiveQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.PreSpace
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.UltrametricParameters
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.SphereLeg
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.FusionMove
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor respects block relabelling in its first factor

For a block permutation `ρ` of the first factor:

* `ρB`: its extension to the juxtaposition (identity on the second factor's blocks,
  `Equiv.Perm.blockSum₂ ρ 1` through `appCast`);
* `appE_ρB`, `appStr_ρB`, `parTens_ρB`: the relabelled juxtaposition is the juxtaposition of the relabelled factor;
* `relL_symm_fst`, `relL_symm_snd_val`, `cIdx_symm_val`: positions of coordinates;
* **`relFrame_ρB`**: the induced frame permutation of the juxtaposition is the block sum of the factor's induced frame
  permutation and the identity (position argument, `concatIdx_val`, `offN_app_left/right`);
* `blockGL_permGL`: block sums of permutation matrices;
* **`zRelP_tens_rel_left`**: the tensor of a relabelling move with any point is a relabelling move of the
  juxtaposition (`ZRelP.relabel`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n n' : ℕ}

/-- The extension of a first-factor relabelling to the juxtaposition. -/
def ρB (ρ : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin (n' + n + 1 + 1)) :=
  Equiv.permCongr (appCast n n').symm (Equiv.Perm.blockSum₂ ρ (1 : Equiv.Perm (Fin (n' + 1))))

theorem ρB_left (ρ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :
    ρB (n' := n') ρ ((appCast n n').symm (Fin.castAdd (n' + 1) i)) = (appCast n n').symm (Fin.castAdd (n' + 1) (ρ i)) := by
  rw [ρB, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.Perm.blockSum₂_castAdd]

theorem ρB_right (ρ : Equiv.Perm (Fin (n + 1))) (j : Fin (n' + 1)) :
    ρB (n' := n') ρ ((appCast n n').symm (Fin.natAdd (n + 1) j)) = (appCast n n').symm (Fin.natAdd (n + 1) j) := by
  rw [ρB, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply,
    Equiv.Perm.blockSum₂_natAdd]
  rfl

theorem appE_ρB (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) :
    appE n e e' ∘ ρB ρ = appE n (e ∘ ρ) e' := by
  funext k
  obtain ⟨K, rfl⟩ := (appCast n n').symm.surjective k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) K
  · show appE n e e' (ρB ρ _) = _
    rw [ρB_left, appE_left, appE_left]
    rfl
  · show appE n e e' (ρB ρ _) = _
    rw [ρB_right, appE_right, appE_right]

theorem appStr_ρB (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ)
    (x : BStr fun b => e b + 1) (x' : BStr fun b => e' b + 1) :
    HEq (fun b => appStr n e e' x x' (ρB ρ b)) (appStr n (e ∘ ρ) e' (fun b => x (ρ b)) x') := by
  refine Function.hfunext rfl fun k k' hk => ?_
  cases hk
  obtain ⟨K, rfl⟩ := (appCast n n').symm.surjective k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) K
  · refine (congr_arg_heq (appStr n e e' x x') (ρB_left ρ i)).trans ?_
    exact (appStr_left n e e' x x' (ρ i)).trans (appStr_left n (e ∘ ρ) e' (fun b => x (ρ b)) x' i).symm
  · refine (congr_arg_heq (appStr n e e' x x') (ρB_right ρ j)).trans ?_
    exact (appStr_right n e e' x x' j).trans (appStr_right n (e ∘ ρ) e' (fun b => x (ρ b)) x' j).symm

theorem parTens_ρB (ρ : Equiv.Perm (Fin (n + 1))) (s : Par (n + 1)) (s' : Par (n' + 1)) :
    permPar (ρB ρ) (parTens s s') = parTens (permPar ρ s) s' := by
  funext j k
  obtain ⟨J, rfl⟩ := (appCast n n').symm.surjective j
  obtain ⟨K, rfl⟩ := (appCast n n').symm.surjective k
  show blockU s s' (appCast n n' (ρB ρ _)) (appCast n n' (ρB ρ _)) =
    blockU (permPar ρ s) s' (appCast n n' _) (appCast n n' _)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Fin.addCases (fun a => ?_) (fun b => ?_) J <;> refine Fin.addCases (fun a' => ?_) (fun b' => ?_) K
  · rw [ρB_left, ρB_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_ll, blockU_ll]; rfl
  · rw [ρB_left, ρB_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_lr, blockU_lr]
  · rw [ρB_right, ρB_left, Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_rl, blockU_rl]
  · rw [ρB_right, ρB_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_rr, blockU_rr]

theorem relL_symm_fst {m : ℕ} (ρ : Equiv.Perm (Fin (m + 1))) (e : Fin (m + 1) → ℕ)
    (p : Σ b : Fin (m + 1), Fin (e b + 1)) : ((relL ρ e).symm p).1 = ρ.symm p.1 := by
  have h := congrArg Sigma.fst ((relL ρ e).apply_symm_apply p)
  rw [← h]
  show ((relL ρ e).symm p).1 = ρ.symm (ρ ((relL ρ e).symm p).1)
  rw [Equiv.symm_apply_apply]

theorem relL_symm_snd_val {m : ℕ} (ρ : Equiv.Perm (Fin (m + 1))) (e : Fin (m + 1) → ℕ)
    (p : Σ b : Fin (m + 1), Fin (e b + 1)) : ((((relL ρ e).symm p).2 : Fin _) : ℕ) = (p.2 : ℕ) := by
  have h := (relL ρ e).apply_symm_apply p
  generalize (relL ρ e).symm p = q at h
  subst h
  rfl

theorem cIdx_symm_val {m : ℕ} (e : Fin (m + 1) → ℕ) (p : Σ b : Fin (m + 1), Fin (e b + 1)) :
    (((cIdx m e).symm p : Fin _) : ℕ) = offN m e p.1 + (p.2 : ℕ) := by
  have h := concatIdx_val m e ((cIdx m e).symm p)
  rw [show concatIdx m e ((cIdx m e).symm p) = p from (cIdx m e).apply_symm_apply p] at h
  exact h.symm

variable {M M' : ℕ}

theorem offN_ρB_left (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n + 1)) :
    offN (n' + n + 1) (appE n e e' ∘ ρB ρ) ((appCast n n').symm (Fin.castAdd (n' + 1) b)) = offN n (e ∘ ρ) b := by
  rw [appE_ρB, offN_app_left]

theorem offN_ρB_right (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ)
    (b : Fin (n' + 1)) :
    offN (n' + n + 1) (appE n e e' ∘ ρB ρ) ((appCast n n').symm (Fin.natAdd (n + 1) b)) =
      gradeN n (e ∘ ρ) + 1 + offN n' e' b := by
  rw [appE_ρB, offN_app_right]

theorem appHb (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M') :
    gradeN (n' + n + 1) (appE n e e') = M + 1 + M' := by
  rw [gradeN_app, hM, hM']

/-- **The induced frame permutation of a lifted relabelling is a block sum.** -/
theorem relFrame_ρB (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ)
    (hM : gradeN n e = M) (hM' : gradeN n' e' = M') :
    relFrame (ρB ρ) (appE n e e') (appHb e e' hM hM') =
      Equiv.Perm.blockSum₂ (relFrame ρ e hM) (1 : Equiv.Perm (Fin (M' + 1))) := by
  ext k
  refine Fin.addCases (m := M + 1) (n := M' + 1) (fun i => ?_) (fun j => ?_) k
  · rw [Equiv.Perm.blockSum₂_castAdd, Fin.val_castAdd]
    show (((cIdx _ _).symm ((relL (ρB ρ) (appE n e e')).symm (cIdx _ _ ((finCongr _).symm (Fin.castAdd (M' + 1) i))))) :
      ℕ) = ((cIdx _ _).symm ((relL ρ e).symm (cIdx _ _ ((finCongr _).symm i))) : ℕ)
    have hk : (finCongr (congrArg (· + 1) (appHb e e' hM hM'))).symm
        (Fin.castAdd (M' + 1) i) =
        Fin.cast (appHc e e') (Fin.castAdd (gradeN n' e' + 1) ((finCongr (congrArg (· + 1) hM)).symm i)) :=
      Fin.ext rfl
    rw [hk, show cIdx (n' + n + 1) (appE n e e') _ = concatIdx (n' + n + 1) (appE n e e') _ from rfl,
      concatIdx_app_left, cIdx_symm_val, cIdx_symm_val]
    simp only [relL_symm_fst, relL_symm_snd_val]
    show offN (n' + n + 1) (appE n e e' ∘ ρB ρ) ((ρB ρ).symm ((appCast n n').symm (Fin.castAdd (n' + 1) _))) + _ = _
    have hsym : (ρB (n' := n') ρ).symm ((appCast n n').symm (Fin.castAdd (n' + 1)
        (concatIdx n e ((finCongr (congrArg (· + 1) hM)).symm i)).1)) =
        (appCast n n').symm (Fin.castAdd (n' + 1) (ρ.symm (concatIdx n e ((finCongr (congrArg (· + 1) hM)).symm i)).1)) := by
      rw [Equiv.symm_apply_eq, ρB_left, Equiv.apply_symm_apply]
    rw [hsym, offN_ρB_left]
    rfl
  · rw [Equiv.Perm.blockSum₂_natAdd, Equiv.Perm.coe_one, id_eq, Fin.val_natAdd]
    show (((cIdx _ _).symm ((relL (ρB ρ) (appE n e e')).symm (cIdx _ _ ((finCongr _).symm (Fin.natAdd (M + 1) j))))) :
      ℕ) = M + 1 + (j : ℕ)
    have hk : (finCongr (congrArg (· + 1) (appHb e e' hM hM'))).symm
        (Fin.natAdd (M + 1) j) =
        Fin.cast (appHc e e') (Fin.natAdd (gradeN n e + 1) ((finCongr (congrArg (· + 1) hM')).symm j)) :=
      Fin.ext (by simp [hM])
    rw [hk, show cIdx (n' + n + 1) (appE n e e') _ = concatIdx (n' + n + 1) (appE n e e') _ from rfl,
      concatIdx_app_right, cIdx_symm_val]
    simp only [relL_symm_fst, relL_symm_snd_val]
    have hsym : (ρB (n' := n') ρ).symm ((appCast n n').symm (Fin.natAdd (n + 1)
        (concatIdx n' e' ((finCongr (congrArg (· + 1) hM')).symm j)).1)) =
        (appCast n n').symm (Fin.natAdd (n + 1) (concatIdx n' e' ((finCongr (congrArg (· + 1) hM')).symm j)).1) := by
      rw [Equiv.symm_apply_eq, ρB_right]
    rw [hsym, offN_ρB_right, gradeN_comp, hM]
    have hv := concatIdx_val n' e' ((finCongr (congrArg (· + 1) hM')).symm j)
    have hj : ((((finCongr (congrArg (· + 1) hM')).symm j : Fin (gradeN n' e' + 1))) : ℕ) = (j : ℕ) := rfl
    rw [hj] at hv
    show M + 1 + offN n' e' _ + ((concatIdx n' e' _).2 : ℕ) = M + 1 + (j : ℕ)
    omega

theorem blockGL_permGL {a b : ℕ} (π : Equiv.Perm (Fin a)) :
    StableAdams.AlgebraicPermutativeCategories.blockGL (i := a) (j := b) (permGL π, 1) =
      permGL (Equiv.Perm.blockSum₂ π (1 : Equiv.Perm (Fin b))) := by
  apply Units.ext
  apply matrix_ext_vecMul
  intro v
  show vecMul v (StableAdams.AlgebraicPermutativeCategories.blockMat (π.toPEquiv.toMatrix : Matrix (Fin a) (Fin a) ℂ) (1 : Matrix (Fin b) (Fin b) ℂ)) =
    vecMul v ((Equiv.Perm.blockSum₂ π (1 : Equiv.Perm (Fin b))).toPEquiv.toMatrix :
      Matrix (Fin (a + b)) (Fin (a + b)) ℂ)
  rw [← Fin.append_castAdd_natAdd (f := v), vecMul_blockMat, PEquiv.vecMul_toMatrix_toPEquiv,
    PEquiv.vecMul_toMatrix_toPEquiv, Matrix.vecMul_one]
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · have : (Equiv.Perm.blockSum₂ π (1 : Equiv.Perm (Fin b))).symm (Fin.castAdd b i) =
        Fin.castAdd b (π.symm i) := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.blockSum₂_castAdd, Equiv.apply_symm_apply]
    rw [Fin.append_left, Function.comp_apply, Function.comp_apply, this, Fin.append_left]
  · have : (Equiv.Perm.blockSum₂ π (1 : Equiv.Perm (Fin b))).symm (Fin.natAdd a j) =
        Fin.natAdd a j := by
      rw [Equiv.symm_apply_eq, Equiv.Perm.blockSum₂_natAdd]
      rfl
    rw [Fin.append_right]
    simp only [Function.comp_apply, this, Fin.append_right]

/-- **The tensor respects relabelling in its first factor.** -/
theorem zRelP_tens_rel_left (ρ : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1) → ℕ) (hM : gradeN n e = M)
    (u : GL (Fin (M + 1)) ℂ) (x : BStr fun b => e b + 1) (s : Par (n + 1)) (p' : PreP M') :
    ZRelP (M + 1 + M') (preTens ⟨⟨n, e ∘ ρ, (gradeN_comp ρ e).trans hM⟩,
        ((u * permGL (relFrame ρ e hM), fun b => x (ρ b)), permPar ρ s)⟩ p')
      (preTens ⟨⟨n, e, hM⟩, ((u, x), s)⟩ p') := by
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := p'
  have hbig := ZRelP.relabel (n' + n + 1) (appE n e e') (appHb e e' hM hM') (ρB ρ)
    (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u')) (appStr n e e' x x') (parTens s s')
  have hF : StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u * permGL (relFrame ρ e hM), u') =
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u') *
        permGL (relFrame (ρB ρ) (appE n e e') (appHb e e' hM hM')) := by
    rw [relFrame_ρB ρ e e' hM hM', ← blockGL_permGL, ← map_mul, Prod.mk_mul_mk, mul_one]
  have hL : preTens (⟨⟨n, e ∘ ρ, (gradeN_comp ρ e).trans hM⟩, ((u * permGL (relFrame ρ e hM), fun b => x (ρ b)),
      permPar ρ s)⟩ : PreP M) (⟨⟨n', e', hM'⟩, ((u', x'), s')⟩ : PreP M') =
      ⟨⟨n' + n + 1, appE n e e' ∘ ρB ρ, (gradeN_comp (ρB ρ) (appE n e e')).trans (appHb e e' hM hM')⟩,
        ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u') *
          permGL (relFrame (ρB ρ) (appE n e e') (appHb e e' hM hM')),
          fun b => appStr n e e' x x' (ρB ρ b)), permPar (ρB ρ) (parTens s s'))⟩ := by
    show (⟨⟨n' + n + 1, appE n (e ∘ ρ) e', _⟩, ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1)
      (u * permGL (relFrame ρ e hM), u'), appStr n (e ∘ ρ) e' (fun b => x (ρ b)) x'),
      parTens (permPar ρ s) s')⟩ : PreP (M + 1 + M')) = _
    rw [hF, parTens_ρB]
    exact (preP_congr (appE_ρB ρ e e') _ _ _ (appStr_ρB ρ e e' x x') _).symm
  rw [hL]
  exact hbig

end StableAdams.ArithmeticFractureSquare.Coherent
