module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.PositiveQuotient
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.PreSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.UltrametricParameters
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor respects binary fusion in its first factor

* `fuse2E_appE`, `fuse2Str_appStr`, `fuse2Par_parTens`: binary fusion of the first two blocks commutes with
  juxtaposition (`fuse2E`, `fuse2Str`, `fuse2Par`, `appE`, `appStr`, `parTens`);
* `collapsedOn_parTens`: a cube parameter collapsed on the first two blocks stays collapsed there after juxtaposition;
* `preP_congr`: points of the positive pre-space with equal dims, heterogeneously equal strings and equal parameters
  are equal;
* **`zRelP_tens_fuse_left`**: the tensor of a fusion move with any point is a fusion move of the juxtaposition
  (`ZRelP.fuse`).
-/

open unitInterval StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n' : ℕ}

theorem fuse2Sec_val {n : ℕ} (j : Fin (n + 1)) :
    ((fuse2Sec j : Fin (n + 2)) : ℕ) = if (j : ℕ) = 0 then 0 else (j : ℕ) + 1 := by
  induction j using Fin.cases with
  | zero => rfl
  | succ i => simp [fuse2Sec]

theorem fuse2E_appE : ∀ (m : ℕ) (e : Fin (m + 2) → ℕ) (e' : Fin (n' + 1) → ℕ),
    fuse2E (appE (m + 1) e e') = appE m (fuse2E e) e'
  | 0, e, e' => by
    funext b
    induction b using Fin.cases with
    | zero => rfl
    | succ c => rfl
  | k + 1, e, e' => by
    funext b
    induction b using Fin.cases with
    | zero => rfl
    | succ c => rfl

theorem fuse2Str_appStr : ∀ (m : ℕ) (e : Fin (m + 2) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1),
    HEq (fuse2Str (appStr (m + 1) e e' x x')) (appStr m (fuse2E e) e' (fuse2Str x) x')
  | 0, e, e', x, x' => by
    refine Function.hfunext rfl fun b b' hb => ?_
    cases hb
    induction b using Fin.cases with
    | zero => rfl
    | succ c => rfl
  | k + 1, e, e', x, x' => by
    refine Function.hfunext rfl fun b b' hb => ?_
    cases hb
    induction b using Fin.cases with
    | zero => rfl
    | succ c => rfl

theorem fuse2Par_parTens (m : ℕ) (s : Par (m + 2)) (s' : Par (n' + 1)) :
    fuse2Par (parTens s s') = parTens (n := m) (fuse2Par s) s' := by
  have hL : ∀ a : Fin (m + 1), appCast (m + 1) n' (fuse2Sec ((appCast m n').symm (Fin.castAdd (n' + 1) a))) =
      Fin.castAdd (n' + 1) (fuse2Sec a) := by
    intro a
    apply Fin.ext
    simp only [appCast, finCongr_apply, Fin.val_cast, Fin.val_castAdd, fuse2Sec_val, finCongr_symm]
  have hR : ∀ b : Fin (n' + 1), appCast (m + 1) n' (fuse2Sec ((appCast m n').symm (Fin.natAdd (m + 1) b))) =
      Fin.natAdd (m + 2) b := by
    intro b
    apply Fin.ext
    simp only [appCast, finCongr_apply, Fin.val_cast, Fin.val_natAdd, fuse2Sec_val, finCongr_symm]
    split_ifs with h
    · omega
    · omega
  funext j k
  obtain ⟨J, rfl⟩ := (appCast m n').symm.surjective j
  obtain ⟨K, rfl⟩ := (appCast m n').symm.surjective k
  show parTens s s' (fuse2Sec _) (fuse2Sec _) = blockU (fuse2Par s) s' (appCast m n' ((appCast m n').symm J))
    (appCast m n' ((appCast m n').symm K))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold parTens
  refine Fin.addCases (fun a => ?_) (fun b => ?_) J <;> refine Fin.addCases (fun a' => ?_) (fun b' => ?_) K
  · rw [hL, hL, blockU_ll, blockU_ll]; rfl
  · rw [hL, hR, blockU_lr, blockU_lr]
  · rw [hR, hL, blockU_rl, blockU_rl]
  · rw [hR, hR, blockU_rr, blockU_rr]

theorem collapsedOn_parTens {m : ℕ} {s : Par (m + 2)} (hC : CollapsedOn s c01) (s' : Par (n' + 1)) :
    CollapsedOn (parTens (n := m + 1) s s') c01 := by
  have h0 : appCast (m + 1) n' (0 : Fin (n' + (m + 1) + 1 + 1)) = Fin.castAdd (n' + 1) 0 := Fin.ext rfl
  have h1 : appCast (m + 1) n' (1 : Fin (n' + (m + 1) + 1 + 1)) = Fin.castAdd (n' + 1) 1 := Fin.ext (by
    simp [appCast])
  have hmem : ∀ j ∈ (c01 : Finset (Fin (n' + (m + 1) + 1 + 1))), ∃ a ∈ (c01 : Finset (Fin (m + 2))),
      appCast (m + 1) n' j = Fin.castAdd (n' + 1) a := by
    intro j hj
    simp only [c01, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact ⟨0, by simp, h0⟩
    · exact ⟨1, by simp, h1⟩
  refine ⟨fun j hj k hk => ?_, fun j k hk k' hk' => ?_, fun k j hj j₀ hj₀ => ?_⟩
  · obtain ⟨a, ha, haj⟩ := hmem j hj
    obtain ⟨b, hb, hbk⟩ := hmem k hk
    show blockU s s' _ _ = 0
    rw [haj, hbk, blockU_ll]
    exact hC.zero a ha b hb
  · obtain ⟨a, ha, hak⟩ := hmem k hk
    obtain ⟨b, hb, hbk⟩ := hmem k' hk'
    show (blockU s s' _ _ : ℝ) = blockU s s' _ _
    rw [hak, hbk]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) (appCast (m + 1) n' j)
    · rw [blockU_ll, blockU_ll]; exact hC.sym c a ha b hb
    · rw [blockU_rl, blockU_rl]
  · obtain ⟨a, ha, haj⟩ := hmem j hj
    obtain ⟨b, hb, hbj⟩ := hmem j₀ hj₀
    show (blockU s s' _ _ : ℝ) = blockU s s' _ _
    rw [haj, hbj]
    refine Fin.addCases (fun c => ?_) (fun c => ?_) (appCast (m + 1) n' k)
    · rw [blockU_ll, blockU_ll]; exact hC.out c a ha b hb
    · rw [blockU_lr, blockU_lr]

variable {M M' : ℕ}

theorem preP_congr {n : ℕ} {e₁ e₂ : Fin (n + 1) → ℕ} (he : e₁ = e₂) (h₁ : gradeN n e₁ = M) (h₂ : gradeN n e₂ = M)
    (u : GL (Fin (M + 1)) ℂ) {x₁ : BStr fun b => e₁ b + 1} {x₂ : BStr fun b => e₂ b + 1} (hx : HEq x₁ x₂)
    (s : Par (n + 1)) : (⟨⟨n, e₁, h₁⟩, ((u, x₁), s)⟩ : PreP M) = ⟨⟨n, e₂, h₂⟩, ((u, x₂), s)⟩ := by
  subst he
  cases hx
  rfl

/-- **The tensor respects binary fusion in its first factor.** -/
theorem zRelP_tens_fuse_left (m : ℕ) (e : Fin (m + 2) → ℕ) (hM : gradeN (m + 1) e = M) (u : GL (Fin (M + 1)) ℂ)
    (x : BStr fun b => e b + 1) (s : Par (m + 2)) (hC : CollapsedOn s c01) (p' : PreP M') :
    ZRelP (M + 1 + M') (preTens ⟨⟨m, fuse2E e, (gradeN_fuse2 m e).trans hM⟩, ((u, fuse2Str x), fuse2Par s)⟩ p')
      (preTens ⟨⟨m + 1, e, hM⟩, ((u, x), s)⟩ p') := by
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := p'
  have hbig := ZRelP.fuse (n' + m + 1) (appE (m + 1) e e')
    (compTens (⟨m + 1, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M')).2.2
    (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u')) (appStr (m + 1) e e' x x') (parTens (n := m + 1) s s')
    (collapsedOn_parTens hC s')
  have hL : preTens (⟨⟨m, fuse2E e, (gradeN_fuse2 m e).trans hM⟩, ((u, fuse2Str x), fuse2Par s)⟩ : PreP M)
      (⟨⟨n', e', hM'⟩, ((u', x'), s')⟩ : PreP M') =
      ⟨⟨n' + m + 1, fuse2E (appE (m + 1) e e'), (gradeN_fuse2 (n' + m + 1) (appE (m + 1) e e')).trans
        (compTens (⟨m + 1, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M')).2.2⟩,
        ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u'), fuse2Str (appStr (m + 1) e e' x x')),
          fuse2Par (parTens (n := m + 1) s s'))⟩ := by
    show (⟨⟨n' + m + 1, appE m (fuse2E e) e', _⟩, ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u'),
      appStr m (fuse2E e) e' (fuse2Str x) x'), parTens (n := m) (fuse2Par s) s')⟩ : PreP (M + 1 + M')) = _
    rw [fuse2Par_parTens]
    exact (preP_congr (fuse2E_appE m e e') _ _ _ (fuse2Str_appStr m e e' x x') _).symm
  rw [hL]
  exact hbig

end StableAdams.ArithmeticFractureSquare.Coherent
