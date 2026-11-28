module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.BasepointRelation
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.UltrametricParameters
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.CubeFamilyAppend
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.FusionMove
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Associativity of the tensor of the positive face-fusion object

* `asB`, `asIdxA`, `asIdxB`, `asIdxC`, `as_index_cases`: the block-count identification of a triple juxtaposition and
  the three kinds of block index;
* `appE_assoc`, `appStr_assoc`, `parTens_ll/lr/rl/rr`, `parTens_assoc`: the juxtaposed dims, strings and cube
  parameters are associative (`appE`, `appStr`, `parTens`);
* `blockGL_assoc`: the block-sum frame is associative after the rank cast (`blockMat_assoc`);
* `preP_cast_blocks`, **`castP_preTens_assoc`**: `(p ⊗ q) ⊗ r`, transported to grade `M + 1 + (M' + 1 + M'')`, is
  literally `p ⊗ (q ⊗ r)`;
* **`tensB_assoc`**: associativity of the tensor of the pointed object.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n n' n'' : ℕ}

theorem asB (n n' n'' : ℕ) : n'' + n' + 1 + n + 1 = n'' + (n' + n + 1) + 1 := by omega

theorem asIdxA (b : Fin (n + 1)) :
    Fin.cast (congrArg (· + 1) (asB n n' n'')) ((appCast n (n'' + n' + 1)).symm (Fin.castAdd (n'' + n' + 1 + 1) b)) =
      (appCast (n' + n + 1) n'').symm (Fin.castAdd (n'' + 1) ((appCast n n').symm (Fin.castAdd (n' + 1) b))) :=
  Fin.ext (by simp [appCast])

theorem asIdxB (b : Fin (n' + 1)) :
    Fin.cast (congrArg (· + 1) (asB n n' n''))
        ((appCast n (n'' + n' + 1)).symm (Fin.natAdd (n + 1) ((appCast n' n'').symm (Fin.castAdd (n'' + 1) b)))) =
      (appCast (n' + n + 1) n'').symm (Fin.castAdd (n'' + 1) ((appCast n n').symm (Fin.natAdd (n + 1) b))) :=
  Fin.ext (by simp [appCast])

theorem asIdxC (c : Fin (n'' + 1)) :
    Fin.cast (congrArg (· + 1) (asB n n' n''))
        ((appCast n (n'' + n' + 1)).symm (Fin.natAdd (n + 1) ((appCast n' n'').symm (Fin.natAdd (n' + 1) c)))) =
      (appCast (n' + n + 1) n'').symm (Fin.natAdd (n' + n + 1 + 1) c) :=
  Fin.ext (by simp [appCast]; omega)

theorem as_index_cases (P : Fin (n'' + n' + 1 + n + 1 + 1) → Prop)
    (hA : ∀ b, P ((appCast n (n'' + n' + 1)).symm (Fin.castAdd (n'' + n' + 1 + 1) b)))
    (hB : ∀ b, P ((appCast n (n'' + n' + 1)).symm (Fin.natAdd (n + 1) ((appCast n' n'').symm (Fin.castAdd (n'' + 1) b)))))
    (hC : ∀ c, P ((appCast n (n'' + n' + 1)).symm (Fin.natAdd (n + 1) ((appCast n' n'').symm (Fin.natAdd (n' + 1) c)))))
    (k : Fin (n'' + n' + 1 + n + 1 + 1)) : P k := by
  obtain ⟨K, rfl⟩ := (appCast n (n'' + n' + 1)).symm.surjective k
  refine Fin.addCases hA (fun c => ?_) K
  obtain ⟨C, rfl⟩ := (appCast n' n'').symm.surjective c
  exact Fin.addCases hB hC C

theorem appE_assoc (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (e'' : Fin (n'' + 1) → ℕ) :
    appE (n' + n + 1) (appE n e e') e'' ∘ Fin.cast (congrArg (· + 1) (asB n n' n'')) = appE n e (appE n' e' e'') := by
  funext k
  refine as_index_cases (fun k => (appE (n' + n + 1) (appE n e e') e'' ∘ Fin.cast _) k = appE n e (appE n' e' e'') k)
    (fun b => ?_) (fun b => ?_) (fun c => ?_) k
  · rw [Function.comp_apply, asIdxA]
    simp only [appE_left]
  · rw [Function.comp_apply, asIdxB]
    simp only [appE_left, appE_right]
  · rw [Function.comp_apply, asIdxC]
    simp only [appE_right]

theorem appStr_assoc (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (e'' : Fin (n'' + 1) → ℕ)
    (x : BStr fun b => e b + 1) (x' : BStr fun b => e' b + 1) (x'' : BStr fun b => e'' b + 1) :
    HEq (fun b => appStr (n' + n + 1) (appE n e e') e'' (appStr n e e' x x') x''
        (Fin.cast (congrArg (· + 1) (asB n n' n'')) b))
      (appStr n e (appE n' e' e'') x (appStr n' e' e'' x' x'')) := by
  refine Function.hfunext rfl fun k k' hk => ?_
  cases hk
  refine as_index_cases (fun k => HEq (appStr (n' + n + 1) (appE n e e') e'' (appStr n e e' x x') x''
      (Fin.cast (congrArg (· + 1) (asB n n' n'')) k)) (appStr n e (appE n' e' e'') x (appStr n' e' e'' x' x'') k))
    (fun b => ?_) (fun b => ?_) (fun c => ?_) k
  · refine (congr_arg_heq (appStr (n' + n + 1) (appE n e e') e'' (appStr n e e' x x') x'') (asIdxA b)).trans ?_
    refine ((appStr_left (n' + n + 1) (appE n e e') e'' _ x'' _).trans (appStr_left n e e' x x' b)).trans ?_
    exact (appStr_left n e (appE n' e' e'') x _ b).symm
  · refine (congr_arg_heq (appStr (n' + n + 1) (appE n e e') e'' (appStr n e e' x x') x'') (asIdxB b)).trans ?_
    refine ((appStr_left (n' + n + 1) (appE n e e') e'' _ x'' _).trans (appStr_right n e e' x x' b)).trans ?_
    exact ((appStr_right n e (appE n' e' e'') x _ _).trans (appStr_left n' e' e'' x' x'' b)).symm
  · refine (congr_arg_heq (appStr (n' + n + 1) (appE n e e') e'' (appStr n e e' x x') x'') (asIdxC c)).trans ?_
    refine (appStr_right (n' + n + 1) (appE n e e') e'' _ x'' c).trans ?_
    exact ((appStr_right n e (appE n' e' e'') x _ _).trans (appStr_right n' e' e'' x' x'' c)).symm

theorem parTens_ll (s : Par (n + 1)) (s' : Par (n' + 1)) (a b : Fin (n + 1)) :
    parTens s s' ((appCast n n').symm (Fin.castAdd (n' + 1) a)) ((appCast n n').symm (Fin.castAdd (n' + 1) b)) =
      s a b := by
  show blockU s s' (appCast n n' _) (appCast n n' _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_ll]

theorem parTens_lr (s : Par (n + 1)) (s' : Par (n' + 1)) (a : Fin (n + 1)) (b : Fin (n' + 1)) :
    parTens s s' ((appCast n n').symm (Fin.castAdd (n' + 1) a)) ((appCast n n').symm (Fin.natAdd (n + 1) b)) = 1 := by
  show blockU s s' (appCast n n' _) (appCast n n' _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_lr]

theorem parTens_rl (s : Par (n + 1)) (s' : Par (n' + 1)) (a : Fin (n' + 1)) (b : Fin (n + 1)) :
    parTens s s' ((appCast n n').symm (Fin.natAdd (n + 1) a)) ((appCast n n').symm (Fin.castAdd (n' + 1) b)) = 1 := by
  show blockU s s' (appCast n n' _) (appCast n n' _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_rl]

theorem parTens_rr (s : Par (n + 1)) (s' : Par (n' + 1)) (a b : Fin (n' + 1)) :
    parTens s s' ((appCast n n').symm (Fin.natAdd (n + 1) a)) ((appCast n n').symm (Fin.natAdd (n + 1) b)) =
      s' a b := by
  show blockU s s' (appCast n n' _) (appCast n n' _) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, blockU_rr]

theorem parTens_assoc (s : Par (n + 1)) (s' : Par (n' + 1)) (s'' : Par (n'' + 1)) :
    (fun j k => parTens (parTens s s') s'' (Fin.cast (congrArg (· + 1) (asB n n' n'')) j)
      (Fin.cast (congrArg (· + 1) (asB n n' n'')) k)) = parTens s (parTens s' s'') := by
  funext j k
  refine as_index_cases (fun j => parTens (parTens s s') s'' (Fin.cast _ j) (Fin.cast _ k) =
      parTens s (parTens s' s'') j k) (fun a => ?_) (fun a => ?_) (fun a => ?_) j <;>
    refine as_index_cases (fun k => parTens (parTens s s') s'' (Fin.cast _ _) (Fin.cast _ k) =
      parTens s (parTens s' s'') _ k) (fun b => ?_) (fun b => ?_) (fun b => ?_) k <;>
    simp only [asIdxA, asIdxB, asIdxC, parTens_ll, parTens_lr, parTens_rl, parTens_rr]

variable {M M' M'' : ℕ}

theorem tens_assoc_grade (M M' M'' : ℕ) : M + 1 + M' + 1 + M'' = M + 1 + (M' + 1 + M'') := by omega

theorem blockGL_assoc (u : GL (Fin (M + 1)) ℂ) (u' : GL (Fin (M' + 1)) ℂ) (u'' : GL (Fin (M'' + 1)) ℂ) :
    reindexG (finCongr (congrArg (· + 1) (tens_assoc_grade M M' M''))).symm
        (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1 + (M' + 1)) (j := M'' + 1)
          (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u'), u'')) =
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1 + (M'' + 1))
        (u, StableAdams.AlgebraicPermutativeCategories.blockGL (i := M' + 1) (j := M'' + 1) (u', u'')) := by
  apply Units.ext
  exact StableAdams.AlgebraicPermutativeCategories.blockMat_assoc (u : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (u' : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) (u'' : Matrix (Fin (M'' + 1)) (Fin (M'' + 1)) ℂ)

theorem preP_cast_blocks {N m m' : ℕ} (h : m' = m) (e : Fin (m + 1) → ℕ) (hN : gradeN m e = N)
    (hN' : gradeN m' (e ∘ Fin.cast (congrArg (· + 1) h)) = N) (u : GL (Fin (N + 1)) ℂ) (x : BStr fun b => e b + 1)
    (s : Par (m + 1)) :
    (⟨⟨m, e, hN⟩, ((u, x), s)⟩ : PreP N) =
      ⟨⟨m', e ∘ Fin.cast (congrArg (· + 1) h), hN'⟩, ((u, fun b => x (Fin.cast (congrArg (· + 1) h) b)),
        fun j k => s (Fin.cast (congrArg (· + 1) h) j) (Fin.cast (congrArg (· + 1) h) k))⟩ := by
  subst h
  rfl

/-- **Associativity of the pre-space tensor.** -/
theorem castP_preTens_assoc (p : PreP M) (q : PreP M') (r : PreP M'') :
    castP (tens_assoc_grade M M' M'') (preTens (preTens p q) r) = preTens p (preTens q r) := by
  obtain ⟨⟨n, e, hM⟩, ⟨⟨u, x⟩, s⟩⟩ := p
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := q
  obtain ⟨⟨n'', e'', hM''⟩, ⟨⟨u'', x''⟩, s''⟩⟩ := r
  have hN' : gradeN (n'' + n' + 1 + n + 1) (appE (n' + n + 1) (appE n e e') e'' ∘
      Fin.cast (congrArg (· + 1) (asB n n' n''))) = M + 1 + (M' + 1 + M'') := by
    rw [appE_assoc, gradeN_app, gradeN_app, hM, hM', hM'']
  show (⟨⟨n'' + (n' + n + 1) + 1, appE (n' + n + 1) (appE n e e') e'', _⟩,
    ((reindexG (finCongr (congrArg (· + 1) (tens_assoc_grade M M' M''))).symm
      (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1 + (M' + 1)) (j := M'' + 1)
        (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u'), u'')),
      appStr (n' + n + 1) (appE n e e') e'' (appStr n e e' x x') x''), parTens (parTens s s') s'')⟩ :
      PreP (M + 1 + (M' + 1 + M''))) = _
  have hN : gradeN (n'' + (n' + n + 1) + 1) (appE (n' + n + 1) (appE n e e') e'') = M + 1 + (M' + 1 + M'') := by
    rw [gradeN_app, gradeN_app, hM, hM', hM'']
    omega
  rw [blockGL_assoc]
  refine (preP_cast_blocks (asB n n' n'') _ hN hN' _ _ _).trans ?_
  rw [parTens_assoc]
  exact preP_congr (appE_assoc e e' e'') _ _ _ (appStr_assoc e e' e'' x x' x'') _

/-- **Associativity of the tensor of the pointed object.** -/
theorem tensB_assoc (z : ZQB M) (z' : ZQB M') (z'' : ZQB M'') :
    castB (tens_assoc_grade M M' M'') (tensB (tensB z z') z'') = tensB z (tensB z' z'') := by
  induction z using Quot.ind with
  | mk p =>
    induction z' using Quot.ind with
    | mk q =>
      induction z'' using Quot.ind with
      | mk r => exact congrArg (Quot.mk _) (castP_preTens_assoc p q r)

end StableAdams.ArithmeticFractureSquare.Coherent
