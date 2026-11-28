module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.CubeFamilySplit
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.SwapCoordinates
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.PositiveQuotient
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `b`-law of the tensor of the positive pre-space

* `offN_app_left`, `offN_app_right`, **`concatIdx_app_left`**, **`concatIdx_app_right`**: the concatenation
  coordinates of a juxtaposition (`appE`) are those of the first string followed by those of the second
  (position argument, `concatIdx_val`, `concatIdx_eq_of_val`);
* **`flat_app`**: the flattened block vector of a juxtaposition, in its concatenation coordinates, is the `Fin.append`
  of the flattened split vectors (`appSplit`) in theirs;
* `trInvN_blockGL`, `mulVec_blockMat`, `splitFin`, `splitFin_append`: the block-sum frame;
* `bForm`, `bN_eq_bForm`: the leg `b` as a function of the cube family;
* **`bPreP_tens`**: the leg `b` is strictly multiplicative — splitting the coordinates of `b (p ⊗ p')` gives the smash
  pair `b p ∧ b p'` (`cubeF_app_split`).
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n' : ℕ}

theorem offN_app_left : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n + 1)),
    offN (n' + n + 1) (appE n e e') ((appCast n n').symm (Fin.castAdd (n' + 1) b)) = offN n e b
  | 0, e, e', b => by
    have hb : b = 0 := Fin.fin_one_eq_zero b
    subst hb
    have h0 : (appCast 0 n').symm (Fin.castAdd (n' + 1) (0 : Fin 1)) = 0 := Fin.ext rfl
    rw [h0, offN_zero, offN_zero]
  | n + 1, e, e', b => by
    induction b using Fin.cases with
    | zero =>
      have h0 : (appCast (n + 1) n').symm (Fin.castAdd (n' + 1) (0 : Fin (n + 2))) = 0 := Fin.ext rfl
      rw [h0, offN_zero, offN_zero]
    | succ c =>
      have h1 : (appCast (n + 1) n').symm (Fin.castAdd (n' + 1) c.succ) =
          ((appCast n n').symm (Fin.castAdd (n' + 1) c)).succ := Fin.ext rfl
      rw [h1]
      show e 0 + 1 + offN (n' + n + 1) (appE n (Fin.tail e) e') ((appCast n n').symm (Fin.castAdd (n' + 1) c)) =
        e 0 + 1 + offN n (Fin.tail e) c
      rw [offN_app_left n (Fin.tail e) e' c]

theorem offN_app_right : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n' + 1)),
    offN (n' + n + 1) (appE n e e') ((appCast n n').symm (Fin.natAdd (n + 1) b)) = gradeN n e + 1 + offN n' e' b
  | 0, e, e', b => by
    have h0 : (appCast 0 n').symm (Fin.natAdd 1 b) = b.succ := Fin.ext (by simp [appCast])
    rw [h0]
    rfl
  | n + 1, e, e', b => by
    have h1 : (appCast (n + 1) n').symm (Fin.natAdd (n + 2) b) = ((appCast n n').symm (Fin.natAdd (n + 1) b)).succ :=
      Fin.ext (by simp [appCast]; omega)
    rw [h1]
    show e 0 + 1 + offN (n' + n + 1) (appE n (Fin.tail e) e') ((appCast n n').symm (Fin.natAdd (n + 1) b)) =
      e 0 + 1 + gradeN n (Fin.tail e) + 1 + offN n' e' b
    rw [offN_app_right n (Fin.tail e) e' b]
    omega

variable {n : ℕ}

theorem appHc (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) :
    gradeN n e + 1 + (gradeN n' e' + 1) = gradeN (n' + n + 1) (appE n e e') + 1 := by
  rw [gradeN_app]
  omega

theorem appDimL' (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n + 1)) :
    e b + 1 = appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) b)) + 1 := by
  rw [appE_left]

theorem appDimR' (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (b : Fin (n' + 1)) :
    e' b + 1 = appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) b)) + 1 := by
  rw [appE_right]

/-- **The concatenation coordinates of a juxtaposition, left part.** -/
theorem concatIdx_app_left (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (i : Fin (gradeN n e + 1)) :
    concatIdx (n' + n + 1) (appE n e e') (Fin.cast (appHc e e') (Fin.castAdd (gradeN n' e' + 1) i)) =
      ⟨(appCast n n').symm (Fin.castAdd (n' + 1) (concatIdx n e i).1),
        Fin.cast (appDimL' e e' (concatIdx n e i).1) (concatIdx n e i).2⟩ := by
  apply concatIdx_eq_of_val
  rw [concatIdx_val, Fin.val_cast]
  show (i : ℕ) = offN (n' + n + 1) (appE n e e') ((appCast n n').symm (Fin.castAdd (n' + 1) (concatIdx n e i).1)) +
    ((concatIdx n e i).2 : ℕ)
  rw [offN_app_left, concatIdx_val]

/-- **The concatenation coordinates of a juxtaposition, right part.** -/
theorem concatIdx_app_right (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (j : Fin (gradeN n' e' + 1)) :
    concatIdx (n' + n + 1) (appE n e e') (Fin.cast (appHc e e') (Fin.natAdd (gradeN n e + 1) j)) =
      ⟨(appCast n n').symm (Fin.natAdd (n + 1) (concatIdx n' e' j).1),
        Fin.cast (appDimR' e e' (concatIdx n' e' j).1) (concatIdx n' e' j).2⟩ := by
  apply concatIdx_eq_of_val
  rw [concatIdx_val, Fin.val_cast]
  show gradeN n e + 1 + (j : ℕ) = offN (n' + n + 1) (appE n e e')
    ((appCast n n').symm (Fin.natAdd (n + 1) (concatIdx n' e' j).1)) + ((concatIdx n' e' j).2 : ℕ)
  rw [offN_app_right]
  have := concatIdx_val n' e' j
  omega

variable {M M' : ℕ}

/-- **The flattened block vector of a juxtaposition is the `Fin.append` of the split ones.** -/
theorem flat_app (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (hM : gradeN n e = M) (hM' : gradeN n' e' = M')
    (w : BVec fun b => appE n e e' b + 1) :
    (flatH (fun b => appE n e e' b + 1) w ∘ (epsP (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M'))).symm :
      Fin (M + 1 + (M' + 1)) → ℂ) =
      Fin.append (flatH (fun b => e b + 1) (appSplit e e' w).1 ∘ (epsP (⟨n, e, hM⟩ : CompP M)).symm)
        (flatH (fun b => e' b + 1) (appSplit e e' w).2 ∘ (epsP (⟨n', e', hM'⟩ : CompP M')).symm) := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · rw [Fin.append_left]
    show flatH _ w (concatIdx (n' + n + 1) (appE n e e')
      (Fin.cast (appHc e e') (Fin.castAdd (gradeN n' e' + 1) ((finCongr (congrArg (· + 1) hM)).symm i)))) = _
    rw [concatIdx_app_left]
    rfl
  · rw [Fin.append_right]
    have hk : (Fin.cast (appHc e e') (Fin.natAdd (gradeN n e + 1) ((finCongr (congrArg (· + 1) hM')).symm j)) :
        Fin (gradeN (n' + n + 1) (appE n e e') + 1)) =
        (finCongr (congrArg (· + 1) (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M')).2.2)).symm
          (Fin.natAdd (M + 1) j) := Fin.ext (by simp [hM])
    show flatH _ w (cIdx (n' + n + 1) (appE n e e')
      ((finCongr (congrArg (· + 1) (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M')).2.2)).symm
        (Fin.natAdd (M + 1) j))) = _
    rw [← hk]
    show flatH _ w (concatIdx (n' + n + 1) (appE n e e')
      (Fin.cast (appHc e e') (Fin.natAdd (gradeN n e + 1) ((finCongr (congrArg (· + 1) hM')).symm j)))) = _
    rw [concatIdx_app_right]
    rfl

theorem trInvN_blockGL {a b : ℕ} (u : GL (Fin a) ℂ) (u' : GL (Fin b) ℂ) :
    trInvN (StableAdams.AlgebraicPermutativeCategories.blockGL (i := a) (j := b) (u, u')) =
      StableAdams.AlgebraicPermutativeCategories.blockGL (i := a) (j := b) (trInvN u, trInvN u') := by
  apply Units.ext
  show (StableAdams.AlgebraicPermutativeCategories.blockMat ((u⁻¹ : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ)
      ((u'⁻¹ : GL (Fin b) ℂ) : Matrix (Fin b) (Fin b) ℂ))ᵀ =
    StableAdams.AlgebraicPermutativeCategories.blockMat ((u⁻¹ : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ)ᵀ
      ((u'⁻¹ : GL (Fin b) ℂ) : Matrix (Fin b) (Fin b) ℂ)ᵀ
  exact StableAdams.ArithmeticFractureSquare.Coherent.blockMat_transpose _ _

theorem mulVec_blockMat {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℂ) (B : Matrix (Fin b) (Fin b) ℂ) (v : Fin a → ℂ)
    (v' : Fin b → ℂ) : StableAdams.AlgebraicPermutativeCategories.blockMat A B *ᵥ Fin.append v v' = Fin.append (A *ᵥ v) (B *ᵥ v') := by
  unfold StableAdams.AlgebraicPermutativeCategories.blockMat
  rw [Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  have h1 : Fin.append v v' ∘ finSumFinEquiv = Sum.elim v v' := by
    funext p
    rcases p with p | p <;> simp
  rw [h1, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, add_zero, zero_add]
  funext k
  refine Fin.addCases (motive := fun k => (Sum.elim (A *ᵥ v) (B *ᵥ v') ∘ finSumFinEquiv.symm) k =
    Fin.append (A *ᵥ v) (B *ᵥ v') k) (fun p => ?_) (fun p => ?_) k <;> simp

/-- The coordinate splitting of `ℂ^{a + b}`. -/
def splitFin {a b : ℕ} (v : Fin (a + b) → ℂ) : (Fin a → ℂ) × (Fin b → ℂ) :=
  (fun i => v (Fin.castAdd b i), fun j => v (Fin.natAdd a j))

theorem splitFin_append {a b : ℕ} (v : Fin a → ℂ) (v' : Fin b → ℂ) : splitFin (Fin.append v v') = (v, v') := by
  ext i <;> simp [splitFin]

/-- The leg `b` as a function of the cube family. -/
def bForm {m N : ℕ} (d : Fin m → ℕ) (ε : Lam d ≃ Fin N) (u : GL (Fin N) ℂ) (c : OnePoint (BVec d)) :
    OnePoint (Fin N → ℂ) :=
  compactAct (trInvN u) ((reVec ε).onePointCongr ((flatH d).onePointCongr c))

theorem bN_eq_bForm {m N : ℕ} {d : Fin m → ℕ} (ε : Lam d ≃ Fin N) (s : Par m) (u : GL (Fin N) ℂ) (x : BStr d) :
    bN ε s (u, x) = bForm d ε u (cubeF d (x, s)) := rfl

theorem smashProd_eq_coe {U W : Type*} {c : OnePoint U} {c' : OnePoint W} {v : U × W}
    (h : smashProd c c' = (v : OnePoint (U × W))) : c = (v.1 : OnePoint U) ∧ c' = (v.2 : OnePoint W) := by
  induction c using OnePoint.rec with
  | infty => rw [smashProd_infty_left] at h; exact absurd h (OnePoint.infty_ne_coe _)
  | coe a =>
    induction c' using OnePoint.rec with
    | infty => rw [smashProd_infty_right] at h; exact absurd h (OnePoint.infty_ne_coe _)
    | coe b =>
      rw [smashProd_coe] at h
      have := OnePoint.coe_injective h
      subst this
      exact ⟨rfl, rfl⟩

theorem smashProd_eq_infty {U W : Type*} {c : OnePoint U} {c' : OnePoint W} (h : smashProd c c' = OnePoint.infty) :
    c = OnePoint.infty ∨ c' = OnePoint.infty := by
  induction c using OnePoint.rec with
  | infty => exact Or.inl rfl
  | coe a =>
    induction c' using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe b => rw [smashProd_coe] at h; exact absurd h (OnePoint.coe_ne_infty _)

/-- **The leg `b` is strictly multiplicative.** -/
theorem bPreP_tens (p : PreP M) (p' : PreP M') :
    OnePoint.map (splitFin (a := M + 1) (b := M' + 1)) (bPreP (preTens p p')) = smashProd (bPreP p) (bPreP p') := by
  obtain ⟨⟨n, e, hM⟩, ⟨⟨u, x⟩, s⟩⟩ := p
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := p'
  show OnePoint.map (splitFin (a := M + 1) (b := M' + 1)) (bForm _ (epsP (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M')))
      (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u'))
      (cubeF (fun b => appE n e e' b + 1) (appStr n e e' x x', parTens s s'))) =
    smashProd (bForm _ (epsP (⟨n, e, hM⟩ : CompP M)) u (cubeF (fun b => e b + 1) (x, s)))
      (bForm _ (epsP (⟨n', e', hM'⟩ : CompP M')) u' (cubeF (fun b => e' b + 1) (x', s')))
  have hsp := cubeF_app_split e e' x x' s s'
  generalize cubeF (fun b => appE n e e' b + 1) (appStr n e e' x x', parTens s s') = C at hsp ⊢
  induction C using OnePoint.rec with
  | infty =>
    rcases smashProd_eq_infty hsp.symm with h | h
    · rw [h]
      exact (smashProd_infty_left _).symm
    · rw [h]
      exact (smashProd_infty_right _).symm
  | coe w =>
    obtain ⟨h1, h2⟩ := smashProd_eq_coe hsp.symm
    rw [h1, h2]
    show (OnePoint.some (splitFin (a := M + 1) (b := M' + 1)
        (((trInvN (StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (u, u')) : GL (Fin (M + 1 + (M' + 1))) ℂ) :
          Matrix (Fin (M + 1 + (M' + 1))) (Fin (M + 1 + (M' + 1))) ℂ) *ᵥ
          (flatH _ w ∘ (epsP (compTens (⟨n, e, hM⟩ : CompP M) (⟨n', e', hM'⟩ : CompP M'))).symm))) :
          OnePoint ((Fin (M + 1) → ℂ) × (Fin (M' + 1) → ℂ))) =
      smashProd (OnePoint.some (((trInvN u : GL (Fin (M + 1)) ℂ) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) *ᵥ
          (flatH _ (appSplit e e' w).1 ∘ (epsP (⟨n, e, hM⟩ : CompP M)).symm)))
        (OnePoint.some (((trInvN u' : GL (Fin (M' + 1)) ℂ) : Matrix (Fin (M' + 1)) (Fin (M' + 1)) ℂ) *ᵥ
          (flatH _ (appSplit e e' w).2 ∘ (epsP (⟨n', e', hM'⟩ : CompP M')).symm)))
    rw [flat_app e e' hM hM' w, trInvN_blockGL]
    erw [mulVec_blockMat, splitFin_append, smashProd_coe]

end StableAdams.ArithmeticFractureSquare.Coherent
