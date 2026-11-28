module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.BlockStringTensor
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Relabelling
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Juxtaposition of positive block strings and the actual iterated tensor

The tensor of the GL-side face-fusion object juxtaposes block strings. To keep every block evaluation definitional
the juxtaposition is built by `Fin.cons` recursion on the first string, with `n' + n + 1 + 1` blocks:

* `appE`, `appX`, `appStr`: the juxtaposed dims, realized blocks and block strings;
* **`gradeN_app`**: the total dimension of a juxtaposition, `gradeN (appE e e') = gradeN e + 1 + gradeN e'`;
* **`tensN_app`**: the actual iterated tensor of a juxtaposition is the realized tensor of the two iterated tensors
  (`BlockPres.tXR_assoc`), as a heterogeneous equality across the grade identity;
* **`aStr_app`**: the same for block strings (`aStr`).
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n' : ℕ}

/-- The juxtaposed dims. -/
def appE : (n : ℕ) → (Fin (n + 1) → ℕ) → (Fin (n' + 1) → ℕ) → Fin (n' + n + 1 + 1) → ℕ
  | 0, e, e' => Fin.cons (e 0) e'
  | n + 1, e, e' => Fin.cons (e 0) (appE n (Fin.tail e) e')

/-- The juxtaposed realized blocks. -/
def appX : (n : ℕ) → (e : Fin (n + 1) → ℕ) → (e' : Fin (n' + 1) → ℕ) → (∀ b, dglBlock.Xr (e b + 1)) →
    (∀ b, dglBlock.Xr (e' b + 1)) → ∀ b, dglBlock.Xr (appE n e e' b + 1)
  | 0, _, _, X, X' => Fin.cons (α := fun b => dglBlock.Xr (appE 0 _ _ b + 1)) (X 0) X'
  | n + 1, e, e', X, X' => Fin.cons (α := fun b => dglBlock.Xr (appE (n + 1) e e' b + 1)) (X 0)
      (appX n (Fin.tail e) e' (fun b => X b.succ) X')

/-- The juxtaposed block strings. -/
def appStr : (n : ℕ) → (e : Fin (n + 1) → ℕ) → (e' : Fin (n' + 1) → ℕ) → (BStr fun b => e b + 1) →
    (BStr fun b => e' b + 1) → BStr fun b => appE n e e' b + 1
  | 0, _, _, x, x' => Fin.cons (α := fun b => StableAdams.SimplicialSpaceRealization.MCone (iota (appE 0 _ _ b + 1))) (x 0) x'
  | n + 1, e, e', x, x' => Fin.cons (α := fun b => StableAdams.SimplicialSpaceRealization.MCone (iota (appE (n + 1) e e' b + 1))) (x 0)
      (appStr n (Fin.tail e) e' (fun b => x b.succ) x')

/-- **The total dimension of a juxtaposition.** -/
theorem gradeN_app : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ),
    gradeN (n' + n + 1) (appE n e e') = gradeN n e + 1 + gradeN n' e'
  | 0, e, e' => rfl
  | n + 1, e, e' => by
    show e 0 + 1 + gradeN (n' + n + 1) (appE n (Fin.tail e) e') = e 0 + 1 + gradeN n (Fin.tail e) + 1 + gradeN n' e'
    rw [gradeN_app n (Fin.tail e) e']
    omega

/-- Associativity of the realized tensor as a heterogeneous equality. -/
theorem tXR_assoc_heq (i j k : ℕ) (x : dglBlock.Xr i) (y : dglBlock.Xr j) (z : dglBlock.Xr k) :
    HEq (dglBlock.tXR i (j + k) x (dglBlock.tXR j k y z)) (dglBlock.tXR (i + j) k (dglBlock.tXR i j x y) z) := by
  rw [← BlockPres.tXR_assoc (B := dglBlock)]
  exact eqRec_heq _ _

/-- **The actual iterated tensor of a juxtaposition.** -/
theorem tensN_app : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (X : ∀ b, dglBlock.Xr (e b + 1))
    (X' : ∀ b, dglBlock.Xr (e' b + 1)),
    HEq (tensN (n' + n + 1) (appE n e e') (appX n e e' X X'))
      (dglBlock.tXR (gradeN n e + 1) (gradeN n' e' + 1) (tensN n e X) (tensN n' e' X'))
  | 0, e, e', X, X' => HEq.rfl
  | n + 1, e, e', X, X' => by
    show HEq (dglBlock.tXR (e 0 + 1) (gradeN (n' + n + 1) (appE n (Fin.tail e) e') + 1) (X 0)
      (tensN (n' + n + 1) (appE n (Fin.tail e) e') (appX n (Fin.tail e) e' (fun b => X b.succ) X')))
      (dglBlock.tXR (e 0 + 1 + (gradeN n (Fin.tail e) + 1)) (gradeN n' e' + 1)
        (dglBlock.tXR (e 0 + 1) (gradeN n (Fin.tail e) + 1) (X 0) (tensN n (Fin.tail e) fun b => X b.succ))
        (tensN n' e' X'))
    have ih := tensN_app n (Fin.tail e) e' (fun b => X b.succ) X'
    have s1 := heq_tXR2 (congrArg (· + 1) (gradeN_app n (Fin.tail e) e')) (X 0) ih
    exact s1.trans (tXR_assoc_heq (e 0 + 1) (gradeN n (Fin.tail e) + 1) (gradeN n' e' + 1) (X 0)
      (tensN n (Fin.tail e) fun b => X b.succ) (tensN n' e' X'))

theorem appX_xrMC : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1),
    (fun b => (xrMC (appE n e e' b)).symm (appStr n e e' x x' b)) =
      appX n e e' (fun b => (xrMC (e b)).symm (x b)) (fun b => (xrMC (e' b)).symm (x' b))
  | 0, e, e', x, x' => by
    funext b
    induction b using Fin.cases with
    | zero => rfl
    | succ c => rfl
  | n + 1, e, e', x, x' => by
    funext b
    induction b using Fin.cases with
    | zero => rfl
    | succ c =>
      exact congrFun (appX_xrMC n (Fin.tail e) e' (fun b => x b.succ) x') c

/-- **The actual iterated tensor of a juxtaposed block string.** -/
theorem aStr_app (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) :
    HEq (aStr (n' + n + 1) (appE n e e') (appStr n e e' x x'))
      (dglBlock.tXR (gradeN n e + 1) (gradeN n' e' + 1) (aStr n e x) (aStr n' e' x')) := by
  unfold aStr
  rw [appX_xrMC]
  exact tensN_app n e e' _ _

end StableAdams.ArithmeticFractureSquare.Coherent
