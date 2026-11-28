module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.PreSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.PreSpace
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The juxtaposed cube family in `Fin.append` form

The juxtaposed block string (`appStr`) is indexed by `Fin (n' + n + 2)`, the split form of `cubeF_split`
by `Fin ((n + 1) + (n' + 1))`. This file identifies the two:

* `appCast_symm_val`: the identification `appCast` preserves positions;
* **`appE_left`**, **`appE_right`**, **`appStr_left`**, **`appStr_right`**: the left blocks of a juxtaposition are
  the blocks of the first string and the right blocks those of the second;
* `appD`, `appDim`, `appXD`: the `Fin.append` dims of a juxtaposition and the juxtaposed string transported to them;
* `appPsi`: the coordinate reindexing;
* **`cubeF_app_D`**: the cube family of the juxtaposition (`parTens`) is the `Fin.append`-form cube family at
  the block cube parameter `blockU s s'`, read through `appPsi` (`cubeF_fuse_idx`).
-/

open unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n' : ℕ}

theorem appCast_symm_val (n : ℕ) (k : Fin (n + 1 + (n' + 1))) : (((appCast n n').symm k : Fin (n' + n + 1 + 1)) : ℕ) = k :=
  rfl

theorem appE_left : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (i : Fin (n + 1)),
    appE n e e' ((appCast n n').symm (Fin.castAdd (n' + 1) i)) = e i
  | 0, e, e', i => by
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have h0 : (appCast 0 n').symm (Fin.castAdd (n' + 1) (0 : Fin 1)) = 0 := Fin.ext rfl
    rw [h0]
    rfl
  | n + 1, e, e', i => by
    induction i using Fin.cases with
    | zero =>
      have h0 : (appCast (n + 1) n').symm (Fin.castAdd (n' + 1) (0 : Fin (n + 2))) = 0 := Fin.ext rfl
      rw [h0]
      rfl
    | succ i =>
      have h1 : (appCast (n + 1) n').symm (Fin.castAdd (n' + 1) i.succ) =
          ((appCast n n').symm (Fin.castAdd (n' + 1) i)).succ := Fin.ext rfl
      rw [h1]
      exact appE_left n (Fin.tail e) e' i

theorem appE_right : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (j : Fin (n' + 1)),
    appE n e e' ((appCast n n').symm (Fin.natAdd (n + 1) j)) = e' j
  | 0, e, e', j => by
    have h0 : (appCast 0 n').symm (Fin.natAdd 1 j) = j.succ := Fin.ext (by simp [appCast])
    rw [h0]
    rfl
  | n + 1, e, e', j => by
    have h1 : (appCast (n + 1) n').symm (Fin.natAdd (n + 2) j) = ((appCast n n').symm (Fin.natAdd (n + 1) j)).succ :=
      Fin.ext (by simp [appCast]; omega)
    rw [h1]
    exact appE_right n (Fin.tail e) e' j

theorem appStr_left : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (i : Fin (n + 1)),
    HEq (appStr n e e' x x' ((appCast n n').symm (Fin.castAdd (n' + 1) i))) (x i)
  | 0, e, e', x, x', i => by
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    have h0 : (appCast 0 n').symm (Fin.castAdd (n' + 1) (0 : Fin 1)) = 0 := Fin.ext rfl
    rw [h0]
    rfl
  | n + 1, e, e', x, x', i => by
    induction i using Fin.cases with
    | zero =>
      have h0 : (appCast (n + 1) n').symm (Fin.castAdd (n' + 1) (0 : Fin (n + 2))) = 0 := Fin.ext rfl
      rw [h0]
      rfl
    | succ i =>
      have h1 : (appCast (n + 1) n').symm (Fin.castAdd (n' + 1) i.succ) =
          ((appCast n n').symm (Fin.castAdd (n' + 1) i)).succ := Fin.ext rfl
      rw [h1]
      exact appStr_left n (Fin.tail e) e' (fun b => x b.succ) x' i

theorem appStr_right : ∀ (n : ℕ) (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (j : Fin (n' + 1)),
    HEq (appStr n e e' x x' ((appCast n n').symm (Fin.natAdd (n + 1) j))) (x' j)
  | 0, e, e', x, x', j => by
    have h0 : (appCast 0 n').symm (Fin.natAdd 1 j) = j.succ := Fin.ext (by simp [appCast])
    rw [h0]
    rfl
  | n + 1, e, e', x, x', j => by
    have h1 : (appCast (n + 1) n').symm (Fin.natAdd (n + 2) j) = ((appCast n n').symm (Fin.natAdd (n + 1) j)).succ :=
      Fin.ext (by simp [appCast]; omega)
    rw [h1]
    exact appStr_right n (Fin.tail e) e' (fun b => x b.succ) x' j

variable {n : ℕ}

/-- The `Fin.append` dims of a juxtaposition. -/
def appD (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) : Fin (n + 1 + (n' + 1)) → ℕ :=
  Fin.append (fun b => e b + 1) (fun b => e' b + 1)

theorem appDim (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (j : Fin (n + 1 + (n' + 1))) :
    appD e e' j = appE n e e' ((appCast n n').symm j) + 1 := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · rw [appD, Fin.append_left, appE_left]
  · rw [appD, Fin.append_right, appE_right]

/-- The juxtaposed string transported to the `Fin.append` dims. -/
def appXD (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) : BStr (appD e e') := fun j =>
  cast (congrArg (fun k => StableAdams.SimplicialSpaceRealization.MCone (iota k)) (appDim e e' j).symm)
    (appStr n e e' x x' ((appCast n n').symm j))

theorem appXD_heq (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (j : Fin (n + 1 + (n' + 1))) :
    HEq (appXD e e' x x' j) (appStr n e e' x x' ((appCast n n').symm j)) := cast_heq _ _

/-- The coordinate reindexing. -/
def appPsi (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (p : Σ j : Fin (n + 1 + (n' + 1)), Fin (appD e e' j)) :
    Σ b : Fin (n' + n + 1 + 1), Fin (appE n e e' b + 1) :=
  ⟨(appCast n n').symm p.1, Fin.cast (appDim e e' p.1) p.2⟩

/-- **The juxtaposed cube family in `Fin.append` form.** -/
theorem cubeF_app_D (e : Fin (n + 1) → ℕ) (e' : Fin (n' + 1) → ℕ) (x : BStr fun b => e b + 1)
    (x' : BStr fun b => e' b + 1) (s : Par (n + 1)) (s' : Par (n' + 1)) :
    OnePoint.map (fuseVec (appPsi e e')) (cubeF (fun b => appE n e e' b + 1) (appStr n e e' x x', parTens s s')) =
      cubeF (appD e e') (appXD e e' x x', blockU s s') := by
  have hr : ∀ j, (rad (appXD e e' x x' (appCast n n' j)) : ℝ) = rad (appStr n e e' x x' j) := by
    intro j
    refine (rad_cvec_of_heq (appDim e e' (appCast n n' j)) _ _ (appXD_heq e e' x x' _)).1.trans ?_
    exact congrArg (fun b => (rad (appStr n e e' x x' b) : ℝ)) ((appCast n n').symm_apply_apply j)
  refine cubeF_fuse_idx (parTens s s') (blockU s s') (appCast n n') (appStr n e e' x x') (appXD e e' x x')
    (fun j k => rfl) (appCast n n').surjective (fun j => (hr j).le) (fun j => ⟨j, rfl, hr j, Or.inl rfl⟩)
    (appPsi e e') (fun p => (appCast n n').apply_symm_apply p.1) (fun _ j' k => ?_)
  exact (rad_cvec_of_heq (appDim e e' j') _ _ (appXD_heq e e' x x' j')).2 k

end StableAdams.ArithmeticFractureSquare.Coherent
