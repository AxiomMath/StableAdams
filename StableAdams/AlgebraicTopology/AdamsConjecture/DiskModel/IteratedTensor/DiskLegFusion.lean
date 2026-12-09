module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegPreSpace
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Binary fusion and the leg `a`: associativity of the actual iterated `𝒟` tensor

Fusing the first two blocks of a positive block string into their actual realized tensor (every collapsed cluster
fusion is a composite of such binary fusions after relabelling):

* `fuse2E`, `fuse2X`, `fuse2Str`: the fused dims, realized blocks and block string;
* `gradeN_fuse2`: the total dimension is unchanged;
* **`tensN_fuse2`**: the actual iterated tensor of the fused blocks is the iterated tensor of the original blocks
  (`BlockPres.tXR_assoc`), as a heterogeneous equality across the grade identity;
* `aStr_fuse2`: the same for block strings (`aStr`);
* `castXr_heq`, `aPre_eq`: grade transport and the normal form of the leg `a`;
* **`aPre_fuse2`**: the leg `a` (`aPre`) of a string equals that of its binary fusion, at the same frame and
  for any cube parameters.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval
  Matrix

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n : ℕ}

/-- The fused dims. -/
def fuse2E (e : Fin (n + 2) → ℕ) : Fin (n + 1) → ℕ := Fin.cons (e 0 + 1 + e 1) fun i => e i.succ.succ

/-- The fused realized blocks. -/
def fuse2X {e : Fin (n + 2) → ℕ} (X : ∀ b, dglBlock.Xr (e b + 1)) : ∀ b, dglBlock.Xr (fuse2E e b + 1) :=
  Fin.cons (α := fun b => dglBlock.Xr (fuse2E e b + 1)) (dglBlock.tXR (e 0 + 1) (e 1 + 1) (X 0) (X 1))
    fun i => X i.succ.succ

/-- The fused block string. -/
def fuse2Str {e : Fin (n + 2) → ℕ} (x : BStr fun b => e b + 1) : BStr fun b => fuse2E e b + 1 :=
  Fin.cons (α := fun b => StableAdams.SimplicialSpaceRealization.MCone (iota (fuse2E e b + 1)))
    (xrMC (e 0 + 1 + e 1) (dglBlock.tXR (e 0 + 1) (e 1 + 1) ((xrMC (e 0)).symm (x 0)) ((xrMC (e 1)).symm (x 1))))
    fun i => x i.succ.succ

theorem gradeN_fuse2 : ∀ (n : ℕ) (e : Fin (n + 2) → ℕ), gradeN n (fuse2E e) = gradeN (n + 1) e
  | 0, _ => rfl
  | m + 1, e => by
    show e 0 + 1 + e 1 + 1 + gradeN m (fun i => e i.succ.succ) = e 0 + 1 + (e 1 + 1 + gradeN m (fun i => e i.succ.succ))
    omega

/-- **Binary fusion and the iterated tensor** (associativity of the actual realized tensor). -/
theorem tensN_fuse2 : ∀ (n : ℕ) (e : Fin (n + 2) → ℕ) (X : ∀ b, dglBlock.Xr (e b + 1)),
    HEq (tensN (n + 1) e X) (tensN n (fuse2E e) (fuse2X X))
  | 0, _, _ => HEq.rfl
  | m + 1, e, X => by
    show HEq (dglBlock.tXR (e 0 + 1) (e 1 + 1 + (gradeN m (fun i => e i.succ.succ) + 1)) (X 0)
        (dglBlock.tXR (e 1 + 1) (gradeN m (fun i => e i.succ.succ) + 1) (X 1)
          (tensN m (fun i => e i.succ.succ) fun i => X i.succ.succ)))
      (dglBlock.tXR (e 0 + 1 + (e 1 + 1)) (gradeN m (fun i => e i.succ.succ) + 1)
        (dglBlock.tXR (e 0 + 1) (e 1 + 1) (X 0) (X 1)) (tensN m (fun i => e i.succ.succ) fun i => X i.succ.succ))
    rw [← BlockPres.tXR_assoc (B := dglBlock)]
    exact eqRec_heq _ _

theorem aStr_fuse2 (e : Fin (n + 2) → ℕ) (x : BStr fun b => e b + 1) :
    HEq (aStr (n + 1) e x) (aStr n (fuse2E e) (fuse2Str x)) := by
  have hX : (fun b => (xrMC (fuse2E e b)).symm (fuse2Str x b)) = fuse2X fun b => (xrMC (e b)).symm (x b) := by
    funext b
    induction b using Fin.cases with
    | zero => exact Homeomorph.symm_apply_apply _ _
    | succ i => rfl
  unfold aStr
  rw [hX]
  exact tensN_fuse2 n e _

theorem castXr_heq {k₁ k₂ M : ℕ} (h₁ : k₁ = M) (h₂ : k₂ = M) (x₁ : dglBlock.Xr (k₁ + 1))
    (x₂ : dglBlock.Xr (k₂ + 1)) (h : HEq x₁ x₂) : castXr h₁ x₁ = castXr h₂ x₂ := by
  subst h₁
  subst h₂
  cases h
  rfl

variable {M : ℕ}

/-- The normal form of the leg `a`. -/
theorem aPre_eq (p : PreP M) :
    aPre p = dglBlock.actR (M + 1) (castXr p.1.2.2 (aStr p.1.1 p.1.2.1 p.2.1.2)) ((glPtMulEquiv (M + 1)).symm p.2.1.1⁻¹) :=
  castXr_actR p.1.2.2 _ _

/-- **The leg `a` is unchanged by binary fusion.** -/
theorem aPre_fuse2 (e : Fin (n + 2) → ℕ) (hM : gradeN (n + 1) e = M) (u : GL (Fin (M + 1)) ℂ)
    (x : BStr fun b => e b + 1) (s : Par (n + 2)) (s' : Par (n + 1)) :
    aPre ⟨⟨n + 1, e, hM⟩, ((u, x), s)⟩ =
      aPre ⟨⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩, ((u, fuse2Str x), s')⟩ := by
  rw [aPre_eq, aPre_eq]
  congr 1
  exact castXr_heq _ _ _ _ (aStr_fuse2 e x)

end StableAdams.ArithmeticFractureSquare.Coherent
