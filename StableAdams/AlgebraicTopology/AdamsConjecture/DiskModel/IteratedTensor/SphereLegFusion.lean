module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegFusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.CollapsedCluster
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.RadiusConeVector
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Binary fusion and the leg `b`: concatenation coordinates and the cube family

For the binary fusion of the first two blocks of a positive block string:

* `fuse2Idx`, `fuse2Sec`, `fuse2Par`: the index fusion `Fin (n + 2) → Fin (n + 1)`, its section and the fused cube
  parameter;
* `psi2`: the fusion coordinate map, the first fused block's coordinates splitting as the coordinates of the two
  original blocks;
* **`concatIdx_fuse2`**: the concatenation coordinates of the original string are those of the fused string followed by
  `psi2` (associativity of concatenation);
* `rel_of_collapsed`: on a collapsed cluster the parameter depends on indices only up to the cluster;
* **`cubeF_fuse2`**: the cube family of the fused string is that of the original string read through `psi2`, for every
  cube parameter collapsed on the first two blocks (the fused block being the actual realized tensor, `cubeF_fuse_idx`, `rad_xrMC_tXR`, `cvec_xrMC_tXR`);
* `fuse2Equiv`, `fuse2Equiv_apply`, `permGL_refl`: the fusion coordinate equivalence induced by the concatenation
  coordinate identifications is `psi2`, and the induced frame permutation is trivial;
* **`bN_fuse2`**: the `N`-framed comparison (`bN`) of a string equals that of its binary fusion, at the same
  frame (matching `aPre_fuse2` for the leg `a`).
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval
  Matrix

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {n : ℕ}

/-- The index fusion. -/
def fuse2Idx : Fin (n + 2) → Fin (n + 1) :=
  Fin.cases 0 fun j => Fin.cases (motive := fun _ => Fin (n + 1)) 0 Fin.succ j

/-- Its section. -/
def fuse2Sec : Fin (n + 1) → Fin (n + 2) := Fin.cases 0 fun i => i.succ.succ

/-- The fused cube parameter. -/
def fuse2Par (s : Par (n + 2)) : Par (n + 1) := fun j k => s (fuse2Sec j) (fuse2Sec k)

/-- The first two indices. -/
abbrev c01 : Finset (Fin (n + 2)) := {0, 1}

/-- The fusion coordinate map. -/
def psi2 (e : Fin (n + 2) → ℕ) (p : Σ b : Fin (n + 1), Fin (fuse2E e b + 1)) : Σ b : Fin (n + 2), Fin (e b + 1) :=
  Fin.cases (motive := fun b => Fin (fuse2E e b + 1) → Σ b : Fin (n + 2), Fin (e b + 1))
    (fun k => Fin.addCases (m := e 0 + 1) (n := e 1 + 1) (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
      (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) k)
    (fun i k => ⟨i.succ.succ, k⟩) p.1 p.2

/-- **The concatenation coordinates and binary fusion.** -/
theorem concatIdx_fuse2 : ∀ (n : ℕ) (e : Fin (n + 2) → ℕ) (k : Fin (gradeN n (fuse2E e) + 1)),
    concatIdx (n + 1) e (Fin.cast (congrArg (· + 1) (gradeN_fuse2 n e)) k) = psi2 e (concatIdx n (fuse2E e) k)
  | 0, e, k => by
    show concatIdx 1 e k = psi2 e ⟨0, k⟩
    refine Fin.addCases (m := e 0 + 1) (n := e 1 + 1)
      (motive := fun k : Fin (e 0 + 1 + (e 1 + 1)) => concatIdx 1 e k = psi2 e ⟨0, k⟩)
      (fun i => ?_) (fun i => ?_) k
    · exact (concatIdx_castAdd 0 e i).trans
        (Fin.addCases_left (motive := fun _ => Σ b : Fin 2, Fin (e b + 1)) (left := fun i => ⟨0, i⟩) (right := fun i => ⟨1, i⟩) i).symm
    · exact (concatIdx_natAdd 0 e i).trans
        (Fin.addCases_right (motive := fun _ => Σ b : Fin 2, Fin (e b + 1)) (left := fun i => ⟨0, i⟩) (right := fun i => ⟨1, i⟩) i).symm
  | m + 1, e, k => by
    refine Fin.addCases (m := fuse2E e 0 + 1) (n := gradeN m (Fin.tail (fuse2E e)) + 1)
      (motive := fun k : Fin (fuse2E e 0 + 1 + (gradeN m (Fin.tail (fuse2E e)) + 1)) =>
        concatIdx (m + 2) e (Fin.cast (congrArg (· + 1) (gradeN_fuse2 (m + 1) e)) k) =
          psi2 e (concatIdx (m + 1) (fuse2E e) k)) (fun l => ?_) (fun r => ?_) k
    · refine Eq.trans ?_ (congrArg (psi2 e) (concatIdx_castAdd m (fuse2E e) l).symm)
      refine Fin.addCases (m := e 0 + 1) (n := e 1 + 1)
        (motive := fun l : Fin (e 0 + 1 + (e 1 + 1)) =>
          concatIdx (m + 2) e (Fin.cast (congrArg (· + 1) (gradeN_fuse2 (m + 1) e))
            (Fin.castAdd (gradeN m (Fin.tail (fuse2E e)) + 1) l)) = psi2 e ⟨0, l⟩) (fun i => ?_) (fun j => ?_) l
      · calc concatIdx (m + 2) e (Fin.cast (congrArg (· + 1) (gradeN_fuse2 (m + 1) e))
              (Fin.castAdd (gradeN m (Fin.tail (fuse2E e)) + 1) (Fin.castAdd (e 1 + 1) i)))
            = concatIdx (m + 2) e (Fin.castAdd (gradeN (m + 1) (Fin.tail e) + 1) i) := congrArg _ (Fin.ext rfl)
          _ = ⟨0, i⟩ := concatIdx_castAdd (m + 1) e i
          _ = psi2 e ⟨0, Fin.castAdd (e 1 + 1) i⟩ :=
            (Fin.addCases_left (motive := fun _ => Σ b : Fin (m + 3), Fin (e b + 1))
              (left := fun i => ⟨0, i⟩) (right := fun i => ⟨1, i⟩) i).symm
      · calc concatIdx (m + 2) e (Fin.cast (congrArg (· + 1) (gradeN_fuse2 (m + 1) e))
              (Fin.castAdd (gradeN m (Fin.tail (fuse2E e)) + 1) (Fin.natAdd (e 0 + 1) j)))
            = concatIdx (m + 2) e (Fin.natAdd (e 0 + 1)
                (Fin.castAdd (gradeN m (Fin.tail (Fin.tail e)) + 1) j : Fin (gradeN (m + 1) (Fin.tail e) + 1))) :=
              congrArg _ (Fin.ext rfl)
          _ = ⟨(concatIdx (m + 1) (Fin.tail e) (Fin.castAdd (gradeN m (Fin.tail (Fin.tail e)) + 1) j)).1.succ,
                (concatIdx (m + 1) (Fin.tail e) (Fin.castAdd (gradeN m (Fin.tail (Fin.tail e)) + 1) j)).2⟩ :=
              concatIdx_natAdd (m + 1) e _
          _ = ⟨(0 : Fin (m + 2)).succ, j⟩ :=
              congrArg (fun p : Σ b : Fin (m + 2), Fin (Fin.tail e b + 1) =>
                (⟨p.1.succ, p.2⟩ : Σ b : Fin (m + 3), Fin (e b + 1))) (concatIdx_castAdd m (Fin.tail e) j)
          _ = psi2 e ⟨0, Fin.natAdd (e 0 + 1) j⟩ :=
            (Fin.addCases_right (motive := fun _ => Σ b : Fin (m + 3), Fin (e b + 1))
              (left := fun i => ⟨0, i⟩) (right := fun i => ⟨1, i⟩) j).symm
    · calc concatIdx (m + 2) e (Fin.cast (congrArg (· + 1) (gradeN_fuse2 (m + 1) e))
            (Fin.natAdd (fuse2E e 0 + 1) r))
          = concatIdx (m + 2) e (Fin.natAdd (e 0 + 1)
              (Fin.natAdd (e 1 + 1) r : Fin (gradeN (m + 1) (Fin.tail e) + 1))) :=
            congrArg _ (Fin.ext (by
              show e 0 + 1 + e 1 + 1 + (r : ℕ) = e 0 + 1 + (e 1 + 1 + (r : ℕ))
              omega))
        _ = ⟨(concatIdx (m + 1) (Fin.tail e) (Fin.natAdd (e 1 + 1) r)).1.succ,
              (concatIdx (m + 1) (Fin.tail e) (Fin.natAdd (e 1 + 1) r)).2⟩ := concatIdx_natAdd (m + 1) e _
        _ = ⟨(concatIdx m (Fin.tail (Fin.tail e)) r).1.succ.succ, (concatIdx m (Fin.tail (Fin.tail e)) r).2⟩ :=
            congrArg (fun p : Σ b : Fin (m + 2), Fin (Fin.tail e b + 1) =>
              (⟨p.1.succ, p.2⟩ : Σ b : Fin (m + 3), Fin (e b + 1))) (concatIdx_natAdd m (Fin.tail e) r)
        _ = psi2 e (concatIdx (m + 1) (fuse2E e) (Fin.natAdd (fuse2E e 0 + 1) r)) :=
            (congrArg (psi2 e) (concatIdx_natAdd m (fuse2E e) r)).symm

/-- On a collapsed cluster the parameter depends on indices only up to the cluster. -/
theorem rel_of_collapsed {m : ℕ} {s : Par m} {C : Finset (Fin m)} (hC : CollapsedOn s C) {a a' b b' : Fin m}
    (ha : a = a' ∨ (a ∈ C ∧ a' ∈ C)) (hb : b = b' ∨ (b ∈ C ∧ b' ∈ C)) : s a b = s a' b' := by
  rcases hb with rfl | ⟨hb, hb'⟩
  · rcases ha with rfl | ⟨ha, ha'⟩
    · rfl
    · exact Subtype.ext (hC.out b a ha a' ha')
  · rcases ha with rfl | ⟨ha, ha'⟩
    · exact Subtype.ext (hC.sym a b hb b' hb')
    · rw [hC.zero a ha b hb, hC.zero a' ha' b' hb']

theorem fuse2Sec_fuse2Idx (j : Fin (n + 2)) :
    fuse2Sec (fuse2Idx j) = j ∨ (fuse2Sec (fuse2Idx j) ∈ (c01 : Finset (Fin (n + 2))) ∧ j ∈ (c01 : Finset _)) := by
  induction j using Fin.cases with
  | zero => exact Or.inl rfl
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      refine Or.inr ⟨?_, ?_⟩
      · show (0 : Fin (n + 2)) ∈ (c01 : Finset (Fin (n + 2)))
        simp
      · show ((0 : Fin (n + 1)).succ : Fin (n + 2)) ∈ (c01 : Finset (Fin (n + 2)))
        simp
    | succ i => exact Or.inl rfl

lemma rad_fuse2Str0 (e : Fin (n + 2) → ℕ) (x : BStr fun b => e b + 1) :
    (rad (fuse2Str x 0) : ℝ) = min (rad (x 0) : ℝ) (rad (x 1) : ℝ) := by
  have h := rad_xrMC_tXR ((xrMC (e 0)).symm (x 0)) ((xrMC (e 1)).symm (x 1))
  erw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at h
  exact h

/-- **Binary fusion of the cube family.** -/
theorem cubeF_fuse2 (e : Fin (n + 2) → ℕ) (x : BStr fun b => e b + 1) (s : Par (n + 2))
    (hC : CollapsedOn s c01) :
    OnePoint.map (fuseVec (psi2 e)) (cubeF (fun b => e b + 1) (x, s)) =
      cubeF (fun b => fuse2E e b + 1) (fuse2Str x, fuse2Par s) := by
  have h0 : (0 : Fin (n + 2)) ∈ (c01 : Finset (Fin (n + 2))) := by simp
  have h1 : (1 : Fin (n + 2)) ∈ (c01 : Finset (Fin (n + 2))) := by simp
  refine cubeF_fuse_idx s (fuse2Par s) fuse2Idx x (fuse2Str x) (fun j k => ?_) (fun j' => ?_) (fun j => ?_)
    (fun j => ?_) (psi2 e) (fun p => ?_) (fun hpos j' k => ?_)
  · exact rel_of_collapsed hC (fuse2Sec_fuse2Idx j) (fuse2Sec_fuse2Idx k)
  · induction j' using Fin.cases with
    | zero => exact ⟨0, rfl⟩
    | succ i => exact ⟨i.succ.succ, rfl⟩
  · induction j using Fin.cases with
    | zero => show (rad (fuse2Str x 0) : ℝ) ≤ _; rw [rad_fuse2Str0]; exact min_le_left _ _
    | succ j =>
      induction j using Fin.cases with
      | zero => show (rad (fuse2Str x 0) : ℝ) ≤ _; rw [rad_fuse2Str0]; exact min_le_right _ _
      | succ i => exact le_rfl
  · have h1' : ((0 : Fin (n + 1)).succ : Fin (n + 2)) ∈ (c01 : Finset (Fin (n + 2))) := by simp
    have hm : ∀ j ∈ (c01 : Finset (Fin (n + 2))), fuse2Idx j = 0 → ∃ j₁, fuse2Idx j₁ = fuse2Idx j ∧
        (rad (fuse2Str x (fuse2Idx j₁)) : ℝ) = rad (x j₁) ∧ (j₁ = j ∨ (s j₁ j : ℝ) = 0) := by
      intro j hj hj0
      by_cases hr : (rad (x 0) : ℝ) ≤ rad (x 1)
      · refine ⟨0, hj0.symm ▸ rfl, ?_, Or.inr (by rw [hC.zero 0 h0 j hj]; rfl)⟩
        show (rad (fuse2Str x 0) : ℝ) = _
        rw [rad_fuse2Str0, min_eq_left hr]
      · refine ⟨(0 : Fin (n + 1)).succ, hj0.symm ▸ rfl, ?_, Or.inr (by rw [hC.zero _ h1' j hj]; rfl)⟩
        show (rad (fuse2Str x 0) : ℝ) = _
        rw [rad_fuse2Str0, min_eq_right (le_of_lt (lt_of_not_ge hr))]
        rfl
    induction j using Fin.cases with
    | zero => exact hm 0 h0 rfl
    | succ j =>
      induction j using Fin.cases with
      | zero => exact hm _ h1' rfl
      | succ i => exact ⟨i.succ.succ, rfl, rfl, Or.inl rfl⟩
  · obtain ⟨j', k⟩ := p
    revert k
    induction j' using Fin.cases with
    | zero =>
      intro k
      refine Fin.addCases (m := e 0 + 1) (n := e 1 + 1)
        (motive := fun k : Fin (e 0 + 1 + (e 1 + 1)) => fuse2Idx (psi2 e ⟨0, k⟩).1 = 0) (fun i => ?_) (fun i => ?_) k
      · show fuse2Idx (Fin.addCases (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
          (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) (Fin.castAdd (e 1 + 1) i)).1 = 0
        rw [Fin.addCases_left]
        rfl
      · show fuse2Idx (Fin.addCases (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
          (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) (Fin.natAdd (e 0 + 1) i)).1 = 0
        rw [Fin.addCases_right]
        rfl
    | succ i => intro k; rfl
  · revert k
    induction j' using Fin.cases with
    | zero =>
      intro k
      have hX0 : (rad (n := e 0 + 1) (xrMC (e 0) ((xrMC (e 0)).symm (x 0))) : ℝ) ≠ 0 := by
        erw [Homeomorph.apply_symm_apply]; exact hpos 0
      have hX1 : (rad (n := e 1 + 1) (xrMC (e 1) ((xrMC (e 1)).symm (x 1))) : ℝ) ≠ 0 := by
        erw [Homeomorph.apply_symm_apply]; exact hpos 1
      have hc := cvec_xrMC_tXR ((xrMC (e 0)).symm (x 0)) ((xrMC (e 1)).symm (x 1)) hX0 hX1
      erw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hc
      show cvec (n := e 0 + 1 + e 1 + 1) (fuse2Str x 0) k = _
      refine (congrFun hc k).trans ?_
      refine Fin.addCases (m := e 0 + 1) (n := e 1 + 1)
        (motive := fun k : Fin (e 0 + 1 + (e 1 + 1)) =>
          Fin.append (cvec (x 0)) (cvec (x 1)) k = cvec (x (psi2 e ⟨0, k⟩).1) (psi2 e ⟨0, k⟩).2)
        (fun i => ?_) (fun i => ?_) k
      · rw [Fin.append_left]
        show _ = cvec (x (Fin.addCases (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
          (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) (Fin.castAdd (e 1 + 1) i)).1)
          (Fin.addCases (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
          (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) (Fin.castAdd (e 1 + 1) i)).2
        rw [Fin.addCases_left]
      · rw [Fin.append_right]
        show _ = cvec (x (Fin.addCases (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
          (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) (Fin.natAdd (e 0 + 1) i)).1)
          (Fin.addCases (motive := fun _ => Σ b : Fin (n + 2), Fin (e b + 1))
          (fun i => ⟨0, i⟩) (fun i => ⟨1, i⟩) (Fin.natAdd (e 0 + 1) i)).2
        rw [Fin.addCases_right]
    | succ i => intro k; rfl

theorem permGL_refl {κ : Type*} [Fintype κ] [DecidableEq κ] : permGL (Equiv.refl κ) = 1 :=
  Units.ext (by
    show (Equiv.refl κ).toPEquiv.toMatrix = (1 : Matrix κ κ ℂ)
    rw [Equiv.toPEquiv_refl, PEquiv.toMatrix_refl])

variable {M : ℕ}

/-- The fusion coordinate equivalence of the concatenation coordinate identifications. -/
def fuse2Equiv (e : Fin (n + 2) → ℕ) (hM : gradeN (n + 1) e = M) :
    Lam (fun b => fuse2E e b + 1) ≃ Lam (fun b => e b + 1) :=
  (epsP (⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩ : CompP M)).trans (epsP (⟨n + 1, e, hM⟩ : CompP M)).symm

theorem fuse2Equiv_apply (e : Fin (n + 2) → ℕ) (hM : gradeN (n + 1) e = M) (p : Lam (fun b => fuse2E e b + 1)) :
    fuse2Equiv e hM p = psi2 e p := by
  show cIdx (n + 1) e (Fin.cast (congrArg (· + 1) hM).symm (Fin.cast (congrArg (· + 1) ((gradeN_fuse2 n e).trans hM))
    ((cIdx n (fuse2E e)).symm p))) = _
  rw [Fin.cast_cast]
  show concatIdx (n + 1) e (Fin.cast _ ((cIdx n (fuse2E e)).symm p)) = _
  rw [concatIdx_fuse2]
  show psi2 e (cIdx n (fuse2E e) ((cIdx n (fuse2E e)).symm p)) = _
  rw [Equiv.apply_symm_apply]

/-- **Binary fusion of the `N`-framed comparison at the same frame.** -/
theorem bN_fuse2 (e : Fin (n + 2) → ℕ) (hM : gradeN (n + 1) e = M) (u : GL (Fin (M + 1)) ℂ)
    (x : BStr fun b => e b + 1) (s : Par (n + 2)) (hC : CollapsedOn s c01) :
    bN (epsP (⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩ : CompP M)) (fuse2Par s) (u, fuse2Str x) =
      bN (epsP (⟨n + 1, e, hM⟩ : CompP M)) s (u, x) := by
  have hcube : OnePoint.map (fuseVec (fuse2Equiv e hM)) (cubeF (fun b => e b + 1) (x, s)) =
      cubeF (fun b => fuse2E e b + 1) (fuse2Str x, fuse2Par s) := by
    have hf : fuseVec (d := fun b => e b + 1) (d' := fun b => fuse2E e b + 1) (fuse2Equiv e hM) = fuseVec (psi2 e) :=
      funext fun v => funext fun j' => funext fun k => by
        show v (fuse2Equiv e hM ⟨j', k⟩).1 (fuse2Equiv e hM ⟨j', k⟩).2 = v (psi2 e ⟨j', k⟩).1 (psi2 e ⟨j', k⟩).2
        rw [fuse2Equiv_apply]
    rw [hf]
    exact cubeF_fuse2 e x s hC
  have h := bN_fuse (epsP (⟨n + 1, e, hM⟩ : CompP M)) (epsP (⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩ : CompP M))
    (fuse2Equiv e hM) s (fuse2Par s) x (fuse2Str x) hcube u
  have hπ : (epsP (⟨n + 1, e, hM⟩ : CompP M)).symm.trans ((fuse2Equiv e hM).symm.trans
      (epsP (⟨n, fuse2E e, (gradeN_fuse2 n e).trans hM⟩ : CompP M))) = Equiv.refl _ := by
    ext k
    simp [fuse2Equiv]
  rw [hπ, permGL_refl, mul_one] at h
  exact h

end StableAdams.ArithmeticFractureSquare.Coherent
