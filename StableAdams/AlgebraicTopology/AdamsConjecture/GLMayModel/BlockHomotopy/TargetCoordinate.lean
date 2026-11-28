module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.ConeCoordinate
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.Basic
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.CollapsedFace
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The block homotopy on one target coordinate

For block ranks `d : Fin k → ℕ` (rank zero allowed) and realized `(D, GL)` block objects `x b`:

* `flatInv`, **`flatHomeo`**: concatenation of block vectors is a homeomorphism; `continuous_mapFlat`;
* `tM`, `tC`: the one-edge leaf paths `{l} ⊆ univ` of block family;
* **`blkH k d x σ`**: actual block family `blockF` at the box parameter `σ`, flattened into graded sphere;
* **`blkH_zero`**: at `σ = 0` it is `sphD` of the ordered realized tensor of the blocks (minimum-radius
  normalization, `dXr_tensN_eq_blockF` shape, rank-zero blocks absorbed);
* **`blkH_one`**: at `σ = 1` it is iterated block smash `smashIt` of the blockwise `sphD`;
* **`continuous_blkH`**: joint continuity in the block objects and `σ`.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle unitInterval
open StableAdams.SimplicialSpaceRealization (MCone mcA mcBase)

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

/-- The inverse of the concatenation of block vectors. -/
def flatInv : ∀ (k : ℕ) (d : Fin k → ℕ), (Fin (rkSum k d) → ℂ) → ∀ b, Fin (d b) → ℂ
  | 0, _, _ => fun b => b.elim0
  | k + 1, d, v => Fin.cons (fun i => v (Fin.castAdd _ i))
      (flatInv k (fun t => d t.succ) fun i => v (Fin.natAdd (d 0) i))

theorem flatB_flatInv : ∀ (k : ℕ) (d : Fin k → ℕ) (v : Fin (rkSum k d) → ℂ), flatB k d (flatInv k d v) = v
  | 0, _, v => funext fun i => i.elim0
  | k + 1, d, v => by
    change Fin.append (Fin.cons (α := fun b => Fin (d b) → ℂ) _ _ 0) (flatB k (fun t => d t.succ)
      fun t => Fin.cons (α := fun b => Fin (d b) → ℂ) _ _ t.succ) = v
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [flatB_flatInv k (fun t => d t.succ)]
    exact Fin.append_castAdd_natAdd

theorem flatInv_flatB : ∀ (k : ℕ) (d : Fin k → ℕ) (w : ∀ b, Fin (d b) → ℂ), flatInv k d (flatB k d w) = w
  | 0, _, w => funext fun b => b.elim0
  | k + 1, d, w => by
    funext b
    refine Fin.cases ?_ (fun t => ?_) b
    · change Fin.cons (α := fun b => Fin (d b) → ℂ) _ _ 0 = w 0
      rw [Fin.cons_zero]
      funext i
      exact Fin.append_left _ _ i
    · change Fin.cons (α := fun b => Fin (d b) → ℂ) _ _ t.succ = w t.succ
      rw [Fin.cons_succ]
      have e : (fun i => flatB (k + 1) d w (Fin.natAdd (d 0) i)) = flatB k (fun t => d t.succ) (fun t => w t.succ) :=
        funext fun i => Fin.append_right _ _ i
      rw [e, flatInv_flatB k (fun t => d t.succ) (fun t => w t.succ)]

theorem continuous_flatB : ∀ (k : ℕ) (d : Fin k → ℕ), Continuous (flatB k d)
  | 0, _ => continuous_pi fun i => i.elim0
  | k + 1, d => by
    have h := continuous_flatB k (fun t => d t.succ)
    refine continuous_pi fun i => ?_
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have e : (fun w : ∀ b, Fin (d b) → ℂ => flatB (k + 1) d w (Fin.castAdd _ j)) = fun w => w 0 j :=
        funext fun w => Fin.append_left _ _ j
      rw [e]; exact (continuous_apply j).comp (continuous_apply 0)
    · have e : (fun w : ∀ b, Fin (d b) → ℂ => flatB (k + 1) d w (Fin.natAdd _ j)) =
          fun w => flatB k (fun t => d t.succ) (fun t => w t.succ) j :=
        funext fun w => Fin.append_right _ _ j
      rw [e]
      exact (continuous_apply j).comp (h.comp (continuous_pi fun t => continuous_apply t.succ))

theorem continuous_flatInv : ∀ (k : ℕ) (d : Fin k → ℕ), Continuous (flatInv k d)
  | 0, _ => continuous_pi fun b => b.elim0
  | k + 1, d => by
    refine Continuous.finCons ?_ ?_
    · exact continuous_pi fun i => continuous_apply _
    · exact (continuous_flatInv k (fun t => d t.succ)).comp (continuous_pi fun i => continuous_apply _)

/-- **Concatenation of block vectors is a homeomorphism.** -/
def flatHomeo (k : ℕ) (d : Fin k → ℕ) : (∀ b, Fin (d b) → ℂ) ≃ₜ (Fin (rkSum k d) → ℂ) where
  toFun := flatB k d
  invFun := flatInv k d
  left_inv := flatInv_flatB k d
  right_inv := flatB_flatInv k d
  continuous_toFun := continuous_flatB k d
  continuous_invFun := continuous_flatInv k d

theorem continuous_mapFlat (k : ℕ) (d : Fin k → ℕ) : Continuous (OnePoint.map (flatB k d)) :=
  (flatHomeo k d).onePointCongr.continuous

theorem continuous_toSph : ∀ N, Continuous (toSph N)
  | 0 => continuous_const
  | _ + 1 => continuous_id

theorem flatB_smul : ∀ (k : ℕ) (d : Fin k → ℕ) (c : ℂ) (w : ∀ b, Fin (d b) → ℂ),
    flatB k d (fun b => c • w b) = c • flatB k d w
  | 0, _, _, _ => funext fun i => i.elim0
  | k + 1, d, c, w => by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append _ _ (Fin.castAdd _ j) = c * Fin.append _ _ (Fin.castAdd _ j)
      rw [Fin.append_left, Fin.append_left]; rfl
    · change Fin.append _ _ (Fin.natAdd _ j) = c * Fin.append _ _ (Fin.natAdd _ j)
      rw [Fin.append_right, Fin.append_right, flatB_smul k (fun t => d t.succ) c (fun t => w t.succ)]; rfl

/-! ### The block family -/

/-- One edge on every leaf path. -/
abbrev tM (k : ℕ) : Fin k → ℕ := fun _ => 1

/-- The leaf paths `{l} ⊆ univ`. -/
def tC (k : ℕ) (l : Fin k) (i : Fin 2) : Finset (Fin k) := if i = 0 then {l} else Finset.univ

theorem tC_mem (k : ℕ) (l : Fin k) (i : Fin (tM k l + 1)) : l ∈ tC k l i := by
  unfold tC; split_ifs <;> simp

theorem tC_mono (k : ℕ) (l : Fin k) (i : Fin (tM k l)) : tC k l i.castSucc ⊆ tC k l i.succ := by
  unfold tC; split_ifs <;> simp_all

theorem tC_zero (k : ℕ) (l : Fin k) : tC k l 0 = {l} := rfl

theorem tC_root (k : ℕ) (l : Fin k) : tC k l (Fin.last (tM k l)) = Finset.univ := rfl

/-- The block cone string of block objects. -/
abbrev bstr (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)) : BStr d := fun b => xMC (d b) (x b)

/-- **The block homotopy on one target coordinate.** -/
def blkH (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)) (sg : I) : SphT (rkSum k d) :=
  toSph (rkSum k d) (OnePoint.map (flatB k d) (blockF d (tM k) (tC k) (tC_mem k) (bstr k d x, fun _ _ => sg)))

/-- **The `σ = 1` endpoint is iterated block smash of the blockwise `sphD`.** -/
theorem blkH_one (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)) :
    blkH k d x 1 = smashIt k d (fun b => sphD (d b) (x b)) := by
  by_cases h : ∃ b, (rad (xMC (d b) (x b)) : ℝ) = 0
  · rw [smashIt_sphD_zero k d x h, blkH, blockF, genFD_of_zero d _ h]
    exact toSph_infty _
  · push Not at h
    rw [smashIt_sphD_pos k d x h, blkH, blockF_one d (tM k) (tC k) (tC_mem k) (tC_mono k) (tC_zero k) h]
    rfl

theorem foldr_min_eq_inf : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ), (∀ b, f b ≤ 1) →
    (List.ofFn f).foldr min 1 = Finset.univ.inf' Finset.univ_nonempty f
  | 0, f, hf => by
    rw [List.ofFn_succ, List.foldr_cons, List.ofFn_zero, List.foldr_nil, min_eq_left (hf 0), inf'_one]
  | k + 1, f, hf => by
    rw [List.ofFn_succ, List.foldr_cons, foldr_min_eq_inf k (fun b => f b.succ) (fun b => hf b.succ),
      inf'_fin_succ]

/-- **The `σ = 0` endpoint is `sphD` of the ordered realized tensor of the blocks.** -/
theorem blkH_zero : ∀ (k : ℕ) (d : Fin k → ℕ) (x : ∀ b, dglBlock.Xr (d b)),
    blkH k d x 0 = sphD (rkSum k d) (rkWF k d x)
  | 0, _, _ => Subsingleton.elim (α := PUnit) _ _
  | k + 1, d, x => by
    rw [blkH, blockF_zero_gen d (tM (k + 1)) (tC (k + 1)) (tC_mem (k + 1)) (tC_root (k + 1)) (bstr (k + 1) d x)]
    by_cases h : ∃ b, (rad (xMC (d b) (x b)) : ℝ) = 0
    · simp only [bstr, h, ↓reduceIte]
      rw [sphD_rkWF_zero _ _ _ h]
      exact toSph_infty _
    · simp only [bstr, h, ↓reduceIte]
      push Not at h
      rw [sphD_rkWF_pos _ _ _ h, rad_rkWF, foldr_min_eq_inf k _ (fun b => rad_xMC_le _ _)]
      rw [show ∀ w : BVec d, OnePoint.map (flatB (k + 1) d) (w : OnePoint (BVec d)) =
          ((flatB (k + 1) d w : Fin (rkSum (k + 1) d) → ℂ) : OnePoint (Fin (rkSum (k + 1) d) → ℂ)) from fun w => rfl,
        flatB_smul, Complex.ofReal_inv]

/-- **Joint continuity of the block homotopy.** -/
theorem continuous_blkH (k : ℕ) (d : Fin k → ℕ) {T : Type*} [TopologicalSpace T]
    {x : T → ∀ b, dglBlock.Xr (d b)} (hx : ∀ b, Continuous fun t => xMC (d b) (x t b))
    {sg : T → I} (hsg : Continuous sg) :
    Continuous fun t => blkH k d (x t) (sg t) :=
  (continuous_toSph _).comp ((continuous_mapFlat k d).comp
    ((continuous_blockF d (tM k) (tC k) (tC_mem k) (tC_mono k) (tC_zero k)).comp
      ((continuous_pi hx).prodMk (continuous_pi fun _ => continuous_pi fun _ => hsg))))

end StableAdams.SectionedFibrationClassification.FracQ
