module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Instances.Matrix
public import StableAdams.LinearAlgebra.Matrix.GeneralLinearGroup.Monomial
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units
import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Orientation and the compactified standard representation

The standard representation of `(Matrix ι ι ℂ)ˣ` on `ℂ^ι`, viewed as a real vector space, has real
determinant `|det A|² > 0`, so every element of `GL_ι` (hence of `N_ι`, `U(ι)`, `N_ι^c`) acts by an
orientation-preserving real-linear automorphism. The action extends to the one-point
compactification `OnePoint (ι → ℂ)`, fixing `∞`; it is an action by homeomorphisms, and the action
map `GL_ι × OnePoint (ι → ℂ) → OnePoint (ι → ℂ)` is jointly continuous.
-/

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory

open Matrix Topology Filter OnePoint

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-! ### Real determinant -/

/-! ### The action on `ℂ^ι` and its compactification -/

/-- `v ↦ a v` as a homeomorphism of `ℂ^ι`. -/
def vecHomeomorph (a : MatGL ι) : (ι → ℂ) ≃ₜ (ι → ℂ) where
  toFun v := (a : Matrix ι ι ℂ) *ᵥ v
  invFun v := ((a⁻¹ : MatGL ι) : Matrix ι ι ℂ) *ᵥ v
  left_inv v := by
    show ((a⁻¹ : MatGL ι) : Matrix ι ι ℂ) *ᵥ ((a : Matrix ι ι ℂ) *ᵥ v) = v
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  right_inv v := by
    show (a : Matrix ι ι ℂ) *ᵥ (((a⁻¹ : MatGL ι) : Matrix ι ι ℂ) *ᵥ v) = v
    rw [mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  continuous_toFun := continuous_const.matrix_mulVec continuous_id
  continuous_invFun := continuous_const.matrix_mulVec continuous_id

/-- The compactified standard representation: `a` acts on `OnePoint (ι → ℂ)` fixing `∞`. -/
def compactAct (a : MatGL ι) : OnePoint (ι → ℂ) ≃ₜ OnePoint (ι → ℂ) :=
  (vecHomeomorph a).onePointCongr

theorem compactAct_apply (a : MatGL ι) (x : OnePoint (ι → ℂ)) :
    compactAct a x = OnePoint.map (fun v => (a : Matrix ι ι ℂ) *ᵥ v) x := rfl

@[simp] theorem compactAct_infty (a : MatGL ι) : compactAct a ∞ = ∞ := rfl

@[simp] theorem compactAct_coe (a : MatGL ι) (v : ι → ℂ) :
    compactAct a (v : OnePoint (ι → ℂ)) = (((a : Matrix ι ι ℂ) *ᵥ v : ι → ℂ) : OnePoint (ι → ℂ)) :=
  rfl

theorem compactAct_one (x : OnePoint (ι → ℂ)) : compactAct 1 x = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => simp

theorem compactAct_mul (a b : MatGL ι) (x : OnePoint (ι → ℂ)) :
    compactAct (a * b) x = compactAct a (compactAct b x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v => simp [mulVec_mulVec]

/-- The compactified standard representation as a group action. -/
instance compactMulAction : MulAction (MatGL ι) (OnePoint (ι → ℂ)) where
  smul a x := compactAct a x
  one_smul := compactAct_one
  mul_smul := compactAct_mul

theorem compactSmul_def (a : MatGL ι) (x : OnePoint (ι → ℂ)) : a • x = compactAct a x := rfl

/-! ### Joint continuity -/

omit [DecidableEq ι] in
/-- A sup-norm bound: `‖A v‖ ≤ (Σ_{i,j} ‖A i j‖) ‖v‖`. -/
theorem norm_mulVec_le (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ‖A *ᵥ v‖ ≤ (∑ i, ∑ j, ‖A i j‖) * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  calc ‖(A *ᵥ v) i‖ = ‖∑ j, A i j * v j‖ := rfl
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖A i j‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)
    _ = (∑ j, ‖A i j‖) * ‖v‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ i, ∑ j, ‖A i j‖) * ‖v‖ := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => by positivity)
          (Finset.mem_univ i)) (norm_nonneg _)

/-- The entry-sum bound of the inverse. -/
def invBound (b : MatGL ι) : ℝ := ∑ i, ∑ j, ‖((b⁻¹ : MatGL ι) : Matrix ι ι ℂ) i j‖

theorem continuous_invBound : Continuous (invBound (ι := ι)) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_entry_units i j).comp continuous_inv).norm

theorem norm_le_invBound_mul (b : MatGL ι) (v : ι → ℂ) :
    ‖v‖ ≤ invBound b * ‖(b : Matrix ι ι ℂ) *ᵥ v‖ := by
  have := norm_mulVec_le ((b⁻¹ : MatGL ι) : Matrix ι ι ℂ) ((b : Matrix ι ι ℂ) *ᵥ v)
  rwa [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec] at this

theorem continuous_compactAct_uncurry :
    Continuous fun p : MatGL ι × OnePoint (ι → ℂ) => compactAct p.1 p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨a, x⟩
  induction x using OnePoint.rec with
  | coe v =>
    have he : IsOpenEmbedding fun q : MatGL ι × (ι → ℂ) => (q.1, (q.2 : OnePoint (ι → ℂ))) :=
      IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
    refine (he.continuousAt_iff (x := (a, v))).mp ?_
    refine (OnePoint.continuous_coe.comp ?_).continuousAt
    exact (Units.continuous_val.comp continuous_fst).matrix_mulVec continuous_snd
  | infty =>
    refine (OnePoint.hasBasis_nhds_infty.tendsto_right_iff).mpr fun K ⟨_, hK⟩ => ?_
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    set M := invBound a + 1
    have hM : 0 < M := by
      have : 0 ≤ invBound a := by unfold invBound; positivity
      linarith
    set R' := M * max R 0
    have h1 : {b : MatGL ι | invBound b < M} ∈ 𝓝 a :=
      (continuous_invBound.isOpen_preimage _ isOpen_Iio).mem_nhds (lt_add_one (invBound a))
    have h2 : ((↑) '' (Metric.closedBall (0 : ι → ℂ) R')ᶜ ∪ {∞} : Set (OnePoint (ι → ℂ))) ∈
        𝓝 (∞ : OnePoint (ι → ℂ)) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem
        ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
    filter_upwards [prod_mem_nhds h1 h2] with ⟨b, y⟩ ⟨hb, hy⟩
    simp only [Set.mem_ofPred_eq] at hb
    rcases hy with ⟨w, hw, rfl⟩ | hy
    · left
      refine ⟨(b : Matrix ι ι ℂ) *ᵥ w, fun hK' => hw ?_, rfl⟩
      have hbw : ‖(b : Matrix ι ι ℂ) *ᵥ w‖ ≤ max R 0 :=
        (mem_closedBall_zero_iff.mp (hR hK')).trans (le_max_left _ _)
      rw [mem_closedBall_zero_iff]
      calc ‖w‖ ≤ invBound b * ‖(b : Matrix ι ι ℂ) *ᵥ w‖ := norm_le_invBound_mul b w
        _ ≤ M * max R 0 := mul_le_mul hb.le hbw (norm_nonneg _) hM.le
    · right
      rw [Set.mem_singleton_iff] at hy ⊢
      rw [hy]; rfl

theorem Continuous.compactAct {X : Type*} [TopologicalSpace X] {f : X → MatGL ι}
    {g : X → OnePoint (ι → ℂ)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => compactAct (f x) (g x) :=
  continuous_compactAct_uncurry.comp (f := fun x => (f x, g x)) (hf.prodMk hg)

end StableAdams.ConnectiveComplexKTheory
