module

public import StableAdams.Topology.PL.KuhnHatFunction
public import StableAdams.Topology.PL.FiniteAffineChart
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Grid interpolation of vertex values

On the grid of mesh `1/N` in `ℝ^d`
with vertices `p ∈ {0,…,N}^d`, the interpolation `interp c y = ∑_p hat(N y - p) • c p` of vertex
values `c` is continuous (`continuous_interp`), affine on every closed grid simplex
(`affOn_interp`), and on a grid cube it is the convex combination of the values at that cube's
vertices (`interp_cube`, `sum_hat_grid`).
-/

open Set Finset

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Kuhn

open StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

variable {d : ℕ} (N : ℕ)

/-- Grid vertices. -/
abbrev Vtx (N d : ℕ) := Fin d → Fin (N + 1)

/-- Real coordinates of a vertex. -/
def vr {N : ℕ} (p : Vtx N d) : Fin d → ℝ := fun i => ((p i : ℕ) : ℝ)

/-- Interpolation of vertex values. -/
def interp {E : Type*} [AddCommGroup E] [Module ℝ E] (c : Vtx N d → E) (y : Fin d → ℝ) : E :=
  ∑ p : Vtx N d, hat ((N : ℝ) • y - vr p) • c p

lemma continuous_interp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : Vtx N d → E) :
    Continuous (interp N c) := by
  refine continuous_finsetSum _ fun p _ => ?_
  have h1 : Continuous fun y : Fin d → ℝ => (N : ℝ) • y - vr p :=
    (continuous_id.const_smul (N : ℝ)).sub continuous_const
  exact (continuous_hat.comp h1).smul continuous_const

/-- The closed grid cube with lower corner `v`. -/
def cubeR (v : Fin d → Fin N) : Set (Fin d → ℝ) :=
  {y | ∀ i, ((v i : ℕ) : ℝ) ≤ N * y i ∧ N * y i ≤ (v i : ℕ) + 1}

/-- The vertex `v + 1_S` of the cube `v`. -/
def vplus {N : ℕ} (v : Fin d → Fin N) (S : Finset (Fin d)) : Vtx N d :=
  fun i => if i ∈ S then (v i).succ else (v i).castSucc

lemma vr_vplus {N : ℕ} (v : Fin d → Fin N) (S : Finset (Fin d)) :
    vr (vplus v S) = (fun i => ((v i : ℕ) : ℝ)) + ind S := by
  funext i
  simp only [vr, vplus, Pi.add_apply, ind]
  split_ifs <;> simp

lemma vplus_injective {N : ℕ} (v : Fin d → Fin N) : Function.Injective (vplus v) := by
  intro S T h
  ext i
  have := congrFun h i
  simp only [vplus] at this
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp [hS, hT] at this ⊢ <;>
    · have := congrArg Fin.val this; simp at this

/-- The normalized coordinates on the cube `v`. -/
def zc {N : ℕ} (v : Fin d → Fin N) (y : Fin d → ℝ) : Fin d → ℝ :=
  (N : ℝ) • y - fun i => ((v i : ℕ) : ℝ)

lemma zc_mem_unitCube {v : Fin d → Fin N} {y : Fin d → ℝ} (hy : y ∈ cubeR N v) :
    zc v y ∈ UnitCube := fun i => by
  simp only [zc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨by linarith [(hy i).1], by linarith [(hy i).2]⟩

/-- Off the cube's vertices the hats vanish. -/
lemma hat_eq_zero_off_cube {v : Fin d → Fin N} {y : Fin d → ℝ} (hy : y ∈ cubeR N v)
    (p : Vtx N d) (hp : p ∉ Set.range (vplus v)) : hat ((N : ℝ) • y - vr p) = 0 := by
  classical
  have hrw : (N : ℝ) • y - vr p =
      zc v y + fun i => ((((v i : ℕ) : ℤ) - ((p i : ℕ) : ℤ) : ℤ) : ℝ) := by
    funext i; simp [zc, vr]
  rw [hrw]
  refine hat_eq_zero_of_not (zc_mem_unitCube N hy) _ fun h => hp ?_
  refine ⟨Finset.univ.filter fun i => ((v i : ℕ) : ℤ) - ((p i : ℕ) : ℤ) = -1, funext fun i => ?_⟩
  apply Fin.ext
  simp only [vplus, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases h i with h0 | h1
  · rw [ite_eq_right (by omega)]; simp; omega
  · rw [ite_eq_left h1]; simp; omega

/-- **On a cube, interpolation is the combination of that cube's vertex values.** -/
theorem interp_cube {E : Type*} [AddCommGroup E] [Module ℝ E] (c : Vtx N d → E)
    {v : Fin d → Fin N} {y : Fin d → ℝ} (hy : y ∈ cubeR N v) :
    interp N c y = ∑ S : Finset (Fin d), hat (zc v y - ind S) • c (vplus v S) := by
  classical
  unfold interp
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (vplus v))),
    Finset.sum_image (fun S _ T _ h => vplus_injective v h)]
  · refine Finset.sum_congr rfl fun S _ => ?_
    congr 2
    rw [vr_vplus]
    funext i; simp [zc]; ring
  · intro p _ hp
    rw [hat_eq_zero_off_cube N hy p (by
      rintro ⟨S, rfl⟩; exact hp (Finset.mem_image_of_mem _ (Finset.mem_univ S))), zero_smul]

/-- The grid hats are a partition of unity. -/
theorem sum_hat_grid {v : Fin d → Fin N} {y : Fin d → ℝ} (hy : y ∈ cubeR N v) :
    ∑ p : Vtx N d, hat ((N : ℝ) • y - vr p) = 1 := by
  have := interp_cube N (fun _ => (1 : ℝ)) hy
  simp only [interp, smul_eq_mul, mul_one] at this
  rw [this]
  exact sum_hat_cube (zc_mem_unitCube N hy)

/-- The closed grid simplex as a `ClosedGridSimplex`. -/
def gridSimplex (hN : 0 < N) (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)) : ClosedGridSimplex d :=
  ⟨N, hN, fun i => v i, fun i => (v i).isLt, σ⟩

lemma realSet_gridSimplex (hN : 0 < N) (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)) :
    (gridSimplex N hN v σ).realSet = zc v ⁻¹' sortedRegion σ := by
  ext y
  simp [ClosedGridSimplex.realSet, ClosedGridSimplex.z, gridSimplex, sortedRegion, UnitCube, zc]

lemma realSet_subset_cubeR (hN : 0 < N) (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)) :
    (gridSimplex N hN v σ).realSet ⊆ cubeR N v := by
  intro y hy
  rw [realSet_gridSimplex] at hy
  intro i
  have := hy.1 i
  simp only [zc, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at this
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Every point of a cube lies in one of its simplices. -/
lemma exists_simplex (hN : 0 < N) {v : Fin d → Fin N} {y : Fin d → ℝ} (hy : y ∈ cubeR N v) :
    ∃ σ, y ∈ (gridSimplex N hN v σ).realSet := by
  classical
  refine ⟨Tuple.sort (zc v y), ?_⟩
  rw [realSet_gridSimplex, Set.mem_preimage]
  exact ⟨zc_mem_unitCube N hy, fun k l hkl => Tuple.monotone_sort (zc v y) hkl⟩

/-- The affine normalization `y ↦ N y - v`. -/
def zcAff {N : ℕ} (v : Fin d → Fin N) : (Fin d → ℝ) →ᵃ[ℝ] (Fin d → ℝ) :=
  ((N : ℝ) • LinearMap.id).toAffineMap - AffineMap.const ℝ _ (fun i => ((v i : ℕ) : ℝ))

lemma zcAff_apply {N : ℕ} (v : Fin d → Fin N) (y : Fin d → ℝ) : zcAff v y = zc v y := rfl

/-- **Interpolation is affine on every closed grid simplex.** -/
theorem affOn_interp {E : Type*} [AddCommGroup E] [Module ℝ E] (c : Vtx N d → E) (hN : 0 < N)
    (v : Fin d → Fin N) (σ : Equiv.Perm (Fin d)) :
    AffOn (interp N c) (gridSimplex N hN v σ).realSet := by
  have hsum : AffOn (fun y => ∑ S : Finset (Fin d), hat (zc v y - ind S) • c (vplus v S))
      (gridSimplex N hN v σ).realSet := by
    refine affOn_sum _ fun S _ => AffOn.smul_const ?_ _
    have := (affOn_hat_sortedRegion σ S).comp (zcAff v) (R := (gridSimplex N hN v σ).realSet)
      (fun y hy => by rw [realSet_gridSimplex] at hy; exact hy)
    exact this
  exact hsum.congr fun y hy => (interp_cube N c (realSet_subset_cubeR N hN v σ hy)).symm

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.Kuhn
