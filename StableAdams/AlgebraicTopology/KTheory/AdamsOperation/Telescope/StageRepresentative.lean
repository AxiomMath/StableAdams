module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.TelescopeEquivConnected
public import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.ReducedK0

@[expose] public section

/-!
# The finite Grassmannian stages of the telescope

* `normSq_entry_le`, **`compactSpace_grass`**: every star projection has entries of modulus `≤ 1`, so every finite
  Grassmannian `G(n, N)` (any rank, any ambient dimension) is compact;
* `inclStage a n N : G(n, N) → T`, the actual stage inclusion `P ↦ stgT a ⟨n, stgG n N P⟩` into the telescope;
* **`exists_stage_rep`**: over a compact preconnected nonempty `X`, every map `F : X → T` is
  literally `inclStage a n N ∘ g` (`exists_liftTel`, `exists_rank_family`,
  `exists_liftG_of_compact`);
* `aGc`, `inclStage_aG`: the stage inclusions are compatible with the actual stabilization
  `aG : G(n, N) → G(n, N+1)`.
-/

noncomputable section

open Matrix Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Compactness of the finite Grassmannians -/

theorem normSq_entry_le {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) (i j : Fin N) :
    Complex.normSq (P i j) ≤ 1 := by
  have hh : Pᴴ = P := (Matrix.star_eq_conjTranspose P).symm.trans hP.isSelfAdjoint.star_eq
  have hstar : ∀ a b, P b a = star (P a b) := fun a b => by
    have := congrFun (congrFun hh b) a
    rw [conjTranspose_apply] at this; exact this.symm
  have hdiag : ∀ a, P a a = ∑ k, ((Complex.normSq (P a k) : ℝ) : ℂ) := fun a => by
    have h := congrFun (congrFun hP.isIdempotentElem.eq a) a
    rw [Matrix.mul_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hstar a k]; exact Complex.mul_conj _
  have hre : ∀ a, (P a a).re = ∑ k, Complex.normSq (P a k) := fun a => by
    rw [hdiag a]; simp
  have hnn : ∀ a k, 0 ≤ Complex.normSq (P a k) := fun _ _ => Complex.normSq_nonneg _
  have hle_diag : ∀ a k, Complex.normSq (P a k) ≤ (P a a).re := fun a k => by
    rw [hre a]
    exact Finset.single_le_sum (f := fun k => Complex.normSq (P a k)) (fun k _ => hnn a k) (Finset.mem_univ k)
  have him : ∀ a, (P a a).im = 0 := fun a => by
    rw [hdiag a]; simp
  have hii : ∀ a, (P a a).re ≤ 1 := fun a => by
    have h1 := hle_diag a a
    rw [Complex.normSq_apply, him a, mul_zero, add_zero] at h1
    nlinarith [hle_diag a a, hnn a a]
  exact (hle_diag i j).trans (hii i)

/-- **Every finite Grassmannian is compact.** -/
instance compactSpace_grass (n N : ℕ) : CompactSpace (Grass n N) := by
  refine isCompact_iff_compactSpace.1 ?_
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin N => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 1
  refine hK.of_isClosed_subset (isClosed_grass n N) fun P hP i _ j _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h := normSq_entry_le hP.1 i j
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (P i j)]

/-! ### The stage inclusions -/

/-- The stage inclusion `G(n, N) → T`. -/
def inclStage (a n N : ℕ) : C(Grass n N, Tel) :=
  (stgTCs a).comp ⟨fun P => (⟨n, stgG n N P⟩ : MSig), continuous_sigmaMk.comp (Union.continuous_stg _ N)⟩

theorem inclStage_apply (a n N : ℕ) (P : Grass n N) : inclStage a n N P = stgT a ⟨n, stgG n N P⟩ := rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **Every map from a compact preconnected space into the telescope factors through a finite stage.** -/
theorem exists_stage_rep [PreconnectedSpace X] [Nonempty X] (F : C(X, Tel)) :
    ∃ (a n N : ℕ) (g : C(X, Grass n N)), F = (inclStage a n N).comp g := by
  obtain ⟨a, G, hG⟩ := exists_liftTel F
  obtain ⟨n, f, hf⟩ := exists_rank_family G (Classical.arbitrary X)
  obtain ⟨N, g, hg⟩ := exists_liftG_of_compact f
  refine ⟨a, n, N, g, ContinuousMap.ext fun x => ?_⟩
  rw [← hG x, hf x, ← hg x]
  rfl

/-- The stabilization `G(n, N) → G(n, N+1)` as a continuous map. -/
def aGc (n N : ℕ) : C(Grass n N, Grass n (N + 1)) := ⟨aG, isClosedEmbedding_aG.continuous⟩

theorem inclStage_aG (a n N : ℕ) : (inclStage a n (N + 1)).comp (aGc n N) = inclStage a n N :=
  ContinuousMap.ext fun P => by
    change stgT a ⟨n, stgG n (N + 1) (aG P)⟩ = stgT a ⟨n, stgG n N P⟩
    congr 2
    exact Subtype.ext (padG_aG P)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
