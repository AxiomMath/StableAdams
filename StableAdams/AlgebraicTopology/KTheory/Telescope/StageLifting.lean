module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.Topology.VectorBundle.Classification.NearbyPullback
import StableAdams.Topology.VectorBundle.Classification.Complement
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prepend-unit stabilization is a closed embedding; lifting into the telescope

* `col_zero`, `row_zero`: a projection `Q ∈ G(k+1, N+1)` with `Q₀₀ = 1` fixes the first basis vector;
  `dropG Q ∈ G(k, N)` with **`sG_dropG : sG (dropG Q) = Q`**;
* **`isClosedEmbedding_sInf : G∞(k) → G∞(k+1)`** (closed map stagewise, `stgG_mem_sInf_image_iff`), hence
  **`isClosedEmbedding_shiftT`** on `Σ n, G∞(n)`;
* **`exists_liftTel`**: a map from a compact space to the virtual-rank telescope factors continuously through a stage
  (`Union.exists_lift_of_compact`), and over a preconnected space through a single rank
  (`exists_rank_family`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology
open scoped ComplexOrder

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {k N : ℕ}

/-! ### Projections fixing the first basis vector -/

theorem col_zero (Q : Grass (k + 1) (N + 1)) (h : Q.1 0 0 = 1) (j : Fin N) : Q.1 j.succ 0 = 0 := by
  have e1 : ∑ i, star (Q.1 i 0) * Q.1 i 0 = 1 := by
    have hq := congrFun (congrFun (grass_idem Q) 0) 0
    rw [Matrix.mul_apply, h] at hq
    rw [← hq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := congrFun (congrFun (grass_herm Q) 0) i
    rw [conjTranspose_apply] at hh
    rw [hh]
  rw [Fin.sum_univ_succ, h, star_one, one_mul, add_eq_left] at e1
  have hnn : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ star (Q.1 j.succ 0) * Q.1 j.succ 0 :=
    fun _ _ => star_mul_self_nonneg _
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 e1 j (Finset.mem_univ _)
  rcases mul_eq_zero.1 hz with hs | hs
  · exact star_eq_zero.1 hs
  · exact hs

theorem row_zero (Q : Grass (k + 1) (N + 1)) (h : Q.1 0 0 = 1) (j : Fin N) : Q.1 0 j.succ = 0 := by
  have hh := congrFun (congrFun (grass_herm Q) 0) j.succ
  rw [conjTranspose_apply] at hh
  rw [← hh, col_zero Q h j, star_zero]

theorem pre_submatrix (A : Matrix (Fin N) (Fin N) ℂ) : (pre A).submatrix Fin.succ Fin.succ = A := by
  ext i j; simp

theorem pre_drop (Q : Grass (k + 1) (N + 1)) (h : Q.1 0 0 = 1) : pre (Q.1.submatrix Fin.succ Fin.succ) = Q.1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [h]
  · simp [row_zero Q h]
  · simp [col_zero Q h]
  · simp

theorem drop_mem (Q : Grass (k + 1) (N + 1)) (h : Q.1 0 0 = 1) : Q.1.submatrix Fin.succ Fin.succ ∈ Grass k N := by
  set D := Q.1.submatrix Fin.succ Fin.succ
  have hp := pre_drop Q h
  have hQ : Q.1 ∈ {P : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ | P * P = P ∧ Pᴴ = P ∧ P.trace = ((k + 1 : ℕ) : ℂ)} :=
    grass_eq (k + 1) (N + 1) ▸ Q.2
  rw [grass_eq]
  refine ⟨?_, ?_, ?_⟩
  · have e : pre (D * D) = pre D := by rw [← pre_mul, hp, hQ.1]
    have := congrArg (fun M => M.submatrix Fin.succ Fin.succ) e
    simpa only [pre_submatrix] using this
  · have e : pre Dᴴ = pre D := by rw [← pre_conjTranspose, hp, hQ.2.1]
    have := congrArg (fun M => M.submatrix Fin.succ Fin.succ) e
    simpa only [pre_submatrix] using this
  · have e := trace_pre D
    rw [hp, hQ.2.2] at e
    push_cast at e
    linear_combination e.symm

/-- The projection with the first line dropped. -/
def dropG (Q : Grass (k + 1) (N + 1)) (h : Q.1 0 0 = 1) : Grass k N := ⟨_, drop_mem Q h⟩

theorem sG_dropG (Q : Grass (k + 1) (N + 1)) (h : Q.1 0 0 = 1) : sG (dropG Q h) = Q := Subtype.ext (pre_drop Q h)

/-! ### `sInf` is a closed embedding -/

theorem stgG_mem_sInf_image_iff (C : Set (Ginf k)) (Q : Grass (k + 1) (N + 1)) :
    stgG (k + 1) (N + 1) Q ∈ sInf '' C ↔
      Q.1 0 0 = 1 ∧ Q.1.submatrix Fin.succ Fin.succ ∈ Subtype.val '' (stgG k N ⁻¹' C) := by
  constructor
  · rintro ⟨P0, hP0C, hP0⟩
    have h00 : Q.1 0 0 = 1 := by
      have := congrFun (congrFun (congrArg Subtype.val hP0) 0) 0
      change preFun P0.1 0 0 = padG (k + 1) (N + 1) Q 0 0 at this
      simpa [preFun, padG] using this.symm
    refine ⟨h00, dropG Q h00, ?_, rfl⟩
    have e : sInf P0 = sInf (stgG k N (dropG Q h00)) := by rw [hP0, sInf_stg, sG_dropG]
    change stgG k N (dropG Q h00) ∈ C
    rw [← sInf_injective e]
    exact hP0C
  · rintro ⟨h00, P, hPC, hPd⟩
    have e : dropG Q h00 = P := Subtype.ext hPd.symm
    refine ⟨stgG k N P, hPC, ?_⟩
    rw [sInf_stg, ← e, sG_dropG]

instance (k : ℕ) : IsEmpty (Grass (k + 1) 0) := ⟨fun P => absurd (grass_le P) (by omega)⟩

theorem isClosedMap_sInf : IsClosedMap (sInf : Ginf k → Ginf (k + 1)) := by
  intro C hC
  rw [Union.isClosed_Un_iff]
  intro M
  rcases M with _ | N
  · rw [Set.eq_empty_of_isEmpty (Union.stg (padG (k + 1)) 0 ⁻¹' (sInf '' C))]
    exact isClosed_empty
  · have e : Union.stg (padG (k + 1)) (N + 1) ⁻¹' (sInf '' C) =
        {Q : Grass (k + 1) (N + 1) | Q.1 0 0 = 1} ∩
          (fun Q : Grass (k + 1) (N + 1) => Q.1.submatrix Fin.succ Fin.succ) ⁻¹' (Subtype.val '' (stgG k N ⁻¹' C)) := by
      ext Q; exact stgG_mem_sInf_image_iff C Q
    rw [e]
    refine IsClosed.inter (isClosed_eq (continuous_subtype_val.matrix_elem 0 0) continuous_const) (IsClosed.preimage ((continuous_subtype_val).matrix_submatrix _ _) ?_)
    exact (isClosed_grass k N).isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage (Union.continuous_stg _ N))

/-- **Prepend-unit stabilization `G∞(k) → G∞(k+1)` is a closed embedding.** -/
theorem isClosedEmbedding_sInf : IsClosedEmbedding (sInf : Ginf k → Ginf (k + 1)) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_sInf sInf_injective isClosedMap_sInf

/-- **The telescope's ambient map is a closed embedding.** -/
theorem isClosedEmbedding_shiftT : IsClosedEmbedding shiftT := by
  have he : IsEmbedding (Sigma.map (fun n : ℕ => n + 1) (fun n => (sInf : Ginf n → Ginf (n + 1)))) :=
    (Topology.isEmbedding_sigmaMap (fun a b h => Nat.succ_injective h)).2 fun _ => isClosedEmbedding_sInf.isEmbedding
  refine ⟨he, ?_⟩
  rw [isClosed_sigma_iff]
  intro m
  rcases m with _ | n
  · convert isClosed_empty
    ext P
    simp only [mem_preimage, mem_range, mem_empty_iff_false, iff_false, not_exists]
    intro q hq
    exact absurd (congrArg Sigma.fst hq) (by simp [shiftT])
  · convert (isClosedEmbedding_sInf (k := n)).isClosed_range
    ext P
    simp only [mem_preimage, mem_range]
    constructor
    · rintro ⟨⟨m, Q⟩, hq⟩
      have h1 : m = n := Nat.succ_injective (congrArg Sigma.fst hq)
      subst h1
      exact ⟨Q, eq_of_heq (Sigma.mk.inj hq).2⟩
    · rintro ⟨Q, rfl⟩
      exact ⟨⟨n, Q⟩, rfl⟩

/-! ### Lifting into the telescope -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **Maps from a compact space to the telescope factor through a stage.** -/
theorem exists_liftTel (F : C(X, Tel)) : ∃ (M : ℕ) (g : C(X, Σ n, Ginf n)), ∀ x, stgT M (g x) = F x :=
  Union.exists_lift_of_compact (X := fun _ : ℕ => Σ n, Ginf n) (fun _ => shiftT) (fun M p => padT_shiftT M p)
    padT_injective (fun _ => inferInstance) (fun _ => isClosedEmbedding_shiftT) F

theorem ginfSigma_eq_cast (p : Σ n, Ginf n) {n : ℕ} (h : p.1 = n) : p = ⟨n, cast (congrArg Ginf h) p.2⟩ := by
  obtain ⟨m, P⟩ := p
  change m = n at h
  subst h
  rfl

/-- **Over a preconnected space a map to `Σ n, G∞(n)` has a single rank.** -/
theorem exists_rank_family [PreconnectedSpace X] (g : C(X, Σ n, Ginf n)) (x₀ : X) :
    ∃ (n : ℕ) (f : C(X, Ginf n)), ∀ x, g x = ⟨n, f x⟩ := by
  have hfst : Continuous fun x => (g x).1 := (continuous_sigma fun _ => continuous_const).comp g.continuous
  have hc : ∀ x, (g x).1 = (g x₀).1 := fun x => PreconnectedSpace.constant inferInstance hfst
  let f : X → Ginf (g x₀).1 := fun x => cast (congrArg Ginf (hc x)) (g x).2
  have hgf : ∀ x, g x = ⟨(g x₀).1, f x⟩ := fun x => ginfSigma_eq_cast (g x) (hc x)
  refine ⟨(g x₀).1, ⟨f, ?_⟩, hgf⟩
  refine (Topology.IsOpenEmbedding.sigmaMk (σ := Ginf) (i := (g x₀).1)).isEmbedding.continuous_iff.2 ?_
  exact g.continuous.congr fun x => hgf x

end StableAdams.ConnectiveComplexKTheory.KGeom
