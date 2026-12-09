module

public import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite CW complexes from cell systems

A *cell system* on `C ⊆ X` is a finite family of maps `φ i` from closed sup-norm cubes into `C`
together with a cell-index function `σ : C → ι` such that the open cube of `i` lands in `σ⁻¹ {i}`,
the boundary sphere of `i` lands in cells of strictly smaller dimension, `φ i` is injective on the
open cube and every point of `C` is hit by the open cube of its own cell.

* `CellSys.cwComplex`: the resulting finite `CWComplex C` (Hausdorff `X`), with cells of dimension
  `m` the indices of dimension `m` and characteristic maps `φ i` (`CellSys.map_cwComplex`);
* `CellSys.prod`: the product cell system on `C ×ˢ C'`;
* `CellSys.subcomplex`: the subcomplex carried by a set of indices whose points form a set `E`.
-/

noncomputable section

open Metric Set Topology Topology.RelCWComplex

namespace StableAdams.SectionedFibrationClassification.Schubert

universe u

/-- **A finite cell system** on `C ⊆ X` indexed by `ι`. -/
structure CellSys {X : Type u} [TopologicalSpace X] (C : Set X) (ι : Type u) where
  /-- The dimension of a cell. -/
  dim : ι → ℕ
  /-- The characteristic map of a cell. -/
  φ : (i : ι) → (Fin (dim i) → ℝ) → X
  cont : ∀ i, ContinuousOn (φ i) (closedBall 0 1)
  mem : ∀ i, ∀ x ∈ closedBall (0 : Fin (dim i) → ℝ) 1, φ i x ∈ C
  /-- The cell containing a point. -/
  σ : C → ι
  self : ∀ i, ∀ x ∈ ball (0 : Fin (dim i) → ℝ) 1, ∀ h : φ i x ∈ C, σ ⟨φ i x, h⟩ = i
  bdry : ∀ i, ∀ x ∈ sphere (0 : Fin (dim i) → ℝ) 1, ∀ h : φ i x ∈ C, dim (σ ⟨φ i x, h⟩) < dim i
  inj : ∀ i, InjOn (φ i) (ball 0 1)
  surj : ∀ p : C, ∃ x ∈ ball (0 : Fin (dim (σ p)) → ℝ) 1, φ (σ p) x = p

/-- Inverse continuity on the image of the open part of a compact domain. -/
theorem continuousOn_invFunOn_image {α β : Type*} [TopologicalSpace α] [Nonempty α]
    [TopologicalSpace β] [T2Space β] {f : α → β} {K U : Set α} (hK : IsCompact K) (hUK : U ⊆ K)
    (hf : ContinuousOn f K) (hi : InjOn f U) (hd : Disjoint (f '' (K \ U)) (f '' U)) :
    ContinuousOn (Function.invFunOn f U) (f '' U) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ K), ((hK.inter_left ht).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext p
  constructor
  · rintro ⟨hpt, x, hxU, rfl⟩
    refine ⟨⟨x, ⟨?_, hUK hxU⟩, rfl⟩, x, hxU, rfl⟩
    have : Function.invFunOn f U (f x) = x := hi.leftInvOn_invFunOn hxU
    simpa [this] using hpt
  · rintro ⟨⟨y, ⟨hyt, hyK⟩, hy⟩, x, hxU, rfl⟩
    refine ⟨?_, x, hxU, rfl⟩
    by_cases hyU : y ∈ U
    · have hxy : y = x := hi hyU hxU hy
      subst hxy
      have : Function.invFunOn f U (f y) = y := hi.leftInvOn_invFunOn hyU
      simpa [mem_preimage, this] using hyt
    · exact absurd (Set.disjoint_left.1 hd ⟨y, ⟨hyK, hyU⟩, rfl⟩ ⟨x, hxU, hy.symm⟩) id

namespace CellSys

variable {X : Type u} [TopologicalSpace X] {C : Set X} {ι : Type u} (S : CellSys C ι)

theorem sphere_iff {d : ℕ} {x : Fin d → ℝ} :
    x ∈ sphere (0 : Fin d → ℝ) 1 ↔ x ∈ closedBall (0 : Fin d → ℝ) 1 ∧ x ∉ ball (0 : Fin d → ℝ) 1 := by
  rw [← closedBall_sdiff_ball]
  rfl

/-- A point lies in the open cell of `i` exactly when its cell index is `i`. -/
theorem mem_image_ball_iff (i : ι) (p : C) : (p : X) ∈ S.φ i '' ball 0 1 ↔ S.σ p = i := by
  constructor
  · rintro ⟨x, hx, hpx⟩
    obtain ⟨p, hp⟩ := p
    simp only at hpx
    subst hpx
    exact S.self i x hx hp
  · intro h
    subst h
    obtain ⟨x, hx, hpx⟩ := S.surj p
    exact ⟨x, hx, hpx⟩

theorem image_sphere_disjoint (i : ι) :
    Disjoint (S.φ i '' (closedBall 0 1 \ ball 0 1)) (S.φ i '' ball 0 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, ⟨hxc, hxb⟩, rfl⟩ ⟨y, hy, hxy⟩
  have hm := S.mem i x hxc
  have h1 := S.bdry i x (sphere_iff.2 ⟨hxc, hxb⟩) hm
  have h2 : S.σ ⟨S.φ i x, hm⟩ = i := (S.mem_image_ball_iff i ⟨S.φ i x, hm⟩).1 ⟨y, hy, hxy⟩
  rw [h2] at h1
  exact lt_irrefl _ h1

/-- The partial equivalence of a cell. -/
def chart (i : ι) : PartialEquiv (Fin (S.dim i) → ℝ) X :=
  (S.inj i).toPartialEquiv (S.φ i) (ball 0 1)

/-- The indices of dimension `m`. -/
def Cell (m : ℕ) : Type u := {i : ι // S.dim i = m}

/-- The characteristic maps indexed by dimension. -/
def cmap : (m : ℕ) → S.Cell m → PartialEquiv (Fin m → ℝ) X
  | _, ⟨i, rfl⟩ => S.chart i

theorem cmap_mk (i : ι) : S.cmap (S.dim i) ⟨i, rfl⟩ = S.chart i := rfl

theorem coe_chart (i : ι) : (S.chart i : (Fin (S.dim i) → ℝ) → X) = S.φ i := rfl

variable [Finite ι]

/-- **The finite CW complex of a cell system.** -/
@[instance_reducible]
def cwComplex [T2Space X] : CWComplex C :=
  CWComplex.mkFinite C S.Cell S.cmap
    (by
      obtain ⟨B, hB⟩ := (Set.finite_range S.dim).bddAbove
      refine Filter.eventually_atTop.2 ⟨B + 1, fun m hm => ⟨fun c => ?_⟩⟩
      have := hB ⟨c.1, rfl⟩
      have := c.2
      omega)
    (fun m => inferInstanceAs (_root_.Finite {i : ι // S.dim i = m}))
    (by rintro _ ⟨i, rfl⟩; rfl)
    (by rintro _ ⟨i, rfl⟩; exact S.cont i)
    (by
      rintro _ ⟨i, rfl⟩
      exact continuousOn_invFunOn_image (isCompact_closedBall 0 1) ball_subset_closedBall
        (S.cont i) (S.inj i) (S.image_sphere_disjoint i))
    (by
      rintro ⟨_, i, rfl⟩ - ⟨_, j, hj⟩ - hne
      subst hj
      simp only [Function.onFun, cmap_mk, coe_chart]
      rw [Set.disjoint_left]
      rintro p ⟨x, hx, rfl⟩ hq
      have hm := S.mem i x (ball_subset_closedBall hx)
      have h1 := (S.mem_image_ball_iff i ⟨_, hm⟩).1 ⟨x, hx, rfl⟩
      have h2 := (S.mem_image_ball_iff j ⟨_, hm⟩).1 hq
      exact hne (by rw [← h1, ← h2]))
    (by
      rintro _ ⟨i, rfl⟩ x hx
      simp only [cmap_mk, coe_chart]
      have hm := S.mem i x (sphere_subset_closedBall hx)
      have hd := S.bdry i x hx hm
      obtain ⟨y, hy, hpy⟩ := S.surj ⟨_, hm⟩
      exact mem_iUnion₂.2 ⟨_, hd, mem_iUnion.2 ⟨⟨_, rfl⟩, y, ball_subset_closedBall hy, hpy⟩⟩)
    (by
      ext p
      simp only [mem_iUnion]
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, x, hx, rfl⟩
        exact S.mem i x hx
      · intro hp
        obtain ⟨x, hx, hpx⟩ := S.surj ⟨p, hp⟩
        exact ⟨_, ⟨_, rfl⟩, x, ball_subset_closedBall hx, hpx⟩)

theorem finite_cwComplex [T2Space X] :
    letI := S.cwComplex
    RelCWComplex.Finite C :=
  CWComplex.finite_mkFinite _ _ _ _ _ _ _ _ _ _ _

/-- The cells of `S.cwComplex` in dimension `m` are the indices of dimension `m`. -/
theorem cell_cwComplex [T2Space X] (m : ℕ) :
    letI := S.cwComplex
    RelCWComplex.cell C m = S.Cell m := rfl

/-- The characteristic map of the cell `i` of `S.cwComplex` is `φ i` (as a function). -/
theorem map_cwComplex [T2Space X] (i : ι) :
    letI := S.cwComplex
    (RelCWComplex.map (C := C) (S.dim i) (⟨i, rfl⟩ : S.Cell (S.dim i)) : (Fin (S.dim i) → ℝ) → X) =
      S.φ i := rfl

theorem openCell_cwComplex [T2Space X] (i : ι) :
    letI := S.cwComplex
    RelCWComplex.openCell (C := C) (S.dim i) (⟨i, rfl⟩ : S.Cell (S.dim i)) = S.φ i '' ball 0 1 :=
  rfl

theorem closedCell_cwComplex [T2Space X] (i : ι) :
    letI := S.cwComplex
    RelCWComplex.closedCell (C := C) (S.dim i) (⟨i, rfl⟩ : S.Cell (S.dim i)) =
      S.φ i '' closedBall 0 1 :=
  rfl

/-! ### Subcomplexes -/

/-- **The subcomplex carried by a set of indices `J`**, whose points form `E`. -/
def subcomplex [T2Space X] (J : Set ι) (E : Set X) (hEC : E ⊆ C)
    (hE : ∀ p : C, (p : X) ∈ E ↔ S.σ p ∈ J)
    (hcl : ∀ i ∈ J, S.φ i '' closedBall 0 1 ⊆ E) :
    letI := S.cwComplex
    Subcomplex C :=
  letI := S.cwComplex
  CWComplex.Subcomplex.mk' C E (fun m => {c : S.Cell m | c.1 ∈ J})
    (by
      rintro _ ⟨⟨i, rfl⟩, hi⟩
      exact hcl i hi)
    (by
      ext p
      simp only [mem_iUnion]
      constructor
      · rintro ⟨_, ⟨⟨i, rfl⟩, hi⟩, hp⟩
        obtain ⟨x, hx, rfl⟩ := hp
        have hm := S.mem i x (ball_subset_closedBall hx)
        exact (hE ⟨_, hm⟩).2 (by rw [S.self i x hx hm]; exact hi)
      · intro hp
        obtain ⟨x, hx, hpx⟩ := S.surj ⟨p, hEC hp⟩
        exact ⟨_, ⟨⟨_, rfl⟩, (hE ⟨p, hEC hp⟩).1 hp⟩, x, hx, hpx⟩)

theorem coe_subcomplex [T2Space X] (J : Set ι) (E : Set X) (hEC : E ⊆ C)
    (hE : ∀ p : C, (p : X) ∈ E ↔ S.σ p ∈ J) (hcl : ∀ i ∈ J, S.φ i '' closedBall 0 1 ⊆ E) :
    letI := S.cwComplex
    ((S.subcomplex J E hEC hE hcl : Subcomplex C) : Set X) = E := rfl

theorem subcomplex_I [T2Space X] (J : Set ι) (E : Set X) (hEC : E ⊆ C)
    (hE : ∀ p : C, (p : X) ∈ E ↔ S.σ p ∈ J) (hcl : ∀ i ∈ J, S.φ i '' closedBall 0 1 ⊆ E) (m : ℕ) :
    letI := S.cwComplex
    (S.subcomplex J E hEC hE hcl).I m = {c : S.Cell m | c.1 ∈ J} := rfl

end CellSys

/-! ### Products -/

section Prod

variable {a b : ℕ}

/-- The first block of coordinates. -/
def fstC (x : Fin (a + b) → ℝ) : Fin a → ℝ := fun j => x (Fin.castAdd b j)

/-- The second block of coordinates. -/
def sndC (x : Fin (a + b) → ℝ) : Fin b → ℝ := fun j => x (Fin.natAdd a j)

theorem continuous_fstC : Continuous (fstC : (Fin (a + b) → ℝ) → _) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_sndC : Continuous (sndC : (Fin (a + b) → ℝ) → _) :=
  continuous_pi fun _ => continuous_apply _

theorem mem_closedBall_iff_fst_snd {x : Fin (a + b) → ℝ} :
    x ∈ closedBall (0 : Fin (a + b) → ℝ) 1 ↔
      fstC x ∈ closedBall (0 : Fin a → ℝ) 1 ∧ sndC x ∈ closedBall (0 : Fin b → ℝ) 1 := by
  simp only [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, fstC, sndC]
  exact Fin.forall_fin_add _

theorem mem_ball_iff_fst_snd {x : Fin (a + b) → ℝ} :
    x ∈ ball (0 : Fin (a + b) → ℝ) 1 ↔
      fstC x ∈ ball (0 : Fin a → ℝ) 1 ∧ sndC x ∈ ball (0 : Fin b → ℝ) 1 := by
  simp only [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, fstC, sndC]
  exact Fin.forall_fin_add _

theorem eq_of_fst_snd {x y : Fin (a + b) → ℝ} (h1 : fstC x = fstC y) (h2 : sndC x = sndC y) :
    x = y := by
  rw [← Fin.append_castAdd_natAdd (f := x), ← Fin.append_castAdd_natAdd (f := y)]
  exact congrArg₂ Fin.append h1 h2

theorem fstC_append (u : Fin a → ℝ) (v : Fin b → ℝ) : fstC (Fin.append u v) = u :=
  funext fun j => Fin.append_left u v j

theorem sndC_append (u : Fin a → ℝ) (v : Fin b → ℝ) : sndC (Fin.append u v) = v :=
  funext fun j => Fin.append_right u v j

end Prod

end StableAdams.SectionedFibrationClassification.Schubert
