module

public import StableAdams.Geometry.RealAlgebraic.Triangulation.TriangulatedBase
public import StableAdams.Geometry.RealAlgebraic.Triangulation.PiecewiseLinearInterpolation
public import StableAdams.Geometry.RealAlgebraic.CylindricalDecomposition.CylinderCell
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The lifted complex over a triangulated base

Given base data `B` over `L` and a set `K ⊆ ℝⁿ⁺¹` (a union of cylinder cells), the lifted complex
`B.lift K` has vertices `(b, m)`: a face `b` of `L` (a vertex of `sd L`) and a section index
`m < rr b`. Over a chain `Φ` of faces with top `τ`:

* graph simplices `GS Φ τ j`: the vertices `(b, rest τ b j)`, for every graph `j` over `τ` in `K`;
* staircase simplices `SS Φ τ j μ` (`μ ∈ Φ`): `(b, rest τ b j)` for `b ⊆ μ` and
  `(b, rest τ b (j+1))` for `μ ⊆ b`, for every bounded band `(j, j+1)` over `τ` in `K`.

The realization `Psi` sends `t` to the point over `g (beta (pt t))` whose fibre coordinate is the
piecewise-linear interpolation of the actual sections at the PL height `yPL t`.
-/

noncomputable section

open Set Finset

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace BaseData

variable {L : OSC} {n : ℕ} (B : BaseData L n) (K : Set (Fin (n + 1) → ℝ))

/-- Lifted vertices. -/
abbrev LV := Σ b : L.Fc, Fin (B.rr b.1)

/-- The PL height of a lifted vertex: its section value at the barycentre. -/
def Yv (v : B.LV) : ℝ := B.F v.1.1 v.2 (L.bary v.1.1)

/-- Graph simplices. -/
def GS (Φ : Finset L.Fc) (τ : L.Fc) (j : ℕ) : Finset B.LV :=
  Finset.univ.filter fun v => v.1 ∈ Φ ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 j

/-- Staircase simplices. -/
def SS (Φ : Finset L.Fc) (τ : L.Fc) (j : ℕ) (μ : L.Fc) : Finset B.LV :=
  Finset.univ.filter fun v => v.1 ∈ Φ ∧
    ((v.1.1 ⊆ μ.1 ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 j) ∨
      (μ.1 ⊆ v.1.1 ∧ (v.2 : ℕ) = B.rest τ.1 v.1.1 (j + 1)))

/-- The `j`-th graph over the cell of `τ` lies in `K`. -/
def GraphIn (τ : Finset L.V) (j : ℕ) : Prop := graphCell B.G (B.cell τ) j ⊆ K

/-- The band between sections `j` and `j+1` over the cell of `τ` lies in `K`. -/
def BandIn (τ : Finset L.V) (j : ℕ) : Prop := bandCell B.G (B.cell τ) (B.rr τ) (j + 1) ⊆ K

/-- The top of a chain. -/
def IsTop (Φ : Finset L.Fc) (τ : L.Fc) : Prop := τ ∈ Φ ∧ ∀ σ ∈ Φ, σ.1 ⊆ τ.1

/-- Generating simplices of the lifted complex. -/
def IsGen (S : Finset B.LV) : Prop :=
  ∃ Φ ∈ L.sd.faces, ∃ τ, IsTop Φ τ ∧
    ((∃ j < B.rr τ.1, B.GraphIn K τ.1 j ∧ S = B.GS Φ τ j) ∨
      (∃ j, j + 1 < B.rr τ.1 ∧ B.BandIn K τ.1 j ∧ ∃ μ ∈ Φ, S = B.SS Φ τ j μ))

/-- **The lifted complex.** -/
abbrev lift : OSC where
  V := B.LV
  dec := inferInstance
  faces := {S | S.Nonempty ∧ ∃ S₀, B.IsGen K S₀ ∧ S ⊆ S₀}
  down := fun _ ⟨_, S₀, hS₀, hsub⟩ _ hτ hne => ⟨hne, S₀, hS₀, hτ.trans hsub⟩
  ne := fun _ h => h.1

/-! ## The realization map -/

/-- The base point of a lifted coordinate vector. -/
def pt (t : B.LV → ℝ) : L.Fc → ℝ := fun b => ∑ m : Fin (B.rr b.1), t ⟨b, m⟩

/-- The PL height. -/
def yPL (t : B.LV → ℝ) : ℝ := ∑ v, t v * B.Yv v

/-- PL section heights over a top face. -/
def Xh (τ : L.Fc) (p : L.Fc → ℝ) (j : ℕ) : ℝ :=
  ∑ b : L.Fc, p b * B.F b.1 (B.rest τ.1 b.1 j) (L.bary b.1)

/-- Actual section values over a top face. -/
def Vh (τ : L.Fc) (p : L.Fc → ℝ) (j : ℕ) : ℝ := B.F τ.1 j (L.beta p)

/-- The PL-to-actual fibre map over a base point. -/
def omega (p : L.Fc → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ τ, IsTop (L.sd.supp p) τ then
    plInterp (B.Xh h.choose p) (B.Vh h.choose p) (B.rr h.choose.1) y else 0

/-- **The realization map of the lifted complex.** -/
def Psi (t : B.LV → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons (B.omega (B.pt t) (B.yPL t)) (B.g (L.beta (B.pt t)))

variable {B K}

lemma isTop_unique {Φ : Finset L.Fc} {τ τ' : L.Fc} (h : IsTop Φ τ) (h' : IsTop Φ τ') :
    τ = τ' :=
  Subtype.ext (Finset.Subset.antisymm (h'.2 τ h.1) (h.2 τ' h'.1))

lemma omega_eq {p : L.Fc → ℝ} {τ : L.Fc} (hτ : IsTop (L.sd.supp p) τ) (y : ℝ) :
    B.omega p y = plInterp (B.Xh τ p) (B.Vh τ p) (B.rr τ.1) y := by
  classical
  have h : ∃ τ, IsTop (L.sd.supp p) τ := ⟨τ, hτ⟩
  simp only [omega, dite_eq_left h]
  rw [isTop_unique h.choose_spec hτ]

lemma pt_nonneg {t : B.LV → ℝ} (ht : ∀ v, 0 ≤ t v) (b : L.Fc) : 0 ≤ B.pt t b :=
  Finset.sum_nonneg fun m _ => ht _

lemma sum_pt (t : B.LV → ℝ) : ∑ b, B.pt t b = ∑ v, t v := by
  simp only [pt]; exact (Fintype.sum_sigma _).symm

lemma pt_eq_zero_iff {t : B.LV → ℝ} (ht : ∀ v, 0 ≤ t v) (b : L.Fc) :
    B.pt t b = 0 ↔ ∀ m, t ⟨b, m⟩ = 0 := by
  simp only [pt]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ => ht _]
  simp

/-- The base of the support of a lifted vector. -/
lemma supp_pt {t : B.LV → ℝ} (ht : ∀ v, 0 ≤ t v) :
    L.sd.supp (B.pt t) = ((B.lift K).supp t).image Sigma.fst := by
  ext b
  rw [OSC.mem_supp, Finset.mem_image]
  constructor
  · intro hb
    by_contra hno
    apply hb
    refine (pt_eq_zero_iff ht b).2 fun m => ?_
    by_contra hm
    exact hno ⟨⟨b, m⟩, (OSC.mem_supp _).2 hm, rfl⟩
  · rintro ⟨v, hv, rfl⟩ h0
    exact ((OSC.mem_supp _).1 hv) ((pt_eq_zero_iff ht v.1).1 h0 v.2)

/-- A point of the lifted realization has its base point in the subdivided base. -/
theorem pt_mem {t : B.LV → ℝ} (ht : t ∈ (B.lift K).real) : B.pt t ∈ L.sd.real := by
  obtain ⟨h0, h1, hf⟩ := ht
  obtain ⟨hne, S₀, ⟨Φ, hΦ, τ, -, hcase⟩, hsub⟩ := hf
  refine ⟨pt_nonneg h0, by rw [sum_pt]; exact h1, ?_⟩
  rw [supp_pt h0]
  refine ⟨hne.image _, fun a ha b hb => ?_⟩
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hb
  have hmemΦ : ∀ u ∈ S₀, u.1 ∈ Φ := by
    intro u hu
    rcases hcase with ⟨j, -, -, rfl⟩ | ⟨j, -, -, μ, -, rfl⟩
    · exact (Finset.mem_filter.1 hu).2.1
    · exact (Finset.mem_filter.1 hu).2.1
  exact hΦ.2 _ (hmemΦ _ (hsub hv)) _ (hmemΦ _ (hsub hw))

end BaseData

end StableAdams.ConnectiveComplexKTheory.SingularLocal
