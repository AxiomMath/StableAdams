module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Finite affine chart data

For a map `f : I^d → Z` and an open cell
chart `e ≅ ℝ^a` in a Hausdorff space `Z`, finite affine chart data consist of

* finitely many closed grid simplices (`ClosedGridSimplex`): the simplices
  `{0 ≤ z_{σ(1)} ≤ ⋯ ≤ z_{σ(d)} ≤ 1}` of the coordinate-order triangulation of the cubes of an
  equally spaced grid of mesh `1/N` (normalized coordinates `z_i = N y_i - v_i`, `σ = perm`);
  `K` is their union;
* a nonempty open `U ⊆ e`;
* `f(K) ⊆ e`, on each simplex the chart coordinates of `f` are the restriction of an affine map
  `ℝ^d → ℝ^a`, and `f⁻¹(U) ⊆ K`.

No triangulation of `Z` is assumed.
-/

open Set Topology

open scoped unitInterval

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel

/-- The real coordinates of a point of the cube `I^d`. -/
def cubeToReal {d : ℕ} (y : Fin d → I) : Fin d → ℝ := fun i => (y i : ℝ)

lemma continuous_cubeToReal {d : ℕ} : Continuous (cubeToReal (d := d)) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

/-- A closed grid simplex of `I^d`: mesh `1/N`, grid cube with lower corner `v / N`
(`v i < N`), coordinate order `σ`. -/
structure ClosedGridSimplex (d : ℕ) where
  N : ℕ
  pos : 0 < N
  v : Fin d → ℕ
  lt : ∀ i, v i < N
  perm : Equiv.Perm (Fin d)

namespace ClosedGridSimplex

variable {d : ℕ} (s : ClosedGridSimplex d)

/-- Normalized coordinate `z_i = N x_i - v_i`. -/
def z (x : Fin d → ℝ) (i : Fin d) : ℝ := s.N * x i - s.v i

/-- The simplex in `ℝ^d`: `0 ≤ z_{σ(k)} ≤ z_{σ(l)} ≤ 1` for `k ≤ l`. -/
def realSet : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ s.z x i ∧ s.z x i ≤ 1) ∧ ∀ k l : Fin d, k ≤ l → s.z x (s.perm k) ≤ s.z x (s.perm l)}

/-- The simplex as a subset of the cube `I^d`. -/
def carrier : Set (Fin d → I) := cubeToReal ⁻¹' s.realSet

end ClosedGridSimplex

/-- An open cell chart `e ≅ ℝ^a` in `Z`. -/
structure CellChart (Z : Type*) [TopologicalSpace Z] (a : ℕ) where
  e : Set Z
  φ : e ≃ₜ EuclideanSpace ℝ (Fin a)

/-- **Finite affine chart data** of `f : I^d → Z` in a chart `χ` of a Hausdorff space. -/
structure FiniteAffineChartData {Z : Type*} [TopologicalSpace Z] [T2Space Z] {d a : ℕ}
    (f : C(Fin d → I, Z)) (χ : CellChart Z a) where
  ι : Type
  [fintype : Fintype ι]
  piece : ι → ClosedGridSimplex d
  K : Set (Fin d → I)
  K_eq : K = ⋃ i, (piece i).carrier
  U : Set χ.e
  isOpen_U : IsOpen U
  nonempty_U : U.Nonempty
  mapsTo : ∀ x ∈ K, f x ∈ χ.e
  affine : ∀ i, ∃ A : (Fin d → ℝ) →ᵃ[ℝ] EuclideanSpace ℝ (Fin a),
    ∀ x (hx : x ∈ (piece i).carrier),
      χ.φ ⟨f x, mapsTo x (K_eq ▸ mem_iUnion.2 ⟨i, hx⟩)⟩ = A (cubeToReal x)
  preimage_U : ∀ x (hx : f x ∈ χ.e), (⟨f x, hx⟩ : χ.e) ∈ U → x ∈ K

end StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel
