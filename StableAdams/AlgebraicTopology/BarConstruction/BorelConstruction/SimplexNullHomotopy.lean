module

public import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Null-homotopies of maps from a simplex into a path-connected group

A continuous map `h : Δⁿ → G` into a path-connected topological group is joined to the constant
map `1` by an explicit continuous family `Γ : ℝ × Δⁿ → G`, `Γ(0, ·) = 1`, `Γ(1, ·) = h`: contract
`Δⁿ` linearly onto the vertex `0` and follow a path from `1` to `h(e₀)`.
-/

noncomputable section

open Set

namespace StableAdams.ConnectiveComplexKTheory

/-- The straight-line contraction `(u, s) ↦ (1 - u) e₀ + u s` of the standard simplex, with `u`
clamped to `[0, 1]`. -/
def simplexContr {n : ℕ} (u : ℝ) (s : stdSimplex ℝ (Fin (n + 1))) : stdSimplex ℝ (Fin (n + 1)) :=
  ⟨(1 - (projIcc (0 : ℝ) 1 zero_le_one u : ℝ)) • (stdSimplex.vertex (S := ℝ) 0 : Fin (n + 1) → ℝ) +
      (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) • (s : Fin (n + 1) → ℝ),
    convex_stdSimplex ℝ (Fin (n + 1)) (stdSimplex.vertex (S := ℝ) 0).2 s.2
      (sub_nonneg.2 (projIcc (0 : ℝ) 1 zero_le_one u).2.2) (projIcc (0 : ℝ) 1 zero_le_one u).2.1
      (by ring)⟩

theorem continuous_simplexContr {n : ℕ} :
    Continuous fun p : ℝ × stdSimplex ℝ (Fin (n + 1)) => simplexContr p.1 p.2 := by
  refine Continuous.subtype_mk ?_ _
  have hl : Continuous fun p : ℝ × stdSimplex ℝ (Fin (n + 1)) =>
      ((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)
  exact ((continuous_const.sub hl).smul continuous_const).add
    (hl.smul (continuous_subtype_val.comp continuous_snd))

theorem simplexContr_zero {n : ℕ} (s : stdSimplex ℝ (Fin (n + 1))) :
    simplexContr 0 s = stdSimplex.vertex (S := ℝ) 0 := by
  apply Subtype.ext
  simp [simplexContr]

theorem simplexContr_one {n : ℕ} (s : stdSimplex ℝ (Fin (n + 1))) : simplexContr 1 s = s := by
  apply Subtype.ext
  simp [simplexContr]
  rfl

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]

/-- A continuous family from `1` to `h`. -/
def nullFamily {n : ℕ} (h : stdSimplex ℝ (Fin (n + 1)) → G) (u : ℝ)
    (s : stdSimplex ℝ (Fin (n + 1))) : G :=
  (PathConnectedSpace.somePath (1 : G) (h (stdSimplex.vertex (S := ℝ) 0))).extend u *
    (h (stdSimplex.vertex (S := ℝ) 0))⁻¹ * h (simplexContr u s)

theorem continuous_nullFamily {n : ℕ} {h : stdSimplex ℝ (Fin (n + 1)) → G} (hh : Continuous h) :
    Continuous fun p : ℝ × stdSimplex ℝ (Fin (n + 1)) => nullFamily h p.1 p.2 :=
  (((PathConnectedSpace.somePath _ _).continuous_extend.comp continuous_fst).mul
    continuous_const).mul (hh.comp continuous_simplexContr)

theorem nullFamily_zero {n : ℕ} (h : stdSimplex ℝ (Fin (n + 1)) → G)
    (s : stdSimplex ℝ (Fin (n + 1))) : nullFamily h 0 s = 1 := by
  rw [nullFamily, simplexContr_zero, Path.extend_zero, one_mul, inv_mul_cancel]

theorem nullFamily_one {n : ℕ} (h : stdSimplex ℝ (Fin (n + 1)) → G)
    (s : stdSimplex ℝ (Fin (n + 1))) : nullFamily h 1 s = h s := by
  rw [nullFamily, simplexContr_one, Path.extend_one, mul_inv_cancel, one_mul]

end StableAdams.ConnectiveComplexKTheory
