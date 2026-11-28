module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Inverses of edges in Kan complexes

Every edge `e : x → y` of a Kan complex has a single inverse `g : y → x` carrying both
inverse triangles `(e, g, 1_x)` and `(g, e, 1_y)` (edges listed as `01, 12, 02`). The first
triangle fills `Λ⁰[2]`; the second is the `0`-th face of a filler of the `Λ⁰[3]` horn with
faces `s₀e`, `s₁e` and the first triangle.
-/

open CategoryTheory Simplicial

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet


private lemma id₀ : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := (0 : Fin 1))

private lemma id₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 0)

private lemma id₂ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex (i := 1)

private lemma id₃ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_succ stdSimplex (i := 1)

private lemma id₄ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  CosimplicialObject.δ_comp_σ_of_gt stdSimplex (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)

private lemma id₅ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  CosimplicialObject.δ_comp_σ_self stdSimplex (i := 0)

private lemma id₆ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) :=
  CosimplicialObject.δ_comp_σ_of_le stdSimplex (i := (0 : Fin 2)) (j := (0 : Fin 1)) (by decide)

private lemma id₇ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by decide)).symm

private lemma id₈ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by decide)).symm

private lemma id₉ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) :=
  (CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by decide)).symm

/-- **A Kan edge has one inverse with both inverse triangles.** For an edge `e` from
`x = δ₁ e` to `y = δ₀ e`, there are `g` and 2-simplices `α = (e, g, 1_x)` and
`β = (g, e, 1_y)` (faces `δ₂, δ₀, δ₁`). -/
theorem kanComplex_edge_inverse {K : SSet.{u}} [KanComplex K] (e : Δ[1] ⟶ K) :
    ∃ (g : Δ[1] ⟶ K) (α β : Δ[2] ⟶ K),
      stdSimplex.δ 2 ≫ α = e ∧ stdSimplex.δ 0 ≫ α = g ∧ stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e ∧
      stdSimplex.δ 2 ≫ β = g ∧ stdSimplex.δ 0 ≫ β = e ∧ stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e := by
  -- the horn `Λ⁰[2]` with edges `01 = e`, `02 = 1_x`
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ K) := fun j _ =>
    if j = 1 then stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e else e
  have hf : horn.IsCompatible f := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    simp only [f]
    change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e
    rw [← Category.assoc, id₀, Category.id_comp]
  obtain ⟨α, hα⟩ := hf.exists_lift_of_kanComplex
  have hα1 : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e := hα 1 (by decide)
  have hα2 : stdSimplex.δ 2 ≫ α = e := hα 2 (by decide)
  -- the horn `Λ⁰[3]` with faces `s₀e`, `s₁e`, `α`
  let f' : ∀ j : Fin 4, j ≠ 0 → (Δ[2] ⟶ K) := fun j _ =>
    if j = 1 then stdSimplex.σ 0 ≫ e else if j = 2 then stdSimplex.σ 1 ≫ e else α
  have hf' : horn.IsCompatible f' := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp only [f']
    · change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 0 ≫ e = stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 1 ≫ e
      rw [← Category.assoc, id₁, ← Category.assoc, id₂]
    · change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 0 ≫ e = stdSimplex.δ (1 : Fin 3) ≫ α
      rw [← Category.assoc, id₄, hα1, Category.assoc]
    · change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 1 ≫ e = stdSimplex.δ (2 : Fin 3) ≫ α
      rw [← Category.assoc, id₃, Category.id_comp, hα2]
  obtain ⟨φ, hφ⟩ := hf'.exists_lift_of_kanComplex
  have hφ1 : stdSimplex.δ 1 ≫ φ = stdSimplex.σ 0 ≫ e := hφ 1 (by decide)
  have hφ2 : stdSimplex.δ 2 ≫ φ = stdSimplex.σ 1 ≫ e := hφ 2 (by decide)
  have hφ3 : stdSimplex.δ 3 ≫ φ = α := hφ 3 (by decide)
  refine ⟨stdSimplex.δ 0 ≫ α, α, stdSimplex.δ 0 ≫ φ, hα2, rfl, hα1, ?_, ?_, ?_⟩
  · rw [← Category.assoc, id₇, Category.assoc, hφ3]
  · rw [← Category.assoc, id₈, Category.assoc, hφ1, ← Category.assoc, id₅, Category.id_comp]
  · rw [← Category.assoc, id₉, Category.assoc, hφ2, ← Category.assoc, id₆, Category.assoc]

end StableAdams.SectionedFibrationClassification
