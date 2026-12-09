module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
public import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.Defs
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial
open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PrefixSlice

namespace StableAdams.PicardGammaSpace.VerticalCoCart

universe u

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

theorem vertical_inverse {E B : SSet.{u}} (p : E ⟶ B) (e : Δ[1] ⟶ E)
    (b : B _⦋0⦌) (he : IsCoCartesian p e) (hp : e ≫ p = SSet.const b) :
    ∃ (g : Δ[1] ⟶ E) (α β : Δ[2] ⟶ E),
      stdSimplex.δ 2 ≫ α = e ∧ stdSimplex.δ 0 ≫ α = g ∧
      stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e ∧
      stdSimplex.δ 2 ≫ β = g ∧ stdSimplex.δ 0 ≫ β = e ∧
      stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e ∧
      g ≫ p = SSet.const b ∧ α ≫ p = SSet.const b ∧ β ≫ p = SSet.const b := by
  -- the horn `Λ⁰[2]` with edges `01 = e`, `02 = 1_x`
  let f : ∀ j : Fin 3, j ≠ 0 → (Δ[1] ⟶ E) := fun j _ =>
    if j = 1 then stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e else e
  have hf : horn.IsCompatible f := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk
    simp only [f]
    change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e = stdSimplex.δ (1 : Fin 2) ≫ e
    rw [← Category.assoc, id₀, Category.id_comp]
  have hab : hf.desc ≫ p = (horn 2 0).ι ≫ SSet.const b := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hf.ι_desc]
    fin_cases j <;> simp at hj <;> simp [f, Category.assoc, hp]
  have hedge : hornEdge 2 (by decide) = horn.ι (0 : Fin 3) 2 (by decide) := by
    rw [← cancel_mono (horn 2 0).ι, horn.ι_ι, hornEdge_ι]
    congr 1
    ext k : 3
    fin_cases k <;> rfl
  obtain ⟨α, hαhorn, hαp⟩ := (isCoCartesian_iff p e).1 he 2 (by decide)
    hf.desc (SSet.const b) hab (by rw [hedge, hf.ι_desc]; rfl)
  have hα : ∀ j : Fin 3, ∀ hj : j ≠ 0, stdSimplex.δ j ≫ α = f j hj := by
    intro j hj
    rw [← horn.ι_ι 0 j hj, Category.assoc, hαhorn, hf.ι_desc]
  have hα1 : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e := hα 1 (by decide)
  have hα2 : stdSimplex.δ 2 ≫ α = e := hα 2 (by decide)
  -- the horn `Λ⁰[3]` with faces `s₀e`, `s₁e`, `α`
  let f' : ∀ j : Fin 4, j ≠ 0 → (Δ[2] ⟶ E) := fun j _ =>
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
  have hab' : hf'.desc ≫ p = (horn 3 0).ι ≫ SSet.const b := by
    apply horn.hom_ext'
    intro j hj
    rw [← Category.assoc, hf'.ι_desc]
    fin_cases j <;> simp at hj <;> simp [f', Category.assoc, hp, hαp]
  have hedge' : hornEdge 3 (by decide) =
      stdSimplex.δ (2 : Fin 3) ≫ horn.ι (0 : Fin 4) 3 (by decide) := by
    rw [← cancel_mono (horn 3 0).ι, Category.assoc, horn.ι_ι, hornEdge_ι]
    change SSet.stdSimplex.map (preI 1 1) = SSet.stdSimplex.map (SimplexCategory.δ 2) ≫ SSet.stdSimplex.map (SimplexCategory.δ 3)
    rw [← Functor.map_comp]
    congr 1
    ext k : 3
    fin_cases k <;> rfl
  obtain ⟨φ, hφhorn, hφp⟩ := (isCoCartesian_iff p e).1 he 3 (by decide)
    hf'.desc (SSet.const b) hab' (by rw [hedge', Category.assoc, hf'.ι_desc]; exact hα2)
  have hφ : ∀ j : Fin 4, ∀ hj : j ≠ 0, stdSimplex.δ j ≫ φ = f' j hj := by
    intro j hj
    rw [← horn.ι_ι 0 j hj, Category.assoc, hφhorn, hf'.ι_desc]
  have hφ1 : stdSimplex.δ 1 ≫ φ = stdSimplex.σ 0 ≫ e := hφ 1 (by decide)
  have hφ2 : stdSimplex.δ 2 ≫ φ = stdSimplex.σ 1 ≫ e := hφ 2 (by decide)
  have hφ3 : stdSimplex.δ 3 ≫ φ = α := hφ 3 (by decide)
  refine ⟨stdSimplex.δ 0 ≫ α, α, stdSimplex.δ 0 ≫ φ, hα2, rfl, hα1, ?_, ?_, ?_, ?_, hαp, ?_⟩
  · rw [← Category.assoc, id₇, Category.assoc, hφ3]
  · rw [← Category.assoc, id₈, Category.assoc, hφ1, ← Category.assoc, id₅, Category.id_comp]
  · rw [← Category.assoc, id₉, Category.assoc, hφ2, ← Category.assoc, id₆, Category.assoc]
  · simp [Category.assoc, hαp]
  · simp [Category.assoc, hφp]

theorem fiber_edge_equivalence {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)
    [(ContrFiber.fib p b : SSet.{u}).Quasicategory]
    (e : Δ[1] ⟶ (ContrFiber.fib p b : SSet.{u}))
    (he : IsCoCartesian p (e ≫ (ContrFiber.fib p b).ι)) :
    QCat.IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv e)) := by
  have hp : (e ≫ (ContrFiber.fib p b).ι) ≫ p = SSet.const b := by
    rw [Category.assoc, ContrFiber.fib_ι_q, SSet.comp_const]
  obtain ⟨g, α, β, h₁, h₂, h₃, h₄, h₅, h₆, hg, hα, hβ⟩ :=
    vertical_inverse p (e ≫ (ContrFiber.fib p b).ι) b he hp
  let g' := ContrFiber.fibLift p b g hg
  let α' := ContrFiber.fibLift p b α hα
  let β' := ContrFiber.fibLift p b β hβ
  apply Core.isEquivEdge_of_inverse e g' α' β'
  · rw [← cancel_mono (ContrFiber.fib p b).ι, Category.assoc]
    exact h₁
  · rw [← cancel_mono (ContrFiber.fib p b).ι, Category.assoc]
    exact h₂
  · rw [← cancel_mono (ContrFiber.fib p b).ι]
    simpa only [Category.assoc, α', ContrFiber.fibLift_ι] using h₃
  · rw [← cancel_mono (ContrFiber.fib p b).ι, Category.assoc]
    exact h₄
  · rw [← cancel_mono (ContrFiber.fib p b).ι, Category.assoc]
    exact h₅
  · rw [← cancel_mono (ContrFiber.fib p b).ι]
    simpa only [Category.assoc, β', ContrFiber.fibLift_ι] using h₆


end StableAdams.PicardGammaSpace.VerticalCoCart
