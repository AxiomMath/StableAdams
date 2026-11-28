module

public import StableAdams.AlgebraicTopology.GammaSpace.Special.Multiplication
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The multiplication of a special Γ-space

`GammaSpace.nablaZeroIso` gives `∇(B)₀ ≅ B(𝟏)` (`Σ⁰ₖ = 𝟏` for every `k`). `GammaSpace.mul` and
`GammaSpace.mulZigzagLeft` are the legs of the zigzag `B(𝟏) × B(𝟏) ← B(𝟐) → B(𝟏)`: the left leg is
the Segal map `(π₁, π₂)`, a weak equivalence for special `B`, and the right leg is `μ = B(fold)`.
The twist of `𝟐` fixes the fold and exchanges the Segal projections (`GammaSpace.twist_fold`,
`GammaSpace.segalMap_twist`).

This module adds the remaining *finite* coherence data of "an abelian monoid up to coherent
homotopy", stated strictly on the Γ-diagram (the homotopies are the Segal weak equivalences):

* the projections: `π₁ = proj 2 0` sends `1 ↦ 1`, `2 ↦ 0`; `π₂ = proj 2 1` sends `2 ↦ 1`, `1 ↦ 0`;
* the unit: `ι : 𝟏 → 𝟐`, `1 ↦ 1` (`unitIncl`), satisfies `fold ∘ ι = id` (`unitIncl_fold`), hence
  `μ ∘ B(ι) = id`, and `(π₁, π₂) ∘ B(ι) = (id, *)` (`segal_unit`);
* associativity: the two bracketings `a₁, a₂ : 𝟑 → 𝟐` (`{1,2} ↦ 1, 3 ↦ 2` and `1 ↦ 1, {2,3} ↦ 2`)
  satisfy `fold ∘ a₁ = fold ∘ a₂ = fold₃` (`assocLeft_fold`, `assocRight_fold`), hence
  `μ ∘ B(a₁) = μ ∘ B(a₂) = B(fold₃)`, and their Segal coordinates are `(μ(x₁x₂), x₃)` resp.
  `(x₁, μ(x₂x₃))` in the ternary Segal coordinates (`segal_assoc_left`, `segal_assoc_right`), where
  the ternary Segal map `B(𝟑) → B(𝟏)³` is a weak equivalence for special `B`.

Not formalized here: the full `E_∞` coherence (all higher homotopies) of `|∇(B)₀|` as a
topological monoid "up to coherent homotopy"; this is Segal's external
input and its rectification is separate.
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open GammaSpace

/-- The unit inclusion `ι : 𝟏 → 𝟐`, `1 ↦ 1`. -/
def unitIncl : FinPt.of 1 ⟶ FinPt.of 2 := ⟨fun j => if j = 0 then 0 else 1, by simp⟩

/-- The left bracketing `a₁ : 𝟑 → 𝟐`, `{1, 2} ↦ 1`, `3 ↦ 2`. -/
def assocLeft : FinPt.of 3 ⟶ FinPt.of 2 :=
  ⟨fun j => if j = 0 then 0 else if j = 3 then 2 else 1, by simp⟩

/-- The right bracketing `a₂ : 𝟑 → 𝟐`, `1 ↦ 1`, `{2, 3} ↦ 2`. -/
def assocRight : FinPt.of 3 ⟶ FinPt.of 2 :=
  ⟨fun j => if j = 0 then 0 else if j = 1 then 1 else 2, by simp⟩

/-- The partial collapse `c₁₂ : 𝟑 → 𝟐`, `1 ↦ 1`, `2 ↦ 2`, `3 ↦ 0`. -/
def firstTwo : FinPt.of 3 ⟶ FinPt.of 2 :=
  ⟨fun j => if j = 1 then 1 else if j = 2 then 2 else 0, by simp⟩

/-- The partial collapse `c₂₃ : 𝟑 → 𝟐`, `1 ↦ 0`, `2 ↦ 1`, `3 ↦ 2`. -/
def lastTwo : FinPt.of 3 ⟶ FinPt.of 2 :=
  ⟨fun j => if j = 2 then 1 else if j = 3 then 2 else 0, by simp⟩

lemma proj_two_zero (j : Fin 3) : (FinPt.proj 2 0).toFun j = if j = 1 then 1 else 0 := rfl
lemma proj_two_one (j : Fin 3) : (FinPt.proj 2 1).toFun j = if j = 2 then 1 else 0 := rfl

lemma unitIncl_fold : unitIncl ≫ FinPt.fold 2 = 𝟙 _ := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma unitIncl_proj_zero : unitIncl ≫ FinPt.proj 2 0 = 𝟙 _ := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma unitIncl_proj_one : unitIncl ≫ FinPt.proj 2 1 = FinPt.zeroHom _ _ := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma assocLeft_fold : assocLeft ≫ FinPt.fold 2 = FinPt.fold 3 := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma assocRight_fold : assocRight ≫ FinPt.fold 2 = FinPt.fold 3 := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma assocLeft_proj_zero : assocLeft ≫ FinPt.proj 2 0 = firstTwo ≫ FinPt.fold 2 := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma assocLeft_proj_one : assocLeft ≫ FinPt.proj 2 1 = FinPt.proj 3 2 := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma assocRight_proj_zero : assocRight ≫ FinPt.proj 2 0 = FinPt.proj 3 0 := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma assocRight_proj_one : assocRight ≫ FinPt.proj 2 1 = lastTwo ≫ FinPt.fold 2 := by
  refine FinPt.hom_ext fun j => ?_; fin_cases j <;> rfl

lemma firstTwo_proj (i : Fin 2) : firstTwo ≫ FinPt.proj 2 i = FinPt.proj 3 i.castSucc := by
  refine FinPt.hom_ext fun j => ?_; fin_cases i <;> fin_cases j <;> rfl

lemma lastTwo_proj (i : Fin 2) : lastTwo ≫ FinPt.proj 2 i = FinPt.proj 3 i.succ := by
  refine FinPt.hom_ext fun j => ?_; fin_cases i <;> fin_cases j <;> rfl

variable (B : GammaSpace.{u})

/-- **Unit, Segal coordinates**: `(π₁, π₂)(B(ι) x) = (x, *)`. -/
theorem segal_unit (K : SimplexCategoryᵒᵖ) (x : (B.obj.obj (FinPt.of 1)).obj K) :
    (B.segalMap 2).app K (B.act unitIncl K x) 0 = x ∧
      (B.segalMap 2).app K (B.act unitIncl K x) 1 = ((B.obj.obj (FinPt.of 1)).obj K).point := by
  refine ⟨?_, ?_⟩
  · change B.act (FinPt.proj 2 0) K (B.act unitIncl K x) = x
    rw [← act_comp, unitIncl_proj_zero, act_id]
  · change B.act (FinPt.proj 2 1) K (B.act unitIncl K x) = _
    rw [← act_comp, unitIncl_proj_one, act_zeroHom]

/-- **Associativity, Segal coordinates of the left bracketing**: `(μ(x₁ x₂), x₃)`, where
`x₁ x₂ = B(c₁₂) x` has Segal coordinates `(x₁, x₂)`. -/
theorem segal_assoc_left (K : SimplexCategoryᵒᵖ) (x : (B.obj.obj (FinPt.of 3)).obj K) :
    (B.segalMap 2).app K (B.act assocLeft K x) 0 =
        ((B.mul.app K).toFun (B.act firstTwo K x)) ∧
      (B.segalMap 2).app K (B.act assocLeft K x) 1 = (B.segalMap 3).app K x 2 ∧
      ∀ i : Fin 2, (B.segalMap 2).app K (B.act firstTwo K x) i =
        (B.segalMap 3).app K x i.castSucc := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · change B.act (FinPt.proj 2 0) K (B.act assocLeft K x) = B.act (FinPt.fold 2) K _
    rw [← act_comp, ← act_comp, assocLeft_proj_zero]
  · change B.act (FinPt.proj 2 1) K (B.act assocLeft K x) = B.act (FinPt.proj 3 2) K x
    rw [← act_comp, assocLeft_proj_one]
  · change B.act (FinPt.proj 2 i) K (B.act firstTwo K x) = B.act (FinPt.proj 3 i.castSucc) K x
    rw [← act_comp, firstTwo_proj]

/-- **Associativity, Segal coordinates of the right bracketing**: `(x₁, μ(x₂ x₃))`. -/
theorem segal_assoc_right (K : SimplexCategoryᵒᵖ) (x : (B.obj.obj (FinPt.of 3)).obj K) :
    (B.segalMap 2).app K (B.act assocRight K x) 0 = (B.segalMap 3).app K x 0 ∧
      (B.segalMap 2).app K (B.act assocRight K x) 1 =
        ((B.mul.app K).toFun (B.act lastTwo K x)) ∧
      ∀ i : Fin 2, (B.segalMap 2).app K (B.act lastTwo K x) i =
        (B.segalMap 3).app K x i.succ := by
  refine ⟨?_, ?_, fun i => ?_⟩
  · change B.act (FinPt.proj 2 0) K (B.act assocRight K x) = B.act (FinPt.proj 3 0) K x
    rw [← act_comp, assocRight_proj_zero]
  · change B.act (FinPt.proj 2 1) K (B.act assocRight K x) = B.act (FinPt.fold 2) K _
    rw [← act_comp, ← act_comp, assocRight_proj_one]
  · change B.act (FinPt.proj 2 i) K (B.act lastTwo K x) = B.act (FinPt.proj 3 i.succ) K x
    rw [← act_comp, lastTwo_proj]

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
