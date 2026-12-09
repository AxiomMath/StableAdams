module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Source lifts through right fibrations from two inverse triangles

Let `q : Z → D` and `r : D → C` be right fibrations with `C` a quasicategory, `ρ : a → b` in `D`
lying over `e : x → y`, and `g : y → x` with triangles `α = (e, g, 1_x)`, `β = (g, e, 1_y)` in
`C`. Then every `z₀` over `a` is the source of an edge `F` with `qF = ρ` exactly. The proof
lifts triangles against `Λ²[2]`, `Λ¹[1]`, `Λ¹[2]` and fills one inner horn `Λ²[3]` in `D`.
-/

open CategoryTheory Simplicial

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet

lemma stdSimplex_map_comp_eq {a b c b' : SimplexCategory} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ b'}
    {k : b' ⟶ c} (H : f ≫ g = h ≫ k) :
    stdSimplex.{u}.map f ≫ stdSimplex.map g = stdSimplex.map h ≫ stdSimplex.map k := by
  rw [← Functor.map_comp, H, Functor.map_comp]

lemma stdSimplex_map_comp_eq_id {a b : SimplexCategory} {f : a ⟶ b} {g : b ⟶ a}
    (H : f ≫ g = 𝟙 a) : stdSimplex.{u}.map f ≫ stdSimplex.map g = 𝟙 _ := by
  rw [← Functor.map_comp, H, CategoryTheory.Functor.map_id]

/-- Lifting a compatible face family against a horn inclusion through a map with the right
lifting property. -/
lemma exists_horn_lift {Z D : SSet.{u}} (q : Z ⟶ D) {n : ℕ} {i : Fin (n + 2)}
    [HasLiftingProperty Λ[n + 1, i].ι q] {f : ∀ j : Fin (n + 2), j ≠ i → (Δ[n] ⟶ Z)}
    (hf : horn.IsCompatible f) (b : Δ[n + 1] ⟶ D)
    (hb : ∀ j (hj : j ≠ i), stdSimplex.δ j ≫ b = f j hj ≫ q) :
    ∃ φ : Δ[n + 1] ⟶ Z, (∀ j (hj : j ≠ i), stdSimplex.δ j ≫ φ = f j hj) ∧ φ ≫ q = b := by
  have sq : CommSq hf.desc Λ[n + 1, i].ι q b := ⟨horn.hom_ext' fun j hj => by
    rw [hf.ι_desc_assoc, ← Category.assoc, horn.ι_ι, hb]⟩
  refine ⟨sq.lift, fun j hj => ?_, sq.fac_right⟩
  rw [← horn.ι_ι i j hj, Category.assoc, sq.fac_left, hf.ι_desc]

lemma hasLiftingProperty_of_rightFibrations {Z D : SSet.{u}} {q : Z ⟶ D} (hq : rightFibrations q)
    {n : ℕ} (i : Fin (n + 2)) (h0 : 0 < i) : HasLiftingProperty Λ[n + 1, i].ι q :=
  hq _ (rightHornInclusions.intro i h0)

private lemma I1 : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i; rfl)
private lemma I9 : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i; rfl)
private lemma I2 : stdSimplex.{u}.δ (0 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)
private lemma I10 : stdSimplex.{u}.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) =
    stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i; rfl)
private lemma I3 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i <;> rfl)
private lemma I7 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 _ :=
  stdSimplex_map_comp_eq_id (by ext i; fin_cases i <;> rfl)
private lemma I4 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma I5 : stdSimplex.{u}.δ (0 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma I6 : stdSimplex.{u}.δ (1 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
    stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)
private lemma I8 : stdSimplex.{u}.δ (2 : Fin 3) ≫ stdSimplex.δ (2 : Fin 4) =
    stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) :=
  stdSimplex_map_comp_eq (by ext i; fin_cases i <;> rfl)

/-- **Source lifts from two inverse triangles.** -/
theorem rightFibration_source_lift {Z D C : SSet.{u}} (q : Z ⟶ D) (r : D ⟶ C)
    (hq : rightFibrations q) (hr : rightFibrations r) [Quasicategory C] (ρ : Δ[1] ⟶ D)
    (g : Δ[1] ⟶ C) (α β : Δ[2] ⟶ C)
    (_hα₂ : stdSimplex.δ 2 ≫ α = ρ ≫ r) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ ρ ≫ r)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = ρ ≫ r)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ ρ ≫ r)
    (z₀ : Δ[0] ⟶ Z) (hz : z₀ ≫ q = stdSimplex.δ 1 ≫ ρ) :
    ∃ F : Δ[1] ⟶ Z, stdSimplex.δ 1 ≫ F = z₀ ∧ F ≫ q = ρ := by
  have := hasLiftingProperty_of_rightFibrations hr (2 : Fin 3) (by decide)
  have := hasLiftingProperty_of_rightFibrations hq (2 : Fin 3) (by decide)
  have := hasLiftingProperty_of_rightFibrations hq (1 : Fin 2) (by decide)
  have := hasLiftingProperty_of_rightFibrations hq (1 : Fin 3) (by decide)
  -- Step 1: lift `β` with `12 = ρ`, `02 = 1_b`
  obtain ⟨Tβ, hTβ, hTβq⟩ := exists_horn_lift (i := (2 : Fin 3)) r
    (f := fun j _ => if j = 0 then ρ else stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ ρ) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      change stdSimplex.δ (0 : Fin 2) ≫ ρ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ ρ
      rw [← Category.assoc, I1, Category.id_comp]) β (by
      intro j hj
      fin_cases j <;> simp at hj
      · exact hβ₀
      · simpa using hβ₁)
  have hTβ0 : stdSimplex.δ 0 ≫ Tβ = ρ := by simpa using hTβ 0 (by decide)
  have hTβ1 : stdSimplex.δ 1 ≫ Tβ = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ ρ := by simpa using hTβ 1 (by decide)
  set γ := stdSimplex.δ 2 ≫ Tβ with hγ
  have hγt : stdSimplex.δ 0 ≫ γ = stdSimplex.δ 1 ≫ ρ := by
    rw [hγ, ← Category.assoc, I2, Category.assoc, hTβ0]
  have hγs : stdSimplex.δ 1 ≫ γ = stdSimplex.δ 0 ≫ ρ := by
    rw [hγ, ← Category.assoc, I10, Category.assoc, hTβ1, ← Category.assoc, I9, Category.id_comp]
  have hγr : γ ≫ r = g := by rw [hγ, Category.assoc, hTβq, hβ₂]
  -- Step 2: lift `α` with `12 = γ`, `02 = 1_a`
  obtain ⟨Tα, hTα, hTαq⟩ := exists_horn_lift (i := (2 : Fin 3)) r
    (f := fun j _ => if j = 0 then γ else stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ ρ) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      change stdSimplex.δ (0 : Fin 2) ≫ γ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ ρ
      rw [hγt, ← Category.assoc, I1, Category.id_comp]) α (by
      intro j hj
      fin_cases j <;> simp at hj
      · change stdSimplex.δ 0 ≫ α = γ ≫ r; rw [hα₀, hγr]
      · simpa using hα₁)
  have hTα0 : stdSimplex.δ 0 ≫ Tα = γ := by simpa using hTα 0 (by decide)
  have hTα1 : stdSimplex.δ 1 ≫ Tα = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ ρ := by simpa using hTα 1 (by decide)
  set δ' := stdSimplex.δ 2 ≫ Tα with hδ'
  -- Step 3: fill the inner horn `Λ²[3]` in `D`
  have hD : Quasicategory D := by
    have : InnerFibration r := ⟨rightFibrations_closure.2.2.1 _ hr⟩
    exact quasicategory_of_innerFibration r
  let f3 : ∀ j : Fin 4, j ≠ 2 → (Δ[2] ⟶ D) := fun j _ =>
    if j = 0 then Tβ else if j = 1 then stdSimplex.σ 0 ≫ ρ else Tα
  have hf3 : horn.IsCompatible f3 := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> simp at hj hk hjk <;> simp only [f3]
    · change stdSimplex.δ (0 : Fin 3) ≫ Tβ = stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ 0 ≫ ρ
      rw [hTβ0, ← Category.assoc, I3, Category.id_comp]
    · change stdSimplex.δ (2 : Fin 3) ≫ Tβ = stdSimplex.δ (0 : Fin 3) ≫ Tα
      rw [hTα0]
    · change stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ 0 ≫ ρ = stdSimplex.δ (1 : Fin 3) ≫ Tα
      rw [hTα1, ← Category.assoc, I4, Category.assoc]
  obtain ⟨τ, hτ⟩ := Quasicategory.hornFilling (S := D) (n := 3) (i := 2) (by decide) (by decide)
    hf3.desc
  have hτf : ∀ j (hj : j ≠ 2), stdSimplex.δ j ≫ τ = f3 j hj := fun j hj => by
    rw [← horn.ι_ι _ j hj, Category.assoc, ← hτ, hf3.ι_desc]
  set T := stdSimplex.δ 2 ≫ τ with hT
  have hT0 : stdSimplex.δ 0 ≫ T = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ ρ := by
    rw [hT, ← Category.assoc, I5, Category.assoc, hτf 0 (by decide)]; exact hTβ1
  have hT1 : stdSimplex.δ 1 ≫ T = ρ := by
    rw [hT, ← Category.assoc, I6, Category.assoc, hτf 1 (by decide)]
    change stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ 0 ≫ ρ = ρ
    rw [← Category.assoc, I7, Category.id_comp]
  have hT2 : stdSimplex.δ 2 ≫ T = δ' := by
    rw [hT, ← Category.assoc, I8, Category.assoc, hτf 3 (by decide)]; rfl
  -- Step 4: lift `γ` against `Λ¹[1]` with target `z₀`
  obtain ⟨Γ, hΓ, hΓq⟩ := exists_horn_lift (i := (1 : Fin 2)) q
    (f := fun _ _ => z₀) trivial γ (by
      intro j hj
      fin_cases j <;> simp at hj
      change stdSimplex.δ 0 ≫ γ = z₀ ≫ q; rw [hγt, hz])
  have hΓ0 : stdSimplex.δ 0 ≫ Γ = z₀ := hΓ 0 (by decide)
  set z₁ := stdSimplex.δ 1 ≫ Γ with hz₁
  have hz₁q : z₁ ≫ q = stdSimplex.δ 0 ≫ ρ := by rw [hz₁, Category.assoc, hΓq, hγs]
  -- Step 5: lift `Tα` with `12 = Γ`, `02 = 1_{z₀}`
  obtain ⟨Sα, hSα, hSαq⟩ := exists_horn_lift (i := (2 : Fin 3)) q
    (f := fun j _ => if j = 0 then Γ else stdSimplex.σ 0 ≫ z₀) (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      change stdSimplex.δ (0 : Fin 2) ≫ Γ = stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ 0 ≫ z₀
      rw [hΓ0, ← Category.assoc, I1, Category.id_comp]) Tα (by
      intro j hj
      fin_cases j <;> simp at hj
      · change stdSimplex.δ 0 ≫ Tα = Γ ≫ q; rw [hTα0, hΓq]
      · change stdSimplex.δ 1 ≫ Tα = (stdSimplex.σ 0 ≫ z₀) ≫ q
        rw [hTα1, Category.assoc, hz])
  have hSα0 : stdSimplex.δ 0 ≫ Sα = Γ := by simpa using hSα 0 (by decide)
  have hSα1 : stdSimplex.δ 1 ≫ Sα = stdSimplex.σ 0 ≫ z₀ := by simpa using hSα 1 (by decide)
  set Δ' := stdSimplex.δ 2 ≫ Sα with hΔ'
  -- Step 6: lift `T` against `Λ¹[2]` with `01 = Δ'`, `12 = 1_{z₁}`
  obtain ⟨U, hU, hUq⟩ := exists_horn_lift (i := (1 : Fin 3)) q
    (f := fun j _ => if j = 0 then stdSimplex.σ 0 ≫ z₁ else Δ') (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k <;> simp at hj hk hjk
      change stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.σ 0 ≫ z₁ = stdSimplex.δ (0 : Fin 2) ≫ Δ'
      rw [← Category.assoc, I9, Category.id_comp, hΔ', ← Category.assoc, I2, Category.assoc, hSα0])
      T (by
      intro j hj
      fin_cases j <;> simp at hj
      · change stdSimplex.δ 0 ≫ T = (stdSimplex.σ 0 ≫ z₁) ≫ q
        rw [hT0, Category.assoc, hz₁q]
      · change stdSimplex.δ 2 ≫ T = Δ' ≫ q
        rw [hT2, hΔ', Category.assoc, hSαq])
  have hU2 : stdSimplex.δ 2 ≫ U = Δ' := by simpa using hU 2 (by decide)
  refine ⟨stdSimplex.δ 1 ≫ U, ?_, ?_⟩
  · rw [← Category.assoc, ← I10, Category.assoc, hU2, hΔ', ← Category.assoc, I10, Category.assoc,
      hSα1, ← Category.assoc, I9, Category.id_comp]
  · rw [Category.assoc, hUq, hT1]

end StableAdams.SectionedFibrationClassification
