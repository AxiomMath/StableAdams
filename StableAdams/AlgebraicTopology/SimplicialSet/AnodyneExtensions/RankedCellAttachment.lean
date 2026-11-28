module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.InverseTrackPrismLifting

@[expose] public section

/-!
# Attaching ranked families of simplices along horns

Let `X` be a simplicial set, `D₀ ⊆ X` and a finite family of cells `c`, each a monomorphism
`g_c : Δ[d_c] → X` with a horn `Λ^{k_c}[d_c]`. Suppose every cell meets `D₀` and the cells of lower rank
exactly in the image of its horn (`H1`), and two distinct cells of equal rank meet inside `D₀` and the
cells of lower rank (`H2`). Attaching the cells in increasing rank, each step is an attachment along the
horn, so a map `D₀ → E` over `b : X → B` extends to `D₀ ∪ ⋃ range g_c` given fillers of the horn
problems. Generic ingredient of the face-by-face cylinder filtrations.
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace CellStage

universe u

open SSet

variable {X E B : SSet.{u}} (q : E ⟶ B) (b : X ⟶ B) (D₀ : X.Subcomplex) (φ₀ : (D₀ : SSet.{u}) ⟶ E)

/-- `φ₀` extends to `D` over `b`. -/
def Ext (D : X.Subcomplex) : Prop :=
  ∃ (h : D₀ ≤ D) (φ : (D : SSet.{u}) ⟶ E), φ ≫ q = D.ι ≫ b ∧ Subcomplex.homOfLE h ≫ φ = φ₀

/-- The union of `D₀` with the ranges of a family of cells. -/
def dom {ι : Type*} (g : ∀ c : ι, Σ d, (Δ[d] : SSet.{u}) ⟶ X) (𝒢 : Set ι) : X.Subcomplex :=
  D₀ ⊔ ⨆ (c : ι) (_ : c ∈ 𝒢), Subcomplex.range (g c).2

lemma mem_dom {ι : Type*} (g : ∀ c : ι, Σ d, (Δ[d] : SSet.{u}) ⟶ X) (𝒢 : Set ι) {U : SimplexCategoryᵒᵖ}
    (z : X.obj U) : z ∈ (dom D₀ g 𝒢).obj U ↔ z ∈ D₀.obj U ∨ ∃ c ∈ 𝒢, z ∈ (Subcomplex.range (g c).2).obj U := by
  change z ∈ D₀.obj U ∨ z ∈ (⨆ (c : ι) (_ : c ∈ 𝒢), Subcomplex.range (g c).2).obj U ↔ _
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]

/-- **Attaching a ranked family of cells along horns.** -/
theorem stage {ι : Type*} [DecidableEq ι] (𝒥 : Finset ι) (ρ : ι → ℕ)
    (g : ∀ c : ι, Σ d, (Δ[d] : SSet.{u}) ⟶ X) [hg : ∀ c, Mono (g c).2]
    (k : ∀ c, Fin ((g c).1 + 1))
    (H1 : ∀ c ∈ 𝒥, ∀ (U : SimplexCategoryᵒᵖ) (z : X.obj U), z ∈ (Subcomplex.range (g c).2).obj U →
      ((z ∈ D₀.obj U ∨ ∃ c' ∈ 𝒥, ρ c' < ρ c ∧ z ∈ (Subcomplex.range (g c').2).obj U) ↔
        z ∈ ((horn (g c).1 (k c)).image (g c).2).obj U))
    (H2 : ∀ c ∈ 𝒥, ∀ c' ∈ 𝒥, ρ c' = ρ c → c' ≠ c → ∀ (U : SimplexCategoryᵒᵖ) (z : X.obj U),
      z ∈ (Subcomplex.range (g c).2).obj U → z ∈ (Subcomplex.range (g c').2).obj U →
      z ∈ D₀.obj U ∨ ∃ c'' ∈ 𝒥, ρ c'' < ρ c ∧ z ∈ (Subcomplex.range (g c'').2).obj U)
    (hφ₀ : φ₀ ≫ q = D₀.ι ≫ b)
    (hfill : ∀ c ∈ 𝒥, ∀ (D : X.Subcomplex) (h₀ : D₀ ≤ D) (φ : (D : SSet.{u}) ⟶ E),
      φ ≫ q = D.ι ≫ b → Subcomplex.homOfLE h₀ ≫ φ = φ₀ →
      ∀ hD : Subcomplex.range ((horn (g c).1 (k c)).ι ≫ (g c).2) ≤ D,
      ∃ l : (Δ[(g c).1] : SSet.{u}) ⟶ E, (horn (g c).1 (k c)).ι ≫ l = Subcomplex.lift _ hD ≫ φ ∧
        l ≫ q = (g c).2 ≫ b) :
    Ext q b D₀ φ₀ (dom D₀ g (𝒥 : Set ι)) := by
  classical
  suffices key : ∀ (n : ℕ) (𝒢 : Finset ι), 𝒢.card = n → 𝒢 ⊆ 𝒥 →
      (∀ c ∈ 𝒢, ∀ c' ∈ 𝒥, ρ c' < ρ c → c' ∈ 𝒢) → Ext q b D₀ φ₀ (dom D₀ g (𝒢 : Set ι)) from
    key _ 𝒥 rfl subset_rfl fun _ _ _ h _ => h
  intro n
  induction n with
  | zero =>
    intro 𝒢 h𝒢 _ _
    have e : dom D₀ g (𝒢 : Set ι) = D₀ := by
      rw [Finset.card_eq_zero.1 h𝒢]
      ext U z
      rw [mem_dom]
      simp
    rw [e]
    exact ⟨le_rfl, φ₀, hφ₀, by rw [Subcomplex.homOfLE_refl, Category.id_comp]⟩
  | succ n ih =>
    intro 𝒢 h𝒢 hsub hinit
    obtain ⟨c, hc𝒢, hcmax⟩ := Finset.exists_max_image 𝒢 ρ (Finset.card_pos.1 (by rw [h𝒢]; omega))
    have hc : c ∈ 𝒥 := hsub hc𝒢
    let 𝒢' := 𝒢.erase c
    have hinit' : ∀ c₁ ∈ 𝒢', ∀ c' ∈ 𝒥, ρ c' < ρ c₁ → c' ∈ 𝒢' := by
      intro c₁ hc₁ c' hc' hlt
      have hc₁𝒢 := Finset.mem_of_mem_erase hc₁
      refine Finset.mem_erase.2 ⟨fun e => ?_, hinit c₁ hc₁𝒢 c' hc' hlt⟩
      subst e
      exact absurd (hcmax c₁ hc₁𝒢) (by omega)
    obtain ⟨h₀, φ, hφ, hr⟩ := ih 𝒢' (by rw [Finset.card_erase_of_mem hc𝒢, h𝒢]; rfl)
      ((Finset.erase_subset _ _).trans hsub) hinit'
    let D := dom D₀ g (𝒢' : Set ι)
    have hinter : D ⊓ Subcomplex.range (g c).2 = (horn (g c).1 (k c)).image (g c).2 := by
      ext U z
      change z ∈ D.obj U ∧ z ∈ (Subcomplex.range (g c).2).obj U ↔ _
      constructor
      · rintro ⟨hzD, hzc⟩
        refine (H1 c hc U z hzc).1 ?_
        rcases (mem_dom D₀ g _ z).1 hzD with h | ⟨c', hc', h⟩
        · exact Or.inl h
        · have hc'𝒢 := Finset.mem_of_mem_erase hc'
          have hne : c' ≠ c := Finset.ne_of_mem_erase hc'
          rcases (hcmax c' hc'𝒢).lt_or_eq with hlt | heq
          · exact Or.inr ⟨c', hsub hc'𝒢, hlt, h⟩
          · exact H2 c hc c' (hsub hc'𝒢) heq hne U z hzc h
      · intro hz
        have hzc : z ∈ (Subcomplex.range (g c).2).obj U := by
          obtain ⟨w, -, rfl⟩ := hz
          exact ⟨w, rfl⟩
        refine ⟨(mem_dom D₀ g _ z).2 ?_, hzc⟩
        rcases (H1 c hc U z hzc).2 hz with h | ⟨c', hc', hlt, h⟩
        · exact Or.inl h
        · refine Or.inr ⟨c', Finset.mem_erase.2 ⟨?_, hinit c hc𝒢 c' hc' hlt⟩, h⟩
          rintro rfl; exact absurd hlt (lt_irrefl _)
    obtain ⟨ψ, hψ₁, hψ₂⟩ := Staircase.extend_of_inf q b D (g c).2 (horn (g c).1 (k c)) hinter φ hφ
      (fun hD => hfill c hc D h₀ φ hφ hr hD)
    have hset : dom D₀ g (𝒢 : Set ι) = D ⊔ Subcomplex.range (g c).2 := by
      ext U z
      change _ ↔ z ∈ D.obj U ∨ z ∈ (Subcomplex.range (g c).2).obj U
      rw [mem_dom, mem_dom]
      constructor
      · rintro (h | ⟨c', hc', h⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hcc : c' = c
          · subst hcc; exact Or.inr h
          · exact Or.inl (Or.inr ⟨c', Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hcc, hc'⟩), h⟩)
      · rintro ((h | ⟨c', hc', h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨c', Finset.mem_coe.2 (Finset.mem_of_mem_erase hc'), h⟩
        · exact Or.inr ⟨c, Finset.mem_coe.2 hc𝒢, h⟩
    rw [hset]
    refine ⟨h₀.trans le_sup_left, ψ, hψ₂, ?_⟩
    rw [← Subcomplex.homOfLE_comp h₀ le_sup_left, Category.assoc, hψ₁, hr]

end CellStage

end StableAdams.SectionedFibrationClassification
