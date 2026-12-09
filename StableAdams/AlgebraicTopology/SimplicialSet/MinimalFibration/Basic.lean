module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.SimplicialSet.MinimalFibration.TwoDimensionalLifting
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Minimal fibrations

A Kan fibration `p : E ⟶ B` is *minimal* if two `n`-simplices of `E` which are fibrewise homotopic
relative to the boundary are equal (Goerss–Jardine, *Simplicial Homotopy Theory*, §I.10).

* `FibHomotopy.refl`, `FibHomotopy.symm`, `FibHomotopy.trans`: for a Kan fibration, fibrewise
  homotopy rel boundary is an equivalence relation;
* `MinimalFibration.ι₁_eq`, `MinimalFibration.ι₀_eq`: for a minimal fibration, two fibrewise
  homotopies over the same simplex which agree on the boundary and at one end agree at the other;
* `MinimalFibration.of_isPullback`: minimal fibrations are stable under base change;
* `rlp_I_of_minimal_retraction`: a fibrewise deformation retraction `r` of a Kan fibration onto a
  minimal subfibration is a trivial fibration (Goerss–Jardine, proof of Prop. I.10.3 / Cor.
  I.10.9; cf. J. Riou's `acyclic_fibration_retraction`).
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite
open CartesianMonoidalCategory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Fibrewise homotopy rel boundary between two n-simplices of E. -/
structure FibHomotopy {n : ℕ} (x y : Δ[n] ⟶ E) where
  h : Δ[n] ⊗ Δ[1] ⟶ E
  h₀ : ι₀ ≫ h = x
  h₁ : ι₁ ≫ h = y
  hp : h ≫ p = CartesianMonoidalCategory.fst _ _ ≫ x ≫ p
  rel : (∂Δ[n]).ι ▷ Δ[1] ≫ h = CartesianMonoidalCategory.fst _ _ ≫ (∂Δ[n]).ι ≫ x

/-- A Kan fibration in which fibrewise homotopic simplices (rel boundary) are equal. -/
class MinimalFibration : Prop where
  fibration : Fibration p
  eq_of_fibHomotopy {n : ℕ} {x y : Δ[n] ⟶ E} : Nonempty (FibHomotopy p x y) → x = y

namespace FibHomotopy

variable {p} {n : ℕ} {x y z : Δ[n] ⟶ E}

lemma bd_eq (H : FibHomotopy p x y) : (∂Δ[n]).ι ≫ x = (∂Δ[n]).ι ≫ y := by
  calc (∂Δ[n]).ι ≫ x = ι₁ ≫ fst _ _ ≫ (∂Δ[n]).ι ≫ x := by rw [ι₁_fst_assoc]
    _ = (∂Δ[n]).ι ≫ ι₁ ≫ H.h := by rw [← H.rel, ι₁_comp_assoc]
    _ = (∂Δ[n]).ι ≫ y := by rw [H.h₁]

lemma p_eq (H : FibHomotopy p x y) : x ≫ p = y ≫ p := by
  calc x ≫ p = ι₁ ≫ fst _ _ ≫ x ≫ p := by rw [ι₁_fst_assoc]
    _ = y ≫ p := by rw [← H.hp, ← Category.assoc, H.h₁]

/-- The constant homotopy. -/
noncomputable def refl (x : Δ[n] ⟶ E) : FibHomotopy p x x where
  h := fst _ _ ≫ x
  h₀ := ι₀_fst_assoc _ _
  h₁ := ι₁_fst_assoc _ _
  hp := Category.assoc _ _ _
  rel := whiskerRight_fst_assoc _ _ _

/-- Composing the image of a fibrewise homotopy along a map over `B`. -/
@[simps]
def map {E' B' : SSet.{u}} {p' : E' ⟶ B'} {x y : Δ[n] ⟶ E'} (H : FibHomotopy p' x y) (f : E' ⟶ E) (g : B' ⟶ B)
    (w : f ≫ p = p' ≫ g) : FibHomotopy p (x ≫ f) (y ≫ f) where
  h := H.h ≫ f
  h₀ := by rw [← Category.assoc, H.h₀]
  h₁ := by rw [← Category.assoc, H.h₁]
  hp := by simp only [Category.assoc, w, reassoc_of% H.hp]
  rel := by rw [reassoc_of% H.rel]

variable [Fibration p]

/-- `x ≃ z` and `y ≃ z` give `x ≃ y` (filling `Λ[2, 2]`). -/
lemma euclid (H : FibHomotopy p x z) (H' : FibHomotopy p y z) :
    Nonempty (FibHomotopy p x y) := by
  have hxy : (∂Δ[n]).ι ≫ x = (∂Δ[n]).ι ≫ y := H.bd_eq.trans H'.bd_eq.symm
  have hpxy : x ≫ p = y ≫ p := H.p_eq.trans H'.p_eq.symm
  obtain ⟨Φ, h02, h12, hS, hΦp⟩ := lift_horn₂₂ p ∂Δ[n] H.h H'.h (by rw [H.h₁, H'.h₁])
    (fst _ _ ≫ (∂Δ[n]).ι ≫ x) (by rw [H.rel, whiskerLeft_fst_assoc])
    (by rw [H'.rel, whiskerLeft_fst_assoc, hxy]) (fst _ _ ≫ x ≫ p)
    (by rw [whiskerLeft_fst_assoc, H.hp]) (by rw [whiskerLeft_fst_assoc, H'.hp, hpxy])
    (by rw [whiskerRight_fst_assoc, Category.assoc, Category.assoc])
  exact ⟨{ h := Δ[n] ◁ stdSimplex.δ (2 : Fin 3) ≫ Φ
           h₀ := by rw [ι₀_δ₂_assoc, ← ι₀_δ₁_assoc, h02, H.h₀]
           h₁ := by rw [ι₁_δ₂_assoc, ← ι₀_δ₀_assoc, h12, H'.h₀]
           hp := by rw [Category.assoc, hΦp, whiskerLeft_fst_assoc]
           rel := by rw [← whisker_exchange_assoc, hS, whiskerLeft_fst_assoc] }⟩

lemma symm (H : FibHomotopy p x y) : Nonempty (FibHomotopy p y x) :=
  euclid (refl y) H

lemma trans (H : FibHomotopy p x y) (H' : FibHomotopy p y z) : Nonempty (FibHomotopy p x z) :=
  euclid H (symm H').some

end FibHomotopy

namespace MinimalFibration

variable {p} [hp : MinimalFibration p]

/-- Two fibrewise homotopies over `b`, agreeing on the boundary and at time `0`, agree at time
`1` (filling `Λ[2, 0]`). -/
lemma ι₁_eq {n : ℕ} (h₁ h₂ : Δ[n] ⊗ Δ[1] ⟶ E) (b : Δ[n] ⟶ B) (hp₁ : h₁ ≫ p = fst _ _ ≫ b)
    (hp₂ : h₂ ≫ p = fst _ _ ≫ b) (hbd : (∂Δ[n]).ι ▷ _ ≫ h₁ = (∂Δ[n]).ι ▷ _ ≫ h₂)
    (h0 : ι₀ ≫ h₁ = ι₀ ≫ h₂) : ι₁ ≫ h₁ = ι₁ ≫ h₂ := by
  have := hp.fibration
  obtain ⟨Φ, h01, h02, hS, hΦp⟩ := lift_horn₂₀ p ∂Δ[n] h₁ h₂ h0
    ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.σ (1 : Fin 2) ≫ (∂Δ[n]).ι ▷ _ ≫ h₁)
    (by rw [← whiskerLeft_comp_assoc, δ₂_σ₁, whiskerLeft_id, Category.id_comp])
    (by rw [← whiskerLeft_comp_assoc, δ₁_σ₁, whiskerLeft_id, Category.id_comp, hbd]) (fst _ _ ≫ b)
    (by rw [whiskerLeft_fst_assoc, hp₁]) (by rw [whiskerLeft_fst_assoc, hp₂])
    (by rw [Category.assoc, Category.assoc, hp₁, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
      whiskerLeft_fst_assoc])
  refine hp.eq_of_fibHomotopy ⟨{ h := Δ[n] ◁ stdSimplex.δ (0 : Fin 3) ≫ Φ
                                 h₀ := by rw [ι₀_δ₀_assoc, ← ι₁_δ₂_assoc, h01]
                                 h₁ := by rw [ι₁_δ₀_assoc, ← ι₁_δ₁_assoc, h02]
                                 hp := ?_
                                 rel := ?_ }⟩
  · rw [Category.assoc, hΦp, whiskerLeft_fst_assoc, Category.assoc, hp₁, ι₁_fst_assoc]
  · rw [← whisker_exchange_assoc, hS, ← whiskerLeft_comp_assoc, δ₀_σ₁, whiskerLeft_const_comp,
      ← ι₁_eq_vtx, ι₁_comp_assoc]

/-- Two fibrewise homotopies over `b`, agreeing on the boundary and at time `1`, agree at time
`0` (filling `Λ[2, 2]`). -/
lemma ι₀_eq {n : ℕ} (h₁ h₂ : Δ[n] ⊗ Δ[1] ⟶ E) (b : Δ[n] ⟶ B) (hp₁ : h₁ ≫ p = fst _ _ ≫ b)
    (hp₂ : h₂ ≫ p = fst _ _ ≫ b) (hbd : (∂Δ[n]).ι ▷ _ ≫ h₁ = (∂Δ[n]).ι ▷ _ ≫ h₂)
    (h1 : ι₁ ≫ h₁ = ι₁ ≫ h₂) : ι₀ ≫ h₁ = ι₀ ≫ h₂ := by
  have := hp.fibration
  obtain ⟨Φ, h02, h12, hS, hΦp⟩ := lift_horn₂₂ p ∂Δ[n] h₁ h₂ h1
    ((∂Δ[n] : SSet.{u}) ◁ stdSimplex.σ (0 : Fin 2) ≫ (∂Δ[n]).ι ▷ _ ≫ h₁)
    (by rw [← whiskerLeft_comp_assoc, δ₁_σ₀, whiskerLeft_id, Category.id_comp])
    (by rw [← whiskerLeft_comp_assoc, δ₀_σ₀, whiskerLeft_id, Category.id_comp, hbd]) (fst _ _ ≫ b)
    (by rw [whiskerLeft_fst_assoc, hp₁]) (by rw [whiskerLeft_fst_assoc, hp₂])
    (by rw [Category.assoc, Category.assoc, hp₁, whiskerRight_fst_assoc, whiskerRight_fst_assoc,
      whiskerLeft_fst_assoc])
  refine hp.eq_of_fibHomotopy ⟨{ h := Δ[n] ◁ stdSimplex.δ (2 : Fin 3) ≫ Φ
                                 h₀ := by rw [ι₀_δ₂_assoc, ← ι₀_δ₁_assoc, h02]
                                 h₁ := by rw [ι₁_δ₂_assoc, ← ι₀_δ₀_assoc, h12]
                                 hp := ?_
                                 rel := ?_ }⟩
  · rw [Category.assoc, hΦp, whiskerLeft_fst_assoc, Category.assoc, hp₁, ι₀_fst_assoc]
  · rw [← whisker_exchange_assoc, hS, ← whiskerLeft_comp_assoc, δ₂_σ₀, whiskerLeft_const_comp,
      ← ι₀_eq_vtx, ι₀_comp_assoc]

omit hp in
/-- **Minimal fibrations are stable under base change.** -/
lemma of_isPullback [MinimalFibration p] {E' B' : SSet.{u}} {p' : E' ⟶ B'} {f : E' ⟶ E}
    {g : B' ⟶ B} (sq : IsPullback f p' p g) : MinimalFibration p' where
  fibration := by
    have := (MinimalFibration.fibration (p := p))
    rw [modelCategoryQuillen.fibration_iff] at this ⊢
    exact MorphismProperty.of_isPullback sq this
  eq_of_fibHomotopy := fun ⟨H⟩ => sq.hom_ext
    (MinimalFibration.eq_of_fibHomotopy (p := p) ⟨H.map f g sq.w⟩) H.p_eq

end MinimalFibration

/-- **(M2)** A fibrewise deformation retraction of a Kan fibration onto a minimal subfibration
is a trivial fibration. -/
theorem rlp_I_of_minimal_retraction [Fibration p] (A : E.Subcomplex) (r : E ⟶ (A : SSet.{u}))
    (hr : A.ι ≫ r = 𝟙 _) (hrp : r ≫ A.ι ≫ p = p) (hmin : MinimalFibration (A.ι ≫ p))
    (H : E ⊗ Δ[1] ⟶ E) (hH₀ : ι₀ ≫ H = 𝟙 _) (hH₁ : ι₁ ≫ H = r ≫ A.ι)
    (hHp : H ≫ p = fst _ _ ≫ p) : I.rlp r := by
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {u v} sq => ?_⟩
  obtain ⟨ψ, hψ₁, hψ, hψp⟩ := homotopy_extension₁ (A := ∂Δ[n]) p (u ▷ Δ[1] ≫ H) (v ≫ A.ι)
    (by rw [← sq.w_assoc, ι₁_comp_assoc, hH₁]) (fst _ _ ≫ v ≫ A.ι ≫ p) (by rw [ι₁_fst_assoc, Category.assoc])
    (by rw [whiskerRight_fst_assoc, ← sq.w_assoc, hrp, Category.assoc, hHp, whiskerRight_fst_assoc])
  have hl : (∂Δ[n]).ι ≫ ι₀ ≫ ψ = u := by
    rw [← ι₀_comp_assoc, hψ, ι₀_comp_assoc, hH₀, Category.comp_id]
  have hlp : (ι₀ ≫ ψ) ≫ p = v ≫ A.ι ≫ p := by rw [Category.assoc, hψp, ι₀_fst_assoc]
  refine ⟨⟨{ l := ι₀ ≫ ψ
             fac_left := hl
             fac_right := ?_ }⟩⟩
  have := hmin.ι₁_eq (ψ ≫ r) ((ι₀ ≫ ψ) ▷ Δ[1] ≫ H ≫ r) (v ≫ A.ι ≫ p)
    (by rw [Category.assoc, hrp, hψp])
    (by rw [Category.assoc, Category.assoc, hrp, hHp, whiskerRight_fst_assoc, hlp])
    (by rw [← comp_whiskerRight_assoc, hl, reassoc_of% hψ])
    (by rw [ι₀_comp_assoc, reassoc_of% hH₀, Category.assoc])
  rw [reassoc_of% hψ₁, hr, Category.comp_id, ι₁_comp_assoc, reassoc_of% hH₁, hr,
    Category.comp_id] at this
  exact this.symm

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
