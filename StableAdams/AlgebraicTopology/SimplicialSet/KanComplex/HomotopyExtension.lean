module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy extension and relative horn filling along monomorphisms

Let `E` be a Kan complex and `i : Z' ⟶ Z` a monomorphism of simplicial sets.

* **`hep_mono`**: a homotopy of `i ≫ f` extends to a homotopy of `f`
  (from the homotopy extension `homotopy_extension₀`, applied to the range of `i`);
* **`horn_mono`**: two composable homotopies `e₀₁, e₁₂` of maps `Z ⟶ E`, together with a
  `Δ[2]`-family on `Z'` whose two faces restrict them, have a composite `e₀₂` restricting to the
  third face. The proof lifts the horn `Λ[2, 1] ⟶ Δ[2]` against the Kan fibration
  `ihom Z E ⟶ ihom Z' E` of mapping spaces.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet MonoidalClosed
open SSet.modelCategoryQuillen HomotopicalAlgebra

namespace StableAdams.EtaleHomotopyType

namespace KanLift

variable {E : SSet.{u}} [KanComplex E] {Z Z' : SSet.{u}} (i : Z' ⟶ Z) [Mono i]

/-- **Homotopy extension along a monomorphism.** -/
theorem hep_mono (f : Z ⟶ E) (G : Z' ⊗ Δ[1] ⟶ E) (hG : ι₀ ≫ G = i ≫ f) :
    ∃ L : Z ⊗ Δ[1] ⟶ E, ι₀ ≫ L = f ∧ (i ▷ Δ[1]) ≫ L = G := by
  let A := Subcomplex.range i
  let e := asIso (Subcomplex.toRange i)
  have hA : A.ι = e.inv ≫ i := by
    rw [Iso.eq_inv_comp]; rfl
  obtain ⟨ψ, h0, hA', -⟩ := StableAdams.GammaSpaceHomotopyTheory.KanQuillen.homotopy_extension₀ (A := A)
    (terminal.from E) ((e.inv ▷ Δ[1]) ≫ G) f
    (by rw [hA, Category.assoc, ← hG, ← Category.assoc, ← ι₀_comp, Category.assoc])
    (terminal.from _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨ψ, h0, ?_⟩
  have : i = e.hom ≫ A.ι := rfl
  rw [this, comp_whiskerRight, Category.assoc, hA', ← Category.assoc, ← comp_whiskerRight,
    Iso.hom_inv_id, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-! ### Vertices and edges of mapping spaces -/

/-- The inclusion `Z ⟶ Z ⊗ Δ[0]`. -/
abbrev toZ0 (Z : SSet.{u}) : Z ⟶ Z ⊗ Δ[0] :=
  CartesianMonoidalCategory.lift (𝟙 Z) (stdSimplex.isTerminalObj₀.from Z)

lemma ι₀_eq (Z : SSet.{u}) : (ι₀ : Z ⟶ Z ⊗ Δ[1]) = toZ0 Z ≫ (Z ◁ stdSimplex.δ (1 : Fin 2)) := by
  ext n z
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext j
    rfl

lemma ι₁_eq (Z : SSet.{u}) : (ι₁ : Z ⟶ Z ⊗ Δ[1]) = toZ0 Z ≫ (Z ◁ stdSimplex.δ (0 : Fin 2)) := by
  ext n z
  · rfl
  · apply stdSimplex.objEquiv.injective
    ext j
    rfl

lemma ext_Z0 {Z Y : SSet.{u}} {a b : Z ⊗ Δ[0] ⟶ Y} (h : toZ0 Z ≫ a = toZ0 Z ≫ b) : a = b := by
  have e : CartesianMonoidalCategory.fst Z Δ[0] ≫ toZ0 Z = 𝟙 _ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [← Category.id_comp a, ← Category.id_comp b, ← e, Category.assoc, Category.assoc, h]

/-- **Relative horn filling along a monomorphism.** -/
theorem horn_mono (e₀₁ e₁₂ : Z ⊗ Δ[1] ⟶ E) (h : ι₁ ≫ e₀₁ = ι₀ ≫ e₁₂) (Θ : Z' ⊗ Δ[2] ⟶ E)
    (hΘ₂ : (Z' ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = (i ▷ Δ[1]) ≫ e₀₁)
    (hΘ₀ : (Z' ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (i ▷ Δ[1]) ≫ e₁₂) :
    ∃ e₀₂ : Z ⊗ Δ[1] ⟶ E, ι₀ ≫ e₀₂ = ι₀ ≫ e₀₁ ∧ ι₁ ≫ e₀₂ = ι₁ ≫ e₁₂ ∧
      (i ▷ Δ[1]) ≫ e₀₂ = (Z' ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ := by
  let p := (MonoidalClosed.pre i).app E
  have hw : stdSimplex.δ (0 : Fin 2) ≫ curry e₀₁ = stdSimplex.δ (1 : Fin 2) ≫ curry e₁₂ := by
    rw [← curry_natural_left, ← curry_natural_left]
    congr 1
    apply ext_Z0
    rw [← Category.assoc, ← ι₁_eq, ← Category.assoc, ← ι₀_eq, h]
  let hor : (Λ[2, 1] : SSet.{u}) ⟶ (ihom Z).obj E := horn₂₁.isPushout.desc _ _ hw
  have sq : CommSq hor Λ[2, 1].ι p (curry Θ) := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [horn₂₁.isPushout.inl_desc_assoc, curry_pre_app, horn.ι_ι_assoc, ← curry_natural_left,
        hΘ₂]
    · rw [horn₂₁.isPushout.inr_desc_assoc, curry_pre_app, horn.ι_ι_assoc, ← curry_natural_left,
        hΘ₀]⟩
  have : HasLiftingProperty Λ[2, 1].ι p :=
    (anodyneExtensions.horn_ι (n := 2) (1 : Fin 3)) _ (mem_fibrations p)
  let σ := sq.lift
  have hσ₀ : Λ[2, 1].ι ≫ σ = hor := sq.fac_left
  have hσ₁ : σ ≫ p = curry Θ := sq.fac_right
  refine ⟨uncurry (stdSimplex.δ (1 : Fin 3) ≫ σ), ?_, ?_, ?_⟩
  · have hv : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      ext j
      fin_cases j <;> rfl
    calc ι₀ ≫ uncurry (stdSimplex.δ (1 : Fin 3) ≫ σ)
        = toZ0 Z ≫ (Z ◁ stdSimplex.δ (1 : Fin 2)) ≫ uncurry (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
          rw [ι₀_eq, Category.assoc]
      _ = toZ0 Z ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ) := by
          rw [uncurry_natural_left (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 3) ≫ σ)]
      _ = toZ0 Z ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ) := by
          rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)), hv, Category.assoc]
      _ = toZ0 Z ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ curry e₀₁) := by
          rw [← horn.ι_ι (n := 1) (1 : Fin 3) (2 : Fin 3) (by decide), Category.assoc, hσ₀]
          exact congrArg (fun z => toZ0 Z ≫ uncurry (stdSimplex.δ (1 : Fin 2) ≫ z))
            (horn₂₁.isPushout.inl_desc _ _ hw)
      _ = ι₀ ≫ e₀₁ := by
          rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← ι₀_eq]
  · have hv : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
        stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
      change SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _ = SSet.stdSimplex.map _ ≫ SSet.stdSimplex.map _
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
    calc ι₁ ≫ uncurry (stdSimplex.δ (1 : Fin 3) ≫ σ)
        = toZ0 Z ≫ (Z ◁ stdSimplex.δ (0 : Fin 2)) ≫ uncurry (stdSimplex.δ (1 : Fin 3) ≫ σ) := by
          rw [ι₁_eq, Category.assoc]
      _ = toZ0 Z ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ) := by
          rw [uncurry_natural_left (stdSimplex.δ (0 : Fin 2)) (stdSimplex.δ (1 : Fin 3) ≫ σ)]
      _ = toZ0 Z ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ) := by
          rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), hv, Category.assoc]
      _ = toZ0 Z ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ curry e₁₂) := by
          rw [← horn.ι_ι (n := 1) (1 : Fin 3) (0 : Fin 3) (by decide), Category.assoc, hσ₀]
          exact congrArg (fun z => toZ0 Z ≫ uncurry (stdSimplex.δ (0 : Fin 2) ≫ z))
            (horn₂₁.isPushout.inr_desc _ _ hw)
      _ = ι₁ ≫ e₁₂ := by
          rw [uncurry_natural_left, uncurry_curry, ← Category.assoc, ← ι₁_eq]
  · rw [← uncurry_pre_app, Category.assoc, hσ₁, ← curry_natural_left, uncurry_curry]

end KanLift

end StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.KanLift

/-- Whiskering preserves monomorphisms of simplicial sets. -/
instance mono_whiskerLeft (Z : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) [Mono f] : Mono (Z ◁ f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have hf : Function.Injective (f.app n) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance n)
  exact Prod.ext (congrArg Prod.fst h :) (hf (congrArg Prod.snd h :))

end StableAdams.EtaleHomotopyType.KanLift
