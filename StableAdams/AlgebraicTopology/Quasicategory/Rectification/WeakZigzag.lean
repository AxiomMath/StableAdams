module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.ExchangeIso
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.MappingSpace.WalkingIsoZigzag
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Evaluation on a functor complex and reversal of `J`-homotopies

* `evK`: the evaluation `N K' × D^{N K'} → D`, for a category `K'` and a simplicial set `D`;
* `jRel_reverse`: the relation `JRel` of `J`-homotopy between maps of simplicial sets is symmetric.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

namespace WeakZigzagEquivalence

universe u

open SSet FunComplex QCat JInv PW JHomotopyEquivalence

section Fam

variable {K K' : Type (u + 1)} [Category.{u} K] [Category.{u} K'] {F G : K ⥤ K'} (τ : F ⟶ G)
  (D : SSet.{u + 1})

/-- Evaluation `N K' × D^{N K'} → D`. -/
noncomputable abbrev evK : nerve K' ⊗ Fun (nerve K') D ⟶ D := uncurryM (𝟙 _)

end Fam

section Zigzag

/-- **`J`-homotopies reverse** (the object swap of `J`; no hypothesis on the target). -/
lemma jRel_reverse {X Y : SSet.{u + 1}} {a b : X ⟶ Y} (h : JRel a b) : JRel b a := by
  obtain ⟨H⟩ := h
  have hs : ∀ i : Fin 2, lift (𝟙 X) (SSet.const (jVertex.{u + 1} i)) ≫ (X ◁ SufComma.jSwap) =
      lift (𝟙 X) (SSet.const (jVertex (Fin.rev i))) := fun i => by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, SSet.const_comp, SufComma.jSwap_jVertex]
  exact ⟨{ H := (X ◁ SufComma.jSwap) ≫ H.H
           h₀ := by rw [← Category.assoc, hs]; exact H.h₁
           h₁ := by rw [← Category.assoc, hs]; exact H.h₀ }⟩

variable {A B : Type (u + 1)} [Category.{u} A] [Category.{u} B] (WA : MorphismProperty A)
  (WB : MorphismProperty B) (L : A ⥤ B) (R : B ⥤ A)
  (hL : ∀ ⦃a b : A⦄ (f : a ⟶ b), WA f → WB (L.map f)) (hR : ∀ ⦃a b : B⦄ (f : a ⟶ b), WB f → WA (R.map f))
  (η : 𝟭 A ⟶ L ⋙ R) (hη : ∀ a, WA (η.app a)) (ε : R ⋙ L ⟶ 𝟭 B) (hε : ∀ b, WB (ε.app b))
  (D : SSet.{u + 1}) [D.Quasicategory]

end Zigzag

end WeakZigzagEquivalence

end StableAdams.SectionedFibrationClassification
