module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem indexed_map_cons_algebra {C : Type*} [Category C] [MonoidalCategory C]
    {A B U V X Y P Q : C} (f : A ⟶ B) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ Y) (k : X ⟶ Y) (m : A ⊗ X ⟶ P) (n : B ⊗ Y ⟶ Q)
    (h : g ≫ j = i ≫ k) (s : P ⟶ Q) (hs : (f ⊗ₘ k) ≫ n = m ≫ s) :
    (f ⊗ₘ g) ≫ (B ◁ j ≫ n) = (A ◁ i ≫ m) ≫ s := by
  have he : A ◁ i ≫ (f ⊗ₘ k) = f ⊗ₘ (i ≫ k) := whiskerLeft_comp_tensorHom f i k
  rw [tensorHom_comp_whiskerLeft_assoc, h, ← he, Category.assoc, hs, Category.assoc]

set_option maxHeartbeats 180000 in
theorem indexed_suspension_map_step {A B U V : PtSSet.{0}}
    (f : A ⟶ B) (k : U ⟶ V) {P Q : CofSp} (g : P ⟶ Q)
    (i : P ⟶ asCofSpectrum U) (j : Q ⟶ asCofSpectrum V)
    (h : g ≫ j = i ≫ asCofSpectrumMap k) :
    (asCofSpectrumMap f ⊗ₘ g) ≫ (asCofSpectrum B ◁ j ≫ (asCofSpectrumSmash B V).hom) =
      (asCofSpectrum A ◁ i ≫ (asCofSpectrumSmash A U).hom) ≫
        asCofSpectrumMap (smashMap f k) :=
  indexed_map_cons_algebra (C := CofSp) (asCofSpectrumMap f) g i j (asCofSpectrumMap k)
    (asCofSpectrumSmash A U).hom (asCofSpectrumSmash B V).hom h
    (asCofSpectrumMap (smashMap f k)) (asCofSpectrumSmash_natural f k)

end StableAdams.EvenPicardSpectrum.MayRectification
