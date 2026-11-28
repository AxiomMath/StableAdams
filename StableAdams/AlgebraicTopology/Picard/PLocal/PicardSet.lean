module

public import StableAdams.AlgebraicTopology.Picard.PLocal.SmashInverse
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard set of `p`-local spectra

* `IsPicSpectrum p X`: `X` has a smash inverse, `X ∧ Y ≅ S` in `(W_{J_p})⁻¹ CofSp`;
* `PicSet p`: smash-invertible cofibrant spectra modulo isomorphism in `(W_{J_p})⁻¹ CofSp`;
* `sing1_invertible`: the vertex of the singleton family of a smash-invertible spectrum is
  invertible in the actual fibre;
* **`isPic_tensor`**, **`isPic_unit`**: the Picard set is closed under the actual smash and contains the sphere.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty MonoidalCategory
open StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.SectionedFibrationClassification.Shuffle

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.PicardCore

open StableAdams.PicardGammaSpace StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy

variable (p : ℕ)

/-- **Smash-invertible** cofibrant spectra in the ordinary central `p`-local localization. -/
def IsPicSpectrum (X : CofSp) : Prop :=
  ∃ Y : CofSp, Nonempty ((WCW (WJp p)).Q.obj (X ⊗ Y) ≅ (WCW (WJp p)).Q.obj (𝟙_ CofSp))

/-- Isomorphism in `(W_{J_p})⁻¹ CofSp`. -/
def picSetoid : Setoid {X : CofSp // IsPicSpectrum p X} where
  r X X' := Nonempty ((WCW (WJp p)).Q.obj X.1 ≅ (WCW (WJp p)).Q.obj X'.1)
  iseqv := ⟨fun _ => ⟨Iso.refl _⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩

/-- **The Picard set of `p`-local spectra.** -/
def PicSet : Type 1 := Quotient (picSetoid p)

/-- `fib1 (sing1 X) = X ∧ S ≅ X`. -/
def sing1_iso (X : CofSp) :
    (WCW (WJp p)).Q.obj ((fib1 (C := CofSp)).obj ((sing1 (C := CofSp)).obj X)) ≅ (WCW (WJp p)).Q.obj X :=
  qIso p (ρ_ X)

theorem sing1_invertible (X : {X : CofSp // IsPicSpectrum p X}) :
    IsInvertible p (vtx p ((sing1 (C := CofSp)).obj X.1)) :=
  (isInvertible_sing1_iff p X.1).2 X.2

set_option maxHeartbeats 1000000 in
/-- **Smash-invertible spectra are closed under the actual smash**, by the generic closure of invertible
objects under the fibre tensor (`InvertiblePresentation.tensor_invertible`) and `tensor_sing1`. -/
theorem isPic_tensor (X Y : {X : CofSp // IsPicSpectrum p X}) : IsPicSpectrum p (X.1 ⊗ Y.1) := by
  have h := InvertiblePresentation.tensor_invertible (pres p) (pres_monoidal p) _ _ _ (tensor_sing1 p X.1 Y.1)
    (sing1_invertible p X) (sing1_invertible p Y)
  obtain ⟨Z, ⟨i⟩⟩ := (isInvertible_vtx_iff_smash p _).1 h
  rw [fib1_fold_pair] at i
  exact ⟨Z, ⟨qIso p (whiskerRightIso (whiskerLeftIso X.1 (ρ_ Y.1).symm) Z) ≪≫ i⟩⟩

/-- **The sphere is smash-invertible**, by `InvertiblePresentation.unit_invertible` and `unit_vtx`. -/
theorem isPic_unit : IsPicSpectrum p (𝟙_ CofSp) := by
  have h := InvertiblePresentation.unit_invertible (pres p) (pres_monoidal p) _ (unit_vtx p emptyFam)
  obtain ⟨Z, ⟨i⟩⟩ := (isInvertible_vtx_iff_smash p _).1 h
  exact ⟨Z, ⟨i⟩⟩

end StableAdams.AlgebraicPermutativeCategories.PicardCore
