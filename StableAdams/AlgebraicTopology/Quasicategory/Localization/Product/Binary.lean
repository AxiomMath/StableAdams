module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Descent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.Associator
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.FirstVariableSection
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.SecondVariableSection
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.BraidingUnitors
import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Uniqueness
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of the uncurried descended bifunctor

* `jHom_lift`: pairing carries `J`-homotopies to `J`-homotopies;
* `restr_descU`: for a relative bifunctor `F : (A × B, W × V) ⟶ (C, U)`, the uncurried descended
  bifunctor `descU F : L(B, V) ⊗ L(A, W) ⟶ L(C, U)` restricts along `ℓ_B ⊗ ℓ_A` to `ℓ_C ∘ N F` up
  to `J`-homotopy: `(ℓ_B ⊗ ℓ_A) ≫ descU F ≃ pairN F ≫ ℓ_C`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty

section JHom

variable {X Y Z E : SSet.{u}}

/-- **Pairing carries `J`-homotopies to `J`-homotopies.** -/
def jHom_lift {a a' : X ⟶ Y} {b b' : X ⟶ Z} (H₁ : JHomotopy a a') (H₂ : JHomotopy b b') :
    JHomotopy (lift a b) (lift a' b') where
  H := lift H₁.H H₂.H
  h₀ := by rw [comp_lift, H₁.h₀, H₂.h₀]
  h₁ := by rw [comp_lift, H₁.h₁, H₂.h₁]

lemma pre_id' (K E : SSet.{u}) : JInv.pre E (𝟙 K) = 𝟙 (Fun K E) := by
  ext U h
  change (𝟙 K ▷ _) ≫ (h : K ⊗ _ ⟶ E) = (h : K ⊗ _ ⟶ E)
  rw [MonoidalCategory.id_whiskerRight]
  exact Category.id_comp (h : K ⊗ _ ⟶ E)

end JHom

section Restrict

variable {A : Type (max u v)} [Category.{v} A] {B : Type (max u v)} [Category.{v} B]
  {C : Type (max u v)} [Category.{v} C]
  {W : MorphismProperty A} {V : MorphismProperty B} {U : MorphismProperty C}
  [W.IsMultiplicative] [V.IsMultiplicative] [U.IsMultiplicative]

/-- **The uncurried descended bifunctor restricts to `ℓ ∘ N F`**:
`(ℓ_B ⊗ ℓ_A) ≫ descU F ≃ pairN F ≫ ℓ_C`. -/
theorem restr_descU {F : A × B ⥤ C} (hF : W.prod V ≤ U.inverseImage F) :
    Nonempty (JHomotopy ((ell V ⊗ₘ ell W) ≫ descU hF) (pairN F ≫ ell U)) := by
  obtain ⟨h1⟩ := descF_restrict_outer hF
  obtain ⟨H⟩ := jHom_trans ⟨CTest.JHomotopy.post h1 (JInv.pre (LL U) (ell V))⟩ (descF_restrict_inner hF)
  obtain ⟨H'⟩ := uncurry_jHom H
  have eL : uncurryM ((ell W ≫ descF hF) ≫ JInv.pre (LL U) (ell V)) = (ell V ⊗ₘ ell W) ≫ descU hF := by
    rw [uncurry_pre, uncurry_comp, descU, ← Category.assoc, ← MonoidalCategory.tensorHom_def]
  have eR : uncurryM (cur1 U F) = pairN F ≫ ell U := by rw [cur1, uncurry_curry]
  exact ⟨jCast H' eL eR⟩

end Restrict

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
