module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.Bifunctor.Descent
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.RightIteratedTensor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Uncurrying, swaps and nerves of pairs

* `uncurry_pre`: uncurrying a restriction, `uncurry (g ≫ f^*) = (f ▷ X) ≫ uncurry g`;
* `swapT A B : A ⊗ B ⟶ B ⊗ A`, the swap of simplicial sets;
* `nu2 : N B × N A ⟶ N(A × B)`, `(y, x) ↦ (x, y)`, with `pairN F = nu2 ≫ nerveF F`
  (`pairN_eq_nu2`) and the swap of `pairN` (`swap_pairN`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe v u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty StableAdams.SectionedFibrationClassification.QCatEnr

section Strict

variable {K K' X E : SSet.{u}}

/-- Uncurrying a restriction. -/
lemma uncurry_pre (g : X ⟶ Fun K E) (f : K' ⟶ K) :
    uncurryM (g ≫ JInv.pre E f) = (f ▷ X) ≫ uncurryM g := by
  rw [← curry_uncurry g, curry_pre, uncurry_curry, uncurry_curry]

/-- The swap `A × B ⟶ B × A`. -/
abbrev swapT (A B : SSet.{u}) : A ⊗ B ⟶ B ⊗ A := lift (snd _ _) (fst _ _)

end Strict

section Pairs

variable {A : Type (max u v)} [Category.{v} A] {B : Type (max u v)} [Category.{v} B]
  {C : Type (max u v)} [Category.{v} C]

/-- The nerve of pairs `N B × N A ⟶ N(A × B)`, `(y, x) ↦ (x, y)`. -/
def nu2 : nerve B ⊗ nerve A ⟶ nerve (A × B) where
  app _ := TypeCat.ofHom fun p => Functor.prod' p.2 p.1
  naturality _ _ _ := rfl

lemma pairN_eq_nu2 (F : A × B ⥤ C) : pairN F = nu2 ≫ nerveF F := rfl

lemma swap_pairN (F : A × A ⥤ C) :
    swapT (nerve A) (nerve A) ≫ pairN F = pairN (CategoryTheory.Prod.swap A A ⋙ F) := rfl

variable {W : MorphismProperty A} [W.IsMultiplicative]

end Pairs

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
