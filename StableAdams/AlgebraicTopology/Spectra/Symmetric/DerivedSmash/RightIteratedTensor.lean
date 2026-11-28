module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.DerivedSmash.LeftIteratedTensor
public import StableAdams.AlgebraicTopology.Quasicategory.CatInfty.Composition

@[expose] public section

/-!
# Constant and tensor products of `J`-homotopies

Strict lemmas on simplicial sets: the constant `J`-homotopy (`jHom_refl`), the tensor product of
`J`-homotopies (`tensor_jHom`), and the restriction of a currying in the curried variable
(`curry_pre`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial
  Opposite

universe u

noncomputable section

namespace StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

open _root_.SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.PW StableAdams.SectionedFibrationClassification.QCat
  StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.CTest StableAdams.GammaSpaceHomotopyTheory.LocalizedFunctorJHomotopy StableAdams.GammaSpaceHomotopyTheory.MarkedCoreRestriction
  StableAdams.GammaSpaceHomotopyTheory.HammockUniversalProperty StableAdams.SectionedFibrationClassification.QCatEnr

section Strict

variable {K K' X X' Y Y' E E' F F' G P R : SSet.{u}}

/-- The constant `J`-homotopy. -/
def jHom_refl (a : X ⟶ P) : JHomotopy a a where
  H := fst X J.{u} ≫ a
  h₀ := by rw [← Category.assoc, lift_fst, Category.id_comp]
  h₁ := by rw [← Category.assoc, lift_fst, Category.id_comp]

/-- **The tensor product of `J`-homotopies.** -/
def tensor_jHom {a a' : X ⟶ P} {b b' : Y ⟶ R} (H₁ : JHomotopy a a') (H₂ : JHomotopy b b') :
    JHomotopy (a ⊗ₘ b) (a' ⊗ₘ b') where
  H := lift (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ H₁.H) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ H₂.H)
  h₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, tensorHom_fst,
        show lift (𝟙 (X ⊗ Y)) (SSet.const (jVertex 0)) ≫ lift (fst (X ⊗ Y) J.{u} ≫ fst X Y) (snd (X ⊗ Y) J.{u})
          = fst X Y ≫ lift (𝟙 X) (SSet.const (jVertex 0)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]),
        Category.assoc, H₁.h₀]
    · rw [Category.assoc, lift_snd, ← Category.assoc, tensorHom_snd,
        show lift (𝟙 (X ⊗ Y)) (SSet.const (jVertex 0)) ≫ lift (fst (X ⊗ Y) J.{u} ≫ snd X Y) (snd (X ⊗ Y) J.{u})
          = snd X Y ≫ lift (𝟙 Y) (SSet.const (jVertex 0)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]),
        Category.assoc, H₂.h₀]
  h₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, tensorHom_fst,
        show lift (𝟙 (X ⊗ Y)) (SSet.const (jVertex 1)) ≫ lift (fst (X ⊗ Y) J.{u} ≫ fst X Y) (snd (X ⊗ Y) J.{u})
          = fst X Y ≫ lift (𝟙 X) (SSet.const (jVertex 1)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]),
        Category.assoc, H₁.h₁]
    · rw [Category.assoc, lift_snd, ← Category.assoc, tensorHom_snd,
        show lift (𝟙 (X ⊗ Y)) (SSet.const (jVertex 1)) ≫ lift (fst (X ⊗ Y) J.{u} ≫ snd X Y) (snd (X ⊗ Y) J.{u})
          = snd X Y ≫ lift (𝟙 Y) (SSet.const (jVertex 1)) from
          CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const]),
        Category.assoc, H₂.h₁]

/-- Restriction of a currying in the curried variable. -/
lemma curry_pre (Gm : K ⊗ X ⟶ E) (f : K' ⟶ K) :
    curryM Gm ≫ JInv.pre E f = curryM ((f ▷ X) ≫ Gm) := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change (f ▷ _) ≫ (K ◁ SSet.yonedaEquiv.symm x) ≫ Gm = (K' ◁ SSet.yonedaEquiv.symm x) ≫ (f ▷ X) ≫ Gm
  rw [← Category.assoc, ← Category.assoc, whisker_exchange]

end Strict

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

variable (W : MorphismProperty SymmetricSpectrum) [CofW W] [W.IsMultiplicative]

end StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

end
