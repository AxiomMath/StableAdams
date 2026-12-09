module

public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.LaxConeAlgebra
public import StableAdams.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Localization.CofibrantSymmetricSpectra
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RelNerve
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u

variable {B D : Type u} [SmallCategory B] [SmallCategory D]

def relNerveAlongSimp {q : ℕ} (T : B ⥤ D) (Y : D ⥤ SSet.{u})
    (s : Simp (T ⋙ Y) q) : Simp Y q where
  b := s.b ⋙ T
  y := s.y
  compat := s.compat

def relNerveAlong (T : B ⥤ D) (Y : D ⥤ SSet.{u}) : RN (T ⋙ Y) ⟶ RN Y where
  app U := ↾fun s ↦ relNerveAlongSimp T Y (s : Simp (T ⋙ Y) U.unop.len)
  naturality U V θ := by
    ext s
    change Simp (T ⋙ Y) U.unop.len at s
    apply Simp.ext' rfl
    intro J hJ
    change restr θ.unop J ≫ s.y _ _ ≫ eqToHom _ =
      (restr θ.unop J ≫ s.y _ _ ≫ eqToHom _) ≫ eqToHom _
    exact (Category.comp_id _).symm

theorem relNerveAlong_over (T : B ⥤ D) (Y : D ⥤ SSet.{u}) :
    relNerveAlong T Y ≫ proj Y = proj (T ⋙ Y) ≫ nerveMap T := rfl

variable {A : Type 1} [SmallCategory A] (T : A ⥤ CoCart.FinS.{1})

/-- Suspend native ordered labels through the original weak localization and its finite-pointed diagram. -/
def spectrumOverTagOfLax (p : ℕ)
    (X : LaxCone (T ⋙ pushCat.{0, 1} CofSp)) :
    nerve A ⟶ RN (specY (WJp p)) :=
  laxSec X ≫ relNerveAlong T (NF (pushCat.{0, 1} CofSp)) ≫
    RelNerve.map (ellNat (WCW (WJp p)) (WCW_iso _) (WCW_tensor _))

theorem spectrumOverTagOfLax_over (p : ℕ) (X : LaxCone (T ⋙ pushCat.{0, 1} CofSp)) :
    spectrumOverTagOfLax T p X ≫ proj (specY (WJp p)) = nerveMap T := by
  have hs : laxSec X ≫ proj (T ⋙ NF (pushCat.{0, 1} CofSp)) = 𝟙 _ := laxSec_proj X
  rw [spectrumOverTagOfLax, Category.assoc, Category.assoc, map_proj,
    relNerveAlong_over, ← Category.assoc, hs, Category.id_comp]

variable {K : SSet.{1}} (π : K ⟶ CoCart.NFin.{1})

end StableAdams.EvenPicardSpectrum.MayRectification
