module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.PreservesWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Smash.PointedSmashIso
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "fromPt" => StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed

theorem pointwiseTensorIso_natural {A B C D : PtSSet.{0}} (f : A ⟶ B) (g : C ⟶ D) :
    ((fromPt).map f ⊗ₘ (fromPt).map g) ≫ (pointwiseTensorIso B D).hom =
      (pointwiseTensorIso A C).hom ≫ (fromPt).map (smashMap f g) := by
  apply PointedSSet.tensor_ext
  intro U x y
  change (pointwiseTensorIso B D).hom.right.app U
      (((fromPt).map f ⊗ₘ (fromPt).map g).right.app U (PointedSSet.smashMk x y)) =
    ((fromPt).map (smashMap f g)).right.app U
      ((pointwiseTensorIso A C).hom.right.app U (PointedSSet.smashMk x y))
  rw [PointedSSet.tensorHom_app_smashMk]
  let x' : B.obj U := (f.app U).toFun x
  let y' : D.obj U := (g.app U).toFun y
  change (pointwiseTensorIso B D).hom.right.app U (PointedSSet.smashMk x' y') =
    ((fromPt).map (smashMap f g)).right.app U
      ((pointwiseTensorIso A C).hom.right.app U (PointedSSet.smashMk x y))
  exact (pointwiseTensorIso_mk B D U x' y').trans
    ((congrArg (((fromPt).map (smashMap f g)).right.app U) (pointwiseTensorIso_mk A C U x y)).symm)

private theorem nativeCofObj (A : PtSSet.{0}) :
    (asCofSpectrum A).obj = (freeSpectrum 0).obj ((fromPt).obj A) := rfl

private theorem nativeTensor_hom (A B : PtSSet.{0}) :
    (asCofSpectrumSmash A B).hom.hom = Functor.LaxMonoidal.μ (freeSpectrum 0)
      ((fromPt).obj A) ((fromPt).obj B) ≫ (freeSpectrum 0).map (pointwiseTensorIso A B).hom := rfl

private theorem nativeTensor_map_hom {A B : PtSSet.{0}} (f : A ⟶ B) :
    (asCofSpectrumMap f).hom = (freeSpectrum 0).map ((fromPt).map f) := rfl

private theorem nativeCofTensor_hom {A B C D : CofSp} (f : A ⟶ B) (g : C ⟶ D) :
    (f ⊗ₘ g).hom = f.hom ⊗ₘ g.hom := rfl

set_option maxHeartbeats 1000000 in
theorem asCofSpectrumSmash_natural {A B C D : PtSSet.{0}} (f : A ⟶ B) (g : C ⟶ D) :
    (asCofSpectrumMap f ⊗ₘ asCofSpectrumMap g) ≫ (asCofSpectrumSmash B D).hom =
      (asCofSpectrumSmash A C).hom ≫ asCofSpectrumMap (smashMap f g) := by
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, nativeTensor_hom, nativeTensor_map_hom,
    nativeCofTensor_hom, nativeCofObj, Category.assoc]
  rw [reassoc_of% (Functor.LaxMonoidal.μ_natural (freeSpectrum 0) ((fromPt).map f) ((fromPt).map g)),
    ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, pointwiseTensorIso_natural]

end StableAdams.EvenPicardSpectrum.MayRectification
