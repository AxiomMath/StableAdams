module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
public import Batteries.Tactic.OpenPrivate
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Functor

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ParallelPairModel
open WalkingParallelPair WalkingParallelPairHom
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

theorem barSpectrumDesc_square {I : Type u} [SmallCategory I] {F G : I ⥤ Spectrum.{u}}
    (α : F ⟶ G) (c : Cocone F) (d : Cocone G) (h : c.pt ⟶ d.pt)
    (w : ∀ i, α.app i ≫ d.ι.app i = c.ι.app i ≫ h) :
    barSpectrumMap α ≫ barSpectrumDesc d = barSpectrumDesc c ≫ h := by
  apply Spectrum.Hom.ext
  funext k
  apply NatTrans.ext
  funext n
  apply pointedBarCell_hom_ext (F ⋙ Spectrum.level k) n
  intro σ x
  change (((barSpectrumDesc d).f k).app n).toFun
    (((pointedLevelBarMap (Functor.whiskerRight α (Spectrum.level k))).app n).toFun _) =
      ((h.f k).app n).toFun ((((barSpectrumDesc c).f k).app n).toFun _)
  erw [pointedLevelBarMap_cell, barSpectrumDesc_cell, barSpectrumDesc_cell]
  exact congrFun (congrArg Pointed.Hom.toFun
    (NatTrans.congr_app (congrArg (fun t : Spectrum.Hom _ _ => t.f k) (w (σ.obj 0))) n)) x

private abbrev pairCocone (X : WalkingParallelPair ⥤ Stable.{1}) :=
  Cocone.ofCofork (F := X) (coequalizer.cofork (X.map left) (X.map right))

variable {X Y : WalkingParallelPair ⥤ Stable.{1}} (f : X ⟶ Y)

theorem twoArrowBarAugmentation_natural :
    barSpectrumMap (Functor.whiskerLeft pairDown f) ≫ twoArrowBarAugmentation Y =
      twoArrowBarAugmentation X ≫ coequalizerFunctor.map f := by
  apply barSpectrumDesc_square (Functor.whiskerLeft pairDown f)
    ((pairCocone X).whisker pairDown) ((pairCocone Y).whisker pairDown)
  rintro ⟨i⟩
  cases i with
  | one => exact (π_coequalizerMap f).symm
  | zero =>
    change f.app zero ≫ (pairCocone Y).ι.app zero =
      (pairCocone X).ι.app zero ≫ coequalizerFunctor.map f
    rw [← (pairCocone Y).w left, ← (pairCocone X).w left, ← Category.assoc, ← f.naturality,
      Category.assoc, Category.assoc]
    exact congrArg (X.map left ≫ ·) (π_coequalizerMap f).symm

private abbrev pairBarFunctor : (WalkingParallelPair ⥤ Stable.{1}) ⥤ Spectrum.{1} :=
  (Functor.whiskeringLeft _ _ _).obj pairDown ⋙ barSpectrumFunctor

open private barRepIso from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer

theorem pairBarToDerived_natural :
    Ho.map (pairBarFunctor.map f) ≫ pairBarToDerived Y =
      pairBarToDerived X ≫ Ho.map (derivedFunctor.map f) := by
  have w := congrArg (fun t => pairBarFunctor.map t) (augmentation.naturality f)
  rw [pairBarFunctor.map_comp, pairBarFunctor.map_comp] at w
  have hw := congrArg Ho.map w
  rw [Ho.map_comp, Ho.map_comp] at hw
  have h := congrArg Ho.map (twoArrowBarAugmentation_natural (replacementFunctor.map f))
  rw [Ho.map_comp, Ho.map_comp] at h
  apply (cancel_epi (barRepIso X).hom).1
  unfold pairBarToDerived
  erw [← Category.assoc, ← hw, Category.assoc, (barRepIso Y).hom_inv_id_assoc,
    Category.assoc (barRepIso X).inv, (barRepIso X).hom_inv_id_assoc]
  exact h

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
