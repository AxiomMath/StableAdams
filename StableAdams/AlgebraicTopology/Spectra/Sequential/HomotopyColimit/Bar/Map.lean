module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.PointedLevel
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Cells
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Cells
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing

@[expose] public section

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.BarCof
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel.RoofConv.Bar StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
open private simplexPoint from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.PointedLevel
open private cellMap from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Cells
open private lev B barSigmaApp sigma_cell from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Spectrum

variable {I : Type u} [SmallCategory I]

section Levels
variable {F G : I ⥤ PtSSet.{u}} (α : F ⟶ G)

private abbrev rawMap := Bisimplicial.diag.map (barMap (Functor.whiskerRight α toSSet))

private theorem section_square : barBaseSection F ≫ rawMap α = 𝟙 _ ≫ barBaseSection G := by
  ext n x
  exact Sigma.ext rfl (heq_of_eq (((α.app (x.1.obj 0)).app n).map_point))

private def quotientMap : reducedLevelBar F ⟶ reducedLevelBar G :=
  pushout.map _ _ _ _ (rawMap α) (𝟙 _) (𝟙 _) (section_square α)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem point_square : barPoint F ≫ quotientMap α = barPoint G := by
  simp [barPoint, quotientMap, pushout.map]

def pointedLevelBarMap : pointedLevelBar F ⟶ pointedLevelBar G where
  app n := ⟨(quotientMap α).app n,
    ConcreteCategory.congr_hom (NatTrans.congr_app (point_square α) n) (simplexPoint n)⟩
  naturality _ _ θ := Pointed.Hom.ext (funext fun x => NatTrans.naturality_apply (quotientMap α) θ x)

theorem pointedLevelBarMap_cell (n : SimplexCategoryᵒᵖ) (σ : ComposableArrows I n.unop.len)
    (x : (F.obj (σ.obj 0)).obj n) :
    ((pointedLevelBarMap α).app n).toFun ((pointedBarCell F n σ).toFun x) =
      (pointedBarCell G n σ).toFun (((α.app (σ.obj 0)).app n).toFun x) := by
  have h : cellMap F ≫ quotientMap α = rawMap α ≫ cellMap G := by
    simp [cellMap, quotientMap, pushout.map]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) ⟨σ, x⟩

theorem pointedLevelBarMap_weak (h : ∀ i, SSetW.IsWeakEquivalence (toSSet.map (α.app i))) :
    SSetW.IsWeakEquivalence (toSSet.map (pointedLevelBarMap α)) :=
  SimplicialModelFunctionComplex.isWeakEquivalence_pushoutMap _ _ _ _ _ _ _ (section_square α)
    (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (SSetW.isWeakEquivalence_id _)
    (real_weak _ h) (SSetW.isWeakEquivalence_id _)

end Levels

variable {F G : I ⥤ Spectrum.{u}} (α : F ⟶ G)

def barSpectrumMap : barSpectrum F ⟶ barSpectrum G where
  f k := pointedLevelBarMap (Functor.whiskerRight α (Spectrum.level k))
  comm k := NatTrans.ext <| funext fun n => PointedSmash.hom_ext fun s y => by
    change ((pointedLevelBarMap (Functor.whiskerRight α (Spectrum.level (k+1)))).app n).toFun
      ((barSigmaApp F k n).toFun (PointedSmash.mk s y)) =
        (barSigmaApp G k n).toFun (PointedSmash.mk s
          (((pointedLevelBarMap (Functor.whiskerRight α (Spectrum.level k))).app n).toFun y))
    induction y using pointedBarCell_induction (lev F k) n with
    | hp => repeat first | erw [Pointed.Hom.map_point] | erw [PointedSmash.mk_point_right]
    | hc σ x =>
      erw [sigma_cell, pointedLevelBarMap_cell, pointedLevelBarMap_cell, sigma_cell]
      exact congrArg (pointedBarCell (lev G (k+1)) n σ).toFun
        (congrFun (congrArg Pointed.Hom.toFun (NatTrans.congr_app ((α.app (σ.obj 0)).comm k) n))
          (PointedSmash.mk s x))

theorem barSpectrumMap_weak_of_levelWeak (h : ∀ i, Spectrum.IsLevelWeakEquivalence (α.app i)) :
    Spectrum.IsLevelWeakEquivalence (barSpectrumMap α) :=
  fun n => pointedLevelBarMap_weak _ (fun i => h i n)

open StableAdams.SequentialDerivedCoequalizer

theorem replacementBarMap_weak (X : WalkingParallelPair ⥤ Stable.{1}) :
    Spectrum.IsStableWeakEquivalence (barSpectrumMap
      (Functor.whiskerLeft (AsSmall.down : AsSmall.{1} WalkingParallelPair ⥤ WalkingParallelPair)
        (augmentation.app X))) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak (barSpectrumMap_weak_of_levelWeak _
    (fun i => (augmentation_level X (ULift.down i)).2))

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
