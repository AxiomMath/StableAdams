module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Map
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum
noncomputable section
universe u
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false

variable {I : Type u} [SmallCategory I]

theorem pointedLevelBarMap_id (F : I ⥤ PtSSet.{u}) :
    pointedLevelBarMap (𝟙 F) = 𝟙 _ := by
  apply NatTrans.ext
  funext n
  apply Pointed.Hom.ext
  funext y
  change ((pointedLevelBarMap (𝟙 F)).app n).toFun y = y
  induction y using pointedBarCell_induction F n with
  | hp => exact Pointed.Hom.map_point _
  | hc σ x => exact pointedLevelBarMap_cell (𝟙 F) n σ x

theorem pointedLevelBarMap_comp {F G H : I ⥤ PtSSet.{u}} (α : F ⟶ G) (β : G ⟶ H) :
    pointedLevelBarMap (α ≫ β) = pointedLevelBarMap α ≫ pointedLevelBarMap β := by
  apply NatTrans.ext
  funext n
  apply Pointed.Hom.ext
  funext y
  change ((pointedLevelBarMap (α ≫ β)).app n).toFun y =
    ((pointedLevelBarMap β).app n).toFun (((pointedLevelBarMap α).app n).toFun y)
  induction y using pointedBarCell_induction F n with
  | hp => simp only [Pointed.Hom.map_point]
  | hc σ x =>
    rw [pointedLevelBarMap_cell, pointedLevelBarMap_cell, pointedLevelBarMap_cell]
    rfl

theorem barSpectrumMap_id (F : I ⥤ Spectrum.{u}) : barSpectrumMap (𝟙 F) = 𝟙 _ := by
  apply Spectrum.Hom.ext
  funext k
  change pointedLevelBarMap (Functor.whiskerRight (𝟙 F) (Spectrum.level k)) = 𝟙 _
  exact pointedLevelBarMap_id _

theorem barSpectrumMap_comp {F G H : I ⥤ Spectrum.{u}} (α : F ⟶ G) (β : G ⟶ H) :
    barSpectrumMap (α ≫ β) = barSpectrumMap α ≫ barSpectrumMap β := by
  apply Spectrum.Hom.ext
  funext k
  change pointedLevelBarMap (Functor.whiskerRight (α ≫ β) (Spectrum.level k)) = _
  exact pointedLevelBarMap_comp (Functor.whiskerRight α (Spectrum.level k)) (Functor.whiskerRight β (Spectrum.level k))

def barSpectrumFunctor : (I ⥤ Spectrum.{u}) ⥤ Spectrum.{u} where
  obj := barSpectrum
  map := barSpectrumMap
  map_id := barSpectrumMap_id
  map_comp := barSpectrumMap_comp

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
