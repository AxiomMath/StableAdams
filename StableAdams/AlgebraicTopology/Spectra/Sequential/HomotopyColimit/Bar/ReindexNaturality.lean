module

import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarClassifier
import all StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyColimit.Bar.Map

@[expose] public section

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.FreeSequentialSpectra StableAdams.SequentialMappingCone.SequentialCone
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
set_option backward.isDefEq.respectTransparency false
universe u
set_option maxHeartbeats 2000000

theorem barSpectrumReindex_natural {I A : Type u} [SmallCategory I] [SmallCategory A]
    {F G : I ⥤ Spectrum.{u}} (v : A ⥤ I) (α : F ⟶ G) :
    barSpectrumReindex F v ≫ barSpectrumMap α =
      barSpectrumMap (Functor.whiskerLeft v α) ≫ barSpectrumReindex G v := by
  apply Spectrum.Hom.ext
  funext k
  apply NatTrans.ext
  funext n
  apply pointedBarCell_hom_ext ((v ⋙ F) ⋙ Spectrum.level k) n
  intro σ x
  change ((pointedLevelBarMap (Functor.whiskerRight α (Spectrum.level k))).app n).toFun
    (((pointedLevelBarReindex v (F ⋙ Spectrum.level k)).app n).toFun _) =
    ((pointedLevelBarReindex v (G ⋙ Spectrum.level k)).app n).toFun
      (((pointedLevelBarMap (Functor.whiskerRight (Functor.whiskerLeft v α) (Spectrum.level k))).app n).toFun _)
  let β := Functor.whiskerRight α (Spectrum.level k)
  let γ := Functor.whiskerRight (Functor.whiskerLeft v α) (Spectrum.level k)
  have hl := (congrArg ((pointedLevelBarMap β).app n).toFun
    (pointedBarCell_reindex (F ⋙ Spectrum.level k) n v σ x)).trans
      (pointedLevelBarMap_cell β n (σ ⋙ v) x)
  have hr := (congrArg ((pointedLevelBarReindex v (G ⋙ Spectrum.level k)).app n).toFun
    (pointedLevelBarMap_cell γ n σ x)).trans
      (pointedBarCell_reindex (G ⋙ Spectrum.level k) n v σ _)
  exact hl.trans hr.symm

open private markedF QX qPairUnit downNat from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.Bar.ParallelPairBarClassifier
open private reindexIso from StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Bar.ToDerivedCoequalizer

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)

private abbrev qu := Functor.whiskerLeft (downNat ⋙ markedF p q) qUnitNat

end StableAdams.PLocalStableAdamsConjecture.OrbitIndex.Ray
