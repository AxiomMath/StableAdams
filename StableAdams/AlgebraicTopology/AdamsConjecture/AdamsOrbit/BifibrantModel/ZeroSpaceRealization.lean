module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderBarComparison

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.SequentialDerivedCoequalizer
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

open private entrance entrance_natural from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

private abbrev Q := SSetW.weakEquivalences.{1}.Q
private abbrev rawZero (E : Spectrum.{1}) := PtSSet.toSSet.obj (E.E 0)

private abbrev singularRealizedZero (E : Spectrum.{1}) :=
  TopCat.toSSet.obj (SSet.toTop.obj (rawZero E))

private def singularRealizedZeroUnit (E : Spectrum.{1}) :
    Q.obj (rawZero E) ≅ Q.obj (singularRealizedZero E) :=
  Localization.isoOfHom Q SSetW.weakEquivalences (sSetTopAdj.unit.app (rawZero E))
    (KanQuillen.isWeakEquivalence_unit _)

/-- Enter the specified derived zero space from the singular complex of the
actual realized zeroth spectrum level. -/
def placSingularRealizedZeroEntrance (E : Spectrum.{1}) :
    Q.obj (singularRealizedZero E) ⟶ derivedZeroSpace.obj (Ho.obj E) :=
  (singularRealizedZeroUnit E).inv ≫ entrance E

theorem placSingularRealizedZeroEntrance_natural {E F : Spectrum.{1}} (f : E ⟶ F) :
    Q.map (TopCat.toSSet.map (TopCat.ofHom (realizedSpectrumMap f))) ≫
      placSingularRealizedZeroEntrance F =
    placSingularRealizedZeroEntrance E ≫ derivedZeroSpace.map (Ho.map f) := by
  let u := singularRealizedZeroUnit E
  let v := singularRealizedZeroUnit F
  let a := PtSSet.toSSet.map (f.f 0)
  let b := TopCat.toSSet.map (SSet.toTop.map a)
  have h : u.hom ≫ Q.map b = Q.map a ≫ v.hom :=
    (Q.map_comp _ _).symm.trans
      ((congrArg Q.map (sSetTopAdj.unit.naturality a).symm).trans (Q.map_comp _ _))
  apply (cancel_epi u.hom).1
  change u.hom ≫ (Q.map b ≫ v.inv ≫ entrance F) =
    u.hom ≫ ((u.inv ≫ entrance E) ≫ derivedZeroSpace.map (Ho.map f))
  rw [← Category.assoc u.hom (Q.map b), h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact entrance_natural f

variable (p q : ℕ) [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q) (e : sourceComparison p q)

local notation "S" => placStrictAdamsCylinder p q (fractureToKuIsoOfRow p q e)
local notation "K" => placStrictCylinderClassifier p q (fractureToKuIsoOfRow p q e) hpq
local notation "B" => placStrictCylinderToCorrectedActionBarIso p q (fractureToKuIsoOfRow p q e) hpq

end StableAdams.PLocalStableAdamsConjecture
