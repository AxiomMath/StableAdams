module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.LocalizedBUToZeroSpace
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.ProjectiveTensorPowerAdams
import all StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.BURealization
import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
public import StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LocalizationHomotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SimplicialHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderClassifier
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.CylinderZeroHomotopy

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.EtaleHomotopyType
open StableAdams.FreeSequentialSpectra StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture

set_option backward.isDefEq.respectTransparency false
attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

open private sourceComparison from StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.KTheoryComparison.SectionToLocalizedBU
open private raw spaceHo from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOrbit.BifibrantModel.ZeroSpace
open private liftSSet from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private map_realizedULift from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.BURealization
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits

/-- The geometric projective stage, with its full simplicial singular model. -/
abbrev placProjectiveSingular : SSet.{1} :=
  liftSSet.obj (TopCat.toSSet.obj (TopCat.of (Ginf 1)))

/-- The actual geometric tensor power on the projective line classifier. -/
def placProjectivePowerMap (q : ℕ) : placProjectiveSingular ⟶ placProjectiveSingular :=
  liftSSet.map (TopCat.toSSet.map (TopCat.ofHom (stableProjectiveTensorPower q)))

variable (p : ℕ) [Fact p.Prime]

/-- One projective entrance into the fixed strict zeroth space, shared by all q. -/
def placProjectiveVirtualEntrance : placProjectiveSingular ⟶ intTimesLocalBU p := by
  let _ := intTimesLocalBU_kan p
  exact (representative_into_kan (placKuStableProjectiveEntrance p)).choose

theorem placProjectiveVirtualEntrance_map :
    spaceHo.map (placProjectiveVirtualEntrance p) = placKuStableProjectiveEntrance p := by
  let _ := intTimesLocalBU_kan p
  exact (representative_into_kan (placKuStableProjectiveEntrance p)).choose_spec

abbrev placProjectiveStrictEntrance : placProjectiveSingular ⟶ raw (placKuBifibrant p) :=
  placProjectiveVirtualEntrance p ≫ placVirtualBUToBifibrantZero p

variable (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) (e : sourceComparison p q)
  (he : IsZeroSectionZigzag _ _ e)

private abbrev strictAdams := (placStrictConjAdams p q (fractureToKuIsoOfRow p q e) : Spectrum.Hom _ _)

/-- On the universal line the strict marked endomorphism intertwines with actual
tensor power through the fixed entrance, prior to any choice of classifier. -/
def placProjectiveToStrictAdams_homotopy :
    SSet.Homotopy
      (placProjectiveStrictEntrance p ≫ PtSSet.toSSet.map ((strictAdams p q e).f 0))
      (placProjectivePowerMap q ≫ placProjectiveStrictEntrance p) := by
  let _ : SSet.KanComplex (raw (placKuBifibrant p)) :=
    ((SequentialStableModelStructure.isFibrant_stable_iff (placKuBifibrant p)).1 inferInstance).2 0
  apply Nonempty.some
  apply homotopy_of_toHo_map_eq
  apply (cancel_mono (placKuBifibrantZeroBUIso p).hom).1
  simp only [placProjectiveStrictEntrance, spaceHo.map_comp, Category.assoc,
    placVirtualBUToBifibrantZero_map, placStrictAdamsZero_comparison,
    Iso.inv_hom_id_assoc, placProjectiveVirtualEntrance_map, Iso.inv_hom_id, Category.comp_id]
  exact (placKuStableProjectiveTensorPower_adams p q hpq e he).symm

private abbrev realPower := (SSet.toTop.map (placProjectivePowerMap q)).hom
private abbrev strictBase := base (𝟙 _) (strictAdams p q e)
private abbrev projectiveBase :=
  (SSet.toTop.map (placProjectiveStrictEntrance p ≫ PtSSet.toSSet.map ((strictBase p q e).f 0))).hom

private def projectiveCylinderHomotopy :
    (projectiveBase p q e).Homotopy ((projectiveBase p q e).comp (realPower q)) := by
  let i := placProjectiveStrictEntrance p
  let ψ := strictAdams p q e
  let b := strictBase p q e
  let H := placStrictCylinderPrism_zeroHomotopy ψ (𝟙 (placStrictAdamsCylinder p q (fractureToKuIsoOfRow p q e)))
  let R := StableAdams.EvenPicardSpectrum.MayRectification.realizedPrism H.h H.h₀ H.h₁
    StableAdams.EvenPicardSpectrum.MayRectification.realizedPrismInterval
  let A := HoLim.Homotopy.postcomp' (placProjectiveToStrictAdams_homotopy p q hpq e he)
    (PtSSet.toSSet.map (b.f 0))
  let E := StableAdams.EvenPicardSpectrum.MayRectification.realizedPrism A.h A.h₀ A.h₁
    StableAdams.EvenPicardSpectrum.MayRectification.realizedPrismInterval
  refine ((R.compContinuousMap (SSet.toTop.map i).hom).cast ?_ ?_).trans (E.cast rfl ?_)
  · change (SSet.toTop.map i ≫ SSet.toTop.map (PtSSet.toSSet.map
      ((b ≫ 𝟙 _).f 0))).hom = (SSet.toTop.map (i ≫ PtSSet.toSSet.map (b.f 0))).hom
    rw [Category.comp_id]
    simp only [← SSet.toTop.map_comp]
  · change (SSet.toTop.map i ≫ SSet.toTop.map (PtSSet.toSSet.map
      ((ψ ≫ b ≫ 𝟙 _).f 0))).hom =
      (SSet.toTop.map ((i ≫ PtSSet.toSSet.map (ψ.f 0)) ≫ PtSSet.toSSet.map (b.f 0))).hom
    rw [Category.comp_id, Category.assoc]
    have hb : PtSSet.toSSet.map ((ψ ≫ b).f 0) =
        PtSSet.toSSet.map (ψ.f 0) ≫ PtSSet.toSSet.map (b.f 0) :=
      PtSSet.toSSet.map_comp _ _
    rw [hb]
    simp only [← SSet.toTop.map_comp]
  · change (SSet.toTop.map ((placProjectivePowerMap q ≫ i) ≫ PtSSet.toSSet.map (b.f 0))).hom =
      (SSet.toTop.map (placProjectivePowerMap q) ≫ SSet.toTop.map
        (i ≫ PtSSet.toSSet.map (b.f 0))).hom
    rw [Category.assoc, SSet.toTop.map_comp]

/-- The ordinary projective tensor-power mapping torus maps to the realized
strict cylinder before choosing a classifier. -/
def placProjectiveTorusToStrictCylinderZero :=
  descHomotopy (realPower q) (projectiveBase p q e) (projectiveCylinderHomotopy p q hpq e he)

theorem placProjectiveTorusToStrictCylinderZero_vertex (x : SSet.toTop.obj placProjectiveSingular) :
    placProjectiveTorusToStrictCylinderZero p q hpq e he (vertex (realPower q) x) =
      projectiveBase p q e x := rfl

end StableAdams.PLocalStableAdamsConjecture
