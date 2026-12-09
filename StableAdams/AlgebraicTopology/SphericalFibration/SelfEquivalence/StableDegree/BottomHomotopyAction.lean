module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.FundamentalGroup.RankOneEvaluation.SelfMapOfRealization
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.Degree.UnitDegree
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.BottomClassCoordinate
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Topology StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree StableAdams.SectionedFibrationClassification.CBar

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev X := singularLocalTwoSphere p
private abbrev E := smallPowerTensorHomeo (X p) m

private def smallEquiv : BasedHomotopyEquiv (RV (X p) (m+1)) (commonRealPointed (X p) m).X
    (rpt (X p) (m+1)) (commonRealPointed (X p) m).pt where
  toFun := ⟨E p m, (E p m).continuous⟩
  invFun := ⟨(E p m).symm, (E p m).symm.continuous⟩
  map_base := smallPowerTensorHomeo_point (X p) m
  inv_map_base := (E p m).symm_apply_eq.mpr (smallPowerTensorHomeo_point (X p) m).symm
  left := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id _) _).cast
    (ContinuousMap.ext fun x => ((E p m).symm_apply_apply x).symm) rfl
  right := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id _) _).cast
    (ContinuousMap.ext fun x => ((E p m).apply_symm_apply x).symm) rfl

private abbrev nativeBottom := Additive (HomotopyGroup (Fin (2*m+2)) _ (commonRealPointed (X p) m).pt)

def originalMayNativeBottomCoord : nativeBottom p m ≃+ PLocal.R p := by
  let e := (smallEquiv p m).symm
  let h : ContinuousMap.HomotopyEquiv _ _ :=
    ⟨e.toFun, e.invFun, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩
  let t := MulEquiv.ofBijective (HomotopyGroup.mapHom (N := Fin (2*m+2)) e.toFun e.map_base)
    (StrictLocalizationHomotopy.bijective_map_of_bijective_sffc01 e.toFun e.map_base
      ((Serre.isCubicalWeakEquivalence_of_homotopyEquiv h).2.2 (2*m+2) _))
  exact t.toAdditive.trans (originalMayPositivePiCoord p m)

theorem nativeConstantLabelAtPoint_bottomAction (g : SM (X p) (m+1)) (x : nativeBottom p m) :
    let u := nativeConstantLabelAtPoint (X p) g
    originalMayNativeBottomCoord p m (piEnd ⟨u.f, u.map_pt⟩ x) =
      originalMayNativeBottomCoord p m x * ↑(originalMayPositiveLabelDegree p m g) := by
  let e := (smallEquiv p m).symm
  let u := nativeConstantLabelAtPoint (X p) g
  let v := originalMayPositiveLabelMap p m g
  let y := Additive.ofMul (HomotopyGroup.map e.toFun e.map_base x.toMul)
  rw [originalMayPositiveLabelDegree_coe]
  refine Eq.trans ?_ (originalMayPositivePiCoord_map p m v y)
  apply congrArg (originalMayPositivePiCoord p m)
  change HomotopyGroup.map e.toFun e.map_base (HomotopyGroup.map u.f u.map_pt x.toMul) =
    HomotopyGroup.map v.1 v.2 (HomotopyGroup.map e.toFun e.map_base x.toMul)
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  have H : e.toFun.comp u.f = v.1.comp e.toFun :=
    ContinuousMap.ext fun z => (E p m).symm_apply_apply (sv g ((E p m).symm z))
  congr 1

end StableAdams.EvenPicardSpectrum.MayRectification
