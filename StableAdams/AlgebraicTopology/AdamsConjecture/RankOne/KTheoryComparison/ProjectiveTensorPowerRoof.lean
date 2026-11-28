module

import all StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.LineSectionRealization
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.BURealization
import all StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
import all StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.WeakEquivalenceLocalization
public import StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.EilenbergMacLane
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.Cylinder

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.EtaleHomotopyType StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
noncomputable section
namespace StableAdams.PLocalStableAdamsConjecture
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
open private representative_into_kan from StableAdams.AlgebraicTopology.AdamsConjecture.ZeroSpace.AdamsOrbits
open private unitIso from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.LineSectionRealization

private theorem roofSquare {X Y : SSet.{1}} (r : X ⟶ X) (t : Y ⟶ Y)
    (h : ∀ f : C(SSet.toTop.obj X,SSet.toTop.obj Y),
      (f.comp (SSet.toTop.map r).hom).Homotopic ((SSet.toTop.map t).hom.comp f))
    (a : toHo.obj X ⟶ toHo.obj Y) : toHo.map r ≫ a = a ≫ toHo.map t := by
  let Z := TopCat.toSSet.obj (SSet.toTop.obj Y)
  have : SSet.KanComplex Z := inferInstanceAs (SSet.KanComplex (TopCat.toSSet.obj _))
  obtain ⟨g,hg⟩ := representative_into_kan (X := X) (Y := Z) (a ≫ (unitIso Y).hom)
  let f := (sSetTopAdj.homEquiv X (SSet.toTop.obj Y)).symm g
  have hf : sSetTopAdj.unit.app X ≫ TopCat.toSSet.map f = g :=
    (sSetTopAdj.homEquiv X _).apply_symm_apply g
  obtain ⟨H⟩ := h f.hom
  have hs := Q_map_eq_of_homotopy (StableAdams.SectionedFibrationClassification.SingCyl.singHomotopy
    (f₀ := SSet.toTop.map r ≫ f) (f₁ := f ≫ SSet.toTop.map t) H.toContinuousMap H.map_zero_left H.map_one_left)
  have nt : toHo.map t ≫ (unitIso Y).hom = (unitIso Y).hom ≫ toHo.map (TopCat.toSSet.map (SSet.toTop.map t)) :=
    (toHo.map_comp _ _).symm.trans ((congrArg toHo.map (sSetTopAdj.unit.naturality t)).trans (toHo.map_comp _ _))
  apply (cancel_mono (unitIso Y).hom).1
  rw [Category.assoc,Category.assoc,nt,← Category.assoc a,← hg,← toHo.map_comp,← toHo.map_comp,← hf]
  have n := sSetTopAdj.unit.naturality r
  change r ≫ sSetTopAdj.unit.app X = sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (SSet.toTop.map r) at n
  rw [← Category.assoc r,n,Category.assoc,Category.assoc,← TopCat.toSSet.map_comp,← TopCat.toSSet.map_comp]
  exact (toHo.map_comp _ _).trans ((congrArg (toHo.map (sSetTopAdj.unit.app X) ≫ ·) hs).trans (toHo.map_comp _ _).symm)

open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open private map_realizedULift from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.BURealization
open private liftSSet from StableAdams.AlgebraicTopology.KTheory.Connective.ZeroSpace.IntegerTimesBU
open private markedFracture from StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace

private abbrev G := TopCat.of (Ginf 1)
private abbrev K := TopCat.toSSet.obj G
private abbrev tensor (q : ℕ) := TopCat.ofHom (stableProjectiveTensorPower q)

theorem placStableProjectiveTensor_markedRoof (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hpq : p ≠ q) (J : Vec 1) (hJ : Iv J 0 = 1)
    (a : toHo.obj (liftSSet.obj K) ⟶ toHo.obj (((RF.obj (markedFracture p q)).X.sec 1 J).obj (zeroRS 1))) :
    toHo.map (liftSSet.map (TopCat.toSSet.map (tensor q))) ≫ a = a ≫ toHo.map (placMarkedUnaryZeroAdams p q J) := by
  apply roofSquare
  intro F
  obtain ⟨e,he⟩ := CWHEP.homotopyEquiv_of_weakEquivalence_cwType
    (RealizationCW.hasCWType K) (StableAdams.SequentialMappingCone.GeometricGrassmannianCW.ginf_hasCWType 1)
    (sSetTopAdj.counit.app G).hom (SingularCounitTriad.isCubicalWeakEquivalence_counit G)
  let E := (realULiftHomeo.{1,0} K).toHomotopyEquiv.trans e
  let R := (SSet.toTop.map (liftSSet.map (TopCat.toSSet.map (tensor q)))).hom
  let M := (SSet.toTop.map (placMarkedUnaryZeroAdams p q J)).hom
  have natural : E.toFun.comp R = (stableProjectiveTensorPower q).comp E.toFun := by
    apply ContinuousMap.ext
    intro x
    change e.toFun ((realULiftHomeo K) (R x)) = stableProjectiveTensorPower q (e.toFun ((realULiftHomeo K) x))
    rw [he]
    dsimp only [R]
    rw [map_realizedULift]
    change (sSetTopAdj.counit.app G).hom ((realULiftHomeo K) ((realULiftHomeo K).symm _)) = _
    rw [Homeomorph.apply_symm_apply]
    exact ConcreteCategory.congr_hom (sSetTopAdj.counit.naturality (tensor q)) _
  have hu := (ContinuousMap.Homotopic.refl F).comp E.left_inv
  have hs := ((fractureAdamsOperation_stableProjectiveTensorPower_square p q hpq J hJ
    (F.comp E.invFun)).symm).comp (ContinuousMap.Homotopic.refl E.toFun)
  have eqn : (F.comp (E.invFun.comp E.toFun)).comp R =
      ((F.comp E.invFun).comp (stableProjectiveTensorPower q)).comp E.toFun :=
    ContinuousMap.ext fun x => congrArg (fun y => F (E.invFun y)) (ContinuousMap.congr_fun natural x)
  exact (hu.symm.comp (.refl R)).trans ((eqn.symm ▸ hs).trans ((ContinuousMap.Homotopic.refl M).comp hu))

end StableAdams.PLocalStableAdamsConjecture
