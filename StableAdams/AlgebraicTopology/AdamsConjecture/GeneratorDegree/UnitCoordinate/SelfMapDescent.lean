module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.UnitCoordinate.LocalizedSphereModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.AlgebraicTopology.SingularHomology.SelfMapDegree.DescentHomotopyRel
import StableAdams.AlgebraicTopology.Localization.SuspensionSpectrum.HomotopyInvarianceCGWH
import StableAdams.AlgebraicTopology.Localization.Sphere.SmallModel.RealizedMultiplication
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SmashPow StableAdams.ArithmeticFractureSquare.Telescope StableAdams.RankOneFiberDegree
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero
open StableAdams.EvenPicardSpectrum.MayRectification StableAdams.LocalizedTwoSphere.TwoSphereAdamsDegree
open StableAdams.AlgebraicPermutativeCategories.KuSpectrumComparison StableAdams.PLocalPicardGroup.InvertibleSpectra
open StableAdams.SectionedFibrationClassification.CBar StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

local notation "X" p => singularLocalTwoSphere p
local notation "F" p => rankOneFactors (X p) rankOne

def nativeUnaryRealCGWH (p : ℕ) [Fact p.Prime] : PtCGWH.{0} :=
  PtCGWH.of (RV (smallPointed (X p)) 1) PtCGWH.isWeakHausdorff_of_t2
    (rpt (smallPointed (X p)) 1)

def literalRankOneSmallHomeo (p : ℕ) [Fact p.Prime] (j : Fin 1) :
    (F p).Y j ≃ₜ nativeUnaryRealCGWH p := by
  have h : j = 0 := Subsingleton.elim _ _
  subst j
  exact smallPowerTensorHomeo (X p) 0

theorem literalRankOneSmallHomeo_base (p : ℕ) [Fact p.Prime] (j : Fin 1) :
    literalRankOneSmallHomeo p j ((F p).y₀ j) = (nativeUnaryRealCGWH p).pt := by
  have h : j = 0 := Subsingleton.elim _ _
  subst j
  exact smallPowerTensorHomeo_point (X p) 0

private def smallToLiteral (p : ℕ) [Fact p.Prime] (j : Fin 1) :
    BasedHomotopyEquiv (nativeUnaryRealCGWH p) ((F p).Y j)
      (nativeUnaryRealCGWH p).pt ((F p).y₀ j) where
  toFun := ⟨(literalRankOneSmallHomeo p j).symm, (literalRankOneSmallHomeo p j).symm.continuous⟩
  invFun := ⟨literalRankOneSmallHomeo p j, (literalRankOneSmallHomeo p j).continuous⟩
  map_base := by
    change (literalRankOneSmallHomeo p j).symm (nativeUnaryRealCGWH p).pt = (F p).y₀ j
    rw [← literalRankOneSmallHomeo_base p j, Homeomorph.symm_apply_apply]
  inv_map_base := literalRankOneSmallHomeo_base p j
  left := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id (nativeUnaryRealCGWH p : Type)) _).cast
    (ContinuousMap.ext fun x ↦ ((literalRankOneSmallHomeo p j).apply_symm_apply x).symm) rfl
  right := (ContinuousMap.HomotopyRel.refl (ContinuousMap.id ((F p).Y j)) _).cast
    (ContinuousMap.ext fun x ↦ ((literalRankOneSmallHomeo p j).symm_apply_apply x).symm) rfl

variable (p : ℕ) [Fact p.Prime] (j : Fin 1)
variable (l : C((F p).Y j, (F p).Y j)) (hl : l ((F p).y₀ j) = (F p).y₀ j)

def nativeUnaryFrameTopMap : nativeUnaryRealCGWH p ⟶ nativeUnaryRealCGWH p :=
  ⟨(smallToLiteral p j).invFun.comp (l.comp (smallToLiteral p j).toFun), by
    simp only [ContinuousMap.comp_apply, (smallToLiteral p j).map_base, hl,
      (smallToLiteral p j).inv_map_base]⟩

def nativeUnaryFrameSimpMap :
    maySingularPower (smallPointed (X p)) 1 ⟶ maySingularPower (smallPointed (X p)) 1 :=
  PtTop.singMap ⟨(nativeUnaryFrameTopMap p j l hl).toFun,
    (nativeUnaryFrameTopMap p j l hl).map_pt⟩

def nativeUnaryFrameDescent : localizedSphere p ⟶ localizedSphere p :=
  ⟨descendedFrameMap (literalRankOneFactorModel p j) l,
    descendedFrameMap_base (literalRankOneFactorModel p j) l hl⟩

def nativeUnarySpecifiedModel :
    BasedHomotopyEquiv (nativeUnaryRealCGWH p) (localizedSphere p)
      (nativeUnaryRealCGWH p).pt (localizedSphere p).pt :=
  (smallToLiteral p j).trans (literalRankOneFactorModel p j)

theorem nativeUnaryFrameSigmaMap :
    (obPF p).map (asCofSpectrumMap (nativeUnaryFrameSimpMap p j l hl)) =
      (sigmaP p).map (nativeUnaryFrameTopMap p j l hl) := rfl

def nativeUnaryFrameDescentRel :
    ((basedForward (nativeUnarySpecifiedModel p j)).toFun.comp
      (nativeUnaryFrameTopMap p j l hl).toFun).HomotopyRel
      ((nativeUnaryFrameDescent p j l hl).toFun.comp
        (basedForward (nativeUnarySpecifiedModel p j)).toFun) {(nativeUnaryRealCGWH p).pt} := by
  let G := smallToLiteral p j
  let E := literalRankOneFactorModel p j
  let h := descendedFrameMap_forwardRel E l
  refine (homotopyRelPrecomp h G.toFun (T := {(nativeUnaryRealCGWH p).pt}) (by
    rintro _ rfl
    exact G.map_base)).cast ?_ ?_
  · apply ContinuousMap.ext
    intro x
    change E.toFun (l (G.toFun x)) = E.toFun (G.toFun (G.invFun (l (G.toFun x))))
    exact congrArg E.toFun ((literalRankOneSmallHomeo p j).symm_apply_apply _).symm
  · rfl

theorem nativeUnaryFrameDescentSquare :
    (obPF p).map (asCofSpectrumMap (nativeUnaryFrameSimpMap p j l hl)) ≫
      (derivedModelIso p (nativeUnarySpecifiedModel p j)).hom =
    (derivedModelIso p (nativeUnarySpecifiedModel p j)).hom ≫
      (sigmaP p).map (nativeUnaryFrameDescent p j l hl) := by
  rw [nativeUnaryFrameSigmaMap]
  change (sigmaP p).map _ ≫ (sigmaP p).map (basedForward (nativeUnarySpecifiedModel p j)) =
    (sigmaP p).map (basedForward (nativeUnarySpecifiedModel p j)) ≫ (sigmaP p).map _
  rw [← (sigmaP p).map_comp, ← (sigmaP p).map_comp]
  exact sigmaP_map_eq_of_rel p (nativeUnaryFrameDescentRel p j l hl)

end StableAdams.EvenPicardSpectrum.MayRectification
