module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.CubeSphereUnitMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalenceHomotopyGroup
public import StableAdams.Topology.MappingSpace.PrecompositionHomotopy
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CubicalSphereCW
import StableAdams.Topology.Category.CGWH.OrbitQuotient
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashStabilization.UnitLoopSmash
import StableAdams.Topology.Category.CGWH.MappingSpace.ExponentialLaw
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.PLocalPicardGroup.HomotopyExcision StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.SphereDegreeGen StableAdams.EvenPicardSpectrum
open scoped unitInterval Topology.Homotopy

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar
variable (p : ℕ) [Fact p.Prime] (m : ℕ)
local notation "X" => singularLocalTwoSphere p
local notation "A" => RV X (m+1)
local notation "a" => rpt X (m+1)
local notation "B" => RV X ((m+1)+1)
local notation "b" => rpt X ((m+1)+1)
local notation "D" => 2*m+2

def originalMayPositiveSmashLoopFamily (d : ℕ) :
    C(kify.{1} (Ω^ (Fin d) A a), kify.{1} (Ω^ (Fin (d+2)) B b)) where
  toFun v := WithGeneratedByTopology.equiv.symm
    (originalMayPositiveSmashLoop p m (WithGeneratedByTopology.equiv v) (originalMayPositiveSphereUnitLoop p 0))
  continuous_toFun := by
    apply continuous_of_kify
    intro K φ
    apply continuous_symm_comp
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    let l : tests K × Cube (d+2) → A := fun z => (φ z.1).val (fun i => z.2 (Fin.castAdd 2 i))
    let r : tests K × Cube (d+2) → RV X 1 := fun z =>
      (originalMayPositiveSphereUnitLoop p 0).val (fun i => z.2 (Fin.natAdd d i))
    have hx : Continuous (fun z : tests K × Cube (d+2) => fun i : Fin d => z.2 (Fin.castAdd 2 i)) :=
      continuous_pi fun i => (continuous_apply (Fin.castAdd 2 i)).comp continuous_snd
    have he : Continuous (fun z : tests K × Cube (d+2) => (φ z.1).val) :=
      continuous_subtype_val.comp (φ.continuous.comp continuous_fst)
    have hl : Continuous l := continuous_eval.comp (he.prodMk hx)
    have hr : Continuous r := (originalMayPositiveSphereUnitLoop p 0).val.continuous.comp
      (continuous_pi fun i => (continuous_apply _).comp continuous_snd)
    let : UCompactlyGeneratedSpace.{1} (tests K × Cube (d+2)) := by
      apply uCompactlyGeneratedSpace_of_isOpen
      intro U h
      exact h (CompHaus.of (tests K × Cube (d+2))) (ContinuousMap.id _)
    exact (eP X m 0).symm.continuous.comp (StableAdams.GammaSpaceHomotopyTheory.TopSmash.continuous_mk.comp
      (StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (fun z => (l z,r z)) (hl.prodMk hr)))

def originalMayPositiveSmashMappingFamily (d : ℕ) [NeZero d] :
    C(PtMap.{1} (sphereBase d) a, PtMap.{1} (sphereBase (d+2)) b) :=
  ((sphereMapHomeo.{1} (d+2) b).symm : C(_,_)).comp
    ((originalMayPositiveSmashLoopFamily p m d).comp (sphereMapHomeo.{1} d a : C(_,_)))

def originalMayPositiveSM_cubeRestriction :
    C(SM X (m+1), PtMap.{1} (sphereBase D) a) :=
  letI : CompactSpace (CubeSphere D) := Quot.compactSpace
  let u := originalMayPositiveCubeUnitMap p m
  (mapStarHomeomorph'.{1} (sphereBase D) a : C(_,_)).comp
    ((precompStar.{1} u.val u.property a).comp (hAutToMapStar a))

theorem originalMayPositiveSmashMappingFamily_square (f : SM X (m+1)) :
    originalMayPositiveSmashMappingFamily p m D (originalMayPositiveSM_cubeRestriction p m f) =
      originalMayPositiveSM_cubeRestriction p (m+1) (selfEqTensorOneHom X (m+1) f) := by
  apply (sphereMapHomeo.{1} (D+2) b).injective
  apply WithGeneratedByTopology.equiv.injective
  let F := originalMayPositiveLabelMap p m f
  let G := originalMayPositiveLabelMap p (m+1) (selfEqTensorOneHom X (m+1) f)
  change originalMayPositiveSmashLoop p m (StableAdams.CubicalRelativeHomotopy.GenLoop.map F.val F.property
    (originalMayPositiveSphereUnitLoop p m)) (originalMayPositiveSphereUnitLoop p 0) =
    StableAdams.CubicalRelativeHomotopy.GenLoop.map G.val G.property (originalMayPositiveSphereUnitLoop p (m+1))
  rw [originalMayPositiveSmashLoop_natural p m (originalMayPositiveLabelMap p m f),
    originalMayPositiveSphereUnitLoop_smash]
  rfl

end StableAdams.SectionedFibrationClassification.CBar
