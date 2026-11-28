module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.FlatPowerMap
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.OneObjectCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.FixedSmashData
public import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence

@[expose] public section

open Topology Set ContinuousMap

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Telescope
open RigidMap CompCat.SelfEq

def homeoBasedEquiv {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a : A} {b : B} (e : A ≃ₜ B) (he : e a = b) :
    BasedHomotopyEquiv A B a b where
  toFun := ⟨e,e.continuous⟩
  invFun := ⟨e.symm,e.symm.continuous⟩
  map_base := he
  inv_map_base := e.symm_apply_eq.mpr he.symm
  left := (HomotopyRel.refl (ContinuousMap.id A) {a}).cast
    (ContinuousMap.ext (fun x => (e.symm_apply_apply x).symm)) rfl
  right := (HomotopyRel.refl (ContinuousMap.id B) {b}).cast
    (ContinuousMap.ext (fun x => (e.apply_symm_apply x).symm)) rfl

variable (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]

end StableAdams.SectionedFibrationClassification.CWFlatSmashSelfEquivalence
