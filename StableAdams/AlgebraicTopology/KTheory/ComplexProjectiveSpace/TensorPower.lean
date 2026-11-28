module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.StageRepresentative
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.GrassmannianTensor
public import StableAdams.AlgebraicTopology.KTheory.Telescope.LineStabilization
public import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom
noncomputable section
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-- The tensor-power operation on the single stable rank-one Grassmannian. -/
def stableProjectiveTensorPower : ℕ → C(Ginf 1,Ginf 1)
  | 0 => ContinuousMap.const _ lineG
  | q+1 => ⟨fun x => tensG (stableProjectiveTensorPower q x) x,
      Union.continuous_of_stg _ fun N =>
        let inc : C(Grass 1 N,Ginf 1) := ⟨_,Union.continuous_stg (padG 1) N⟩
        continuous_tensG_compact ((stableProjectiveTensorPower q).comp inc) inc⟩


end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
