module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.Topology.Category.CGWH.Smash.CWComplex
public import StableAdams.Topology.Category.CGWH.Smash.Iterated.CWComplex
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.RealizedSmashPower
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
public import StableAdams.Topology.CWComplex.Classical.FlatSmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology
open StableAdams.ConnectiveComplexKTheory.Principalization StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.ArithmeticFractureSquare.CWFlatSmash

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) {n : ℕ} (I : Fin n → ℕ)

def realizedFactors : CWFactors.{u} n := by
  have h (i : Fin n) : (STree.leaf (⟨RV X (I i), rpt X (I i)⟩ : PSpace.{u})).AllCW :=
    leaf_allCW ⟨RV X (I i), rpt X (I i)⟩
  choose t C j hj using h
  letI : ∀ i, CWComplex (univ : Set (RV X (I i))) := C
  exact {
    Y := fun i => RV X (I i)
    y₀ := fun i => rpt X (I i)
    pt := fun i => StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash.pointSub (rpt X (I i)) (j i) (hj i)
    hpt := fun _ => rfl }

theorem realizedFactors_Y (i : Fin n) : (realizedFactors X I).Y i = RV X (I i) := rfl

theorem realizedFactors_point (i : Fin n) :
    (realizedFactors X I).y₀ i = rpt X (I i) := rfl

theorem realizedFactors_zero (i : Fin n) (hi : I i = 0) :
    Subsingleton ((realizedFactors X I).Y i) := by
  change Subsingleton (RV X (I i))
  rw [hi]
  exact subsingleton_RV_zero

end StableAdams.SectionedSmashFibration
