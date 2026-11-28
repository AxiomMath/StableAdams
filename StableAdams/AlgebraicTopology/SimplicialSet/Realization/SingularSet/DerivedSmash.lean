module

public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounit
public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Realization.SingularCounitHomotopyEquiv
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived source smash of based CGWH spaces

For based CGWH spaces `A`, `B`, the derived smash is represented by the actual quotient
`derivedSmash A B = |Sing A| ∧ |Sing B|`. For a weak equivalence `f` of based CGWH spaces, the
realized singular map `|Sing f|` is a weak equivalence (`realize_singMap_weak`), by naturality of
the counit and two-out-of-three.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
noncomputable section
namespace StableAdams.ConnectiveComplexKTheory.SingularSmash
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.PtCGWH
open StableAdams.SectionedFibrationClassification.RealizedSmashPower StableAdams.SectionedFibrationClassification.RealizedFreeZeroLevel StableAdams.SectionedFibrationClassification.RealizedFreeZeroCounit
open StableAdams.SectionedFibrationClassification.RealizedFreeZeroCWCounit
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

/-- The representative of the derived smash: the actual quotient `|Sing A| ∧ |Sing B|`. -/
abbrev derivedSmash (A B : PtCGWH.{0}) : Type := TopSmash (base (sing A)) (base (sing B))

/-- The realized singular map of a weak equivalence is a weak equivalence. -/
theorem realize_singMap_weak {A B : PtCGWH.{0}} (f : A ⟶ B)
    (hf : Serre.IsCubicalWeakEquivalence (PtCGWH.Hom.toFun f)) :
    Serre.IsCubicalWeakEquivalence (SSet.toTop.map (singMap f).right).hom := by
  apply (counit_weak B).of_comp
  have h : (counit B).comp (SSet.toTop.map (singMap f).right).hom =
      (PtCGWH.Hom.toFun f).comp (counit A) := ContinuousMap.ext (counit_natural f)
  rw [h]
  exact hf.comp (counit_weak A)

end StableAdams.ConnectiveComplexKTheory.SingularSmash
