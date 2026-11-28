module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of the grading target across universes

Each literal spectrum level of the lifted grade-vector Γ-space is the
universe lift of the corresponding natural-number Γ-space level.

The realization comparison uses the colimit comparison in
`StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal`; the Γ-action remains the original fibre sum.
-/

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.FinPt StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The literal lifted grading level is the universe lift of the natural-number level. -/
def gradingNablaLevelULiftIso (n : ℕ) :
    PtSSet.toSSet.obj (gradingGamma.{u}.nablaLevel n) ≅
      SSet.uliftFunctor.{u, 0}.obj (PtSSet.toSSet.obj (natGammaSpace.nablaLevel n)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun {_ _} θ => by
    ext x
    rfl)

/-- Realization of an actual lifted grading level is homeomorphic to the small original level. -/
def gradingNablaRealHomeo (n : ℕ) :
    SSet.toTop.obj (PtSSet.toSSet.obj (gradingGamma.{u}.nablaLevel n)) ≃ₜ
      SSet.toTop.obj (PtSSet.toSSet.obj (natGammaSpace.nablaLevel n)) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (gradingNablaLevelULiftIso.{u} n))).trans
    (realULiftHomeo.{u, 0} (PtSSet.toSSet.obj (natGammaSpace.nablaLevel n)))

/-- The concrete realization comparison is bijective on every positive homotopy group. -/
theorem gradingNablaRealHomeo_homotopy_bijective (n k : ℕ)
    (x : SSet.toTop.obj (PtSSet.toSSet.obj (gradingGamma.{u}.nablaLevel n))) :
    Function.Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (k + 1))
      ⟨gradingNablaRealHomeo.{u} n, (gradingNablaRealHomeo.{u} n).continuous⟩ x) :=
  (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (gradingNablaRealHomeo.{u} n)).2 k x

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
