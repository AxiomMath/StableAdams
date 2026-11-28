module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.Basic
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.UnitHomologyLowDegree
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.AlgebraicTopology.SingularHomology.ULiftRational
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphericalClass.HomologyMap
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularUniverseLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open StableAdams.SuspendedPowerMapDegree.UniverseCoefficient
namespace StableAdams.RankOneFiberDegree

private theorem ulift_ratHom_nonzero {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ)
    (hf : SSet.homologyMap f ratCoeff n ≠ 0) :
    SSet.homologyMap (SSet.uliftFunctor.{1,0}.map f) ratCoeff1 n ≠ 0 := by
  intro h
  apply hf
  apply Ψ0.map_injective
  apply (cancel_epi (ratHomUliftIso K n).hom).1
  rw [← ratHomUliftIso_natural, h]
  rw [Functor.map_zero, Functor.map_zero]
  simp

/-- Small-space rational homology detects a spherical class in the lifted
target with its actual large-universe rational coefficients. -/
theorem hasRationalSphericalClass_ulift_of_small_homologyMap {Y X : TopCat.{0}}
    (f : Y ⟶ X) (k : ℕ) (y : Y)
    (hy : ∀ j < k+2, Subsingleton (HomotopyGroup (Fin j) Y y))
    (hn : SSet.homologyMap (TopCat.toSSet.map f) ratCoeff (k+2) ≠ 0) :
    HasRationalSphericalClass (TopCat.of (ULift.{1} X)) k := by
  apply hasRationalSphericalClass_of_nonzero_homologyMap
    (TopCat.ofHom (StrictLocalization.uliftC.{1} f.hom)) k (ULift.up y)
  · intro j hj
    let e := (Homeomorph.ulift : ULift.{1} Y ≃ₜ Y).toHomotopyEquiv
    have h := (Serre.isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 j (ULift.up y)
    exact ⟨fun _ _ => h.injective ((hy j hj).elim _ _)⟩
  · intro hz
    apply ulift_ratHom_nonzero _ _ hn
    have eq := congrArg (fun g => SSet.homologyMap g ratCoeff1 (k+2)) (singularULiftIso_naturality f)
    simp only [SSet.homologyMap_comp] at eq
    apply (cancel_mono (SSet.homologyMap (singularULiftIso X).hom ratCoeff1 (k+2))).1
    rw [eq, hz]
    simp

end StableAdams.RankOneFiberDegree
