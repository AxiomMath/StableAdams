module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.WeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.UnitHomologyEquivalence
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SerreLocal
open StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime]

def thetaPUNormalizedHomologyIso (K : SSet.{u}) (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (k : ℕ) :
    NH (RP.{u} p) k (TopCat.toSSet.obj (SSet.toTop.obj K)) ≅
      NH (RP.{u} p) k (TopCat.toSSet.obj (PUp p K)) := by
  have : IsIso (nH (RP.{u} p) k (TopCat.toSSet.map (thetaPU p K))) :=
    isIso_nH_of_isIso_homologyMap _ _ _ fun i => isIso_homology_thetaPU p K x hH i
  exact asIso (nH (RP.{u} p) k (TopCat.toSSet.map (thetaPU p K)))

@[simp] theorem thetaPUNormalizedHomologyIso_hom (K : SSet.{u}) (x : K _⦋0⦌)
    [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (k : ℕ) :
    (thetaPUNormalizedHomologyIso p K x hH k).hom =
      nH (RP.{u} p) k (TopCat.toSSet.map (thetaPU p K)) := rfl

end StableAdams.RankOneFiberDegree
