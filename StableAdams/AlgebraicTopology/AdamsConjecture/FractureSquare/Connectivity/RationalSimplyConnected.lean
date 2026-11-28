module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.DiagramFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable {A B D : RigSObj.{u}} (f₀ : A ⟶ B) (g₀ : D ⟶ B) (hg : RigSObj.IsEquiv g₀)
  (hA : ∀ n S, DSub ((A.X.sec n (zv (FinPt.of n))).obj S))
  (hB : ∀ n S, DSub ((B.X.sec n (zv (FinPt.of n))).obj S))
  (n : ℕ) (J : Vec n) (T : RS n)


theorem rationalSourceRealization_sc_iff_of_weak {X Y : SSet.{u}} (f : X ⟶ Y)
    (hf : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence f) :
    SimplyConnectedSpace (rationalSourceRealization.obj X) ↔
      SimplyConnectedSpace (rationalSourceRealization.obj Y) :=
  sc_iff_of_topWE (TopWE.of_weq (A := rationalSourceRealization.obj X)
    (B := rationalSourceRealization.obj Y) (rationalSourceRealization.map f).hom
    (rationalSourceRealization_weak f hf))

end StableAdams.RankOneFiberDegree
