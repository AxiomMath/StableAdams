module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (R : Type u) [CommRing R] (n : ℕ) {E B : TopCat.{u}} (p : E ⟶ B)
  [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B]

/-- Continuation from the anchor fibre through the actual Serre homology local system. -/
def orientationContinuation (b x : B) :
    NH R n (TopCat.toSSet.obj (fiberTop p b)) ≅
      NH R n (TopCat.toSSet.obj (fiberTop p x)) :=
  monodromy R n p (PathConnectedSpace.somePath b x)

/-- Continuation is normalized at its anchor, independently of the chosen path. -/
theorem orientationContinuation_self (b : B) :
    orientationContinuation R n p b b = Iso.refl _ := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    (PathConnectedSpace.somePath b b) (Path.refl b)
  exact (monodromy_eq_of_homotopy R n p H).trans (monodromy_refl R n p b)

/-- Actual maps of Serre fibrations preserve the continued anchor coordinates. -/
theorem orientationContinuation_naturality {E' B' : TopCat.{u}} {p' : E' ⟶ B'}
    [Fibration (TopCat.toSSet.map p')] [SimplyConnectedSpace B']
    (φ : E ⟶ E') (g : B ⟶ B') (w : φ ≫ p' = p ≫ g) (b x : B) :
    nH R n (TopCat.toSSet.map (fiberTopMap φ g w b)) ≫
        (orientationContinuation R n p' (g b) (g x)).hom =
      (orientationContinuation R n p b x).hom ≫
        nH R n (TopCat.toSSet.map (fiberTopMap φ g w x)) := by
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic
    ((PathConnectedSpace.somePath b x).map g.hom.continuous)
    (PathConnectedSpace.somePath (g b) (g x))
  have hn := monodromy_naturality R n φ g w (PathConnectedSpace.somePath b x)
  rw [monodromy_eq_of_homotopy R n p' H] at hn
  exact hn

end StableAdams.RankOneFiberDegree
