module

public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {E B : TopCat.{u}} (p : E ⟶ B) (β : C(I, B))
  (T : C(fiberTop p (β 0) × I, E)) (hT : ∀ z, p (T z) = β z.2)

def transportEndpoint : fiberTop p (β 0) ⟶ fiberTop p (β 1) :=
  TopCat.ofHom ⟨fun x => ⟨T (x, 1), hT (x, 1)⟩,
    Continuous.subtype_mk (T.continuous.comp (continuous_id.prodMk continuous_const)) _⟩

end StableAdams.RankOneFiberDegree
