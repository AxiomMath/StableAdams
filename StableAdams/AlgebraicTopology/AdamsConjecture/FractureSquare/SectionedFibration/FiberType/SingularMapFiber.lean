module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy fibres of the realization of a singular map

`topWE_fiber_sing`: for a map `g` of topological spaces, the homotopy fibre of `|Sing g|` at a
point `b` and the homotopy fibre of `g` at the image of `b` under the counit are related by
`TopWE`.
-/

open CategoryTheory Simplicial StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

/-- The homotopy fibres of `|Sing g|` are those of `g`, through the counit. -/
theorem topWE_fiber_sing {Z₁ Z₂ : TopCat.{u}} (g : Z₁ ⟶ Z₂) (b : SSet.toTop.obj (TopCat.toSSet.obj Z₂)) :
    TopWE (TopCat.of (fiber (endpointMap (SSet.toTop.map (TopCat.toSSet.map g)).hom) b))
      (TopCat.of (fiber (endpointMap g.hom) ((sSetTopAdj.counit.app Z₂).hom b))) := by
  have hsq : g.hom.comp (sSetTopAdj.counit.app Z₁).hom =
      (sSetTopAdj.counit.app Z₂).hom.comp (SSet.toTop.map (TopCat.toSSet.map g)).hom :=
    (congrArg TopCat.Hom.hom (sSetTopAdj.counit.naturality g)).symm
  exact TopWE.of_weq (A := TopCat.of _) (B := TopCat.of _) _
    (isCubicalWeakEquivalence_fiberMapOver (isSerreFibration_endpointMap _) (isSerreFibration_endpointMap _)
      (mappingPathMap _ _ hsq) (sSetTopAdj.counit.app Z₂).hom (endpointMap_mappingPathMap _ _ hsq)
      (weq_mappingPathMap _ _ hsq (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit Z₁))
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit Z₂) b)

variable (p : ℕ) [Fact p.Prime] (A : RigSObj.{u}) (n : ℕ) (I : Vec n)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
