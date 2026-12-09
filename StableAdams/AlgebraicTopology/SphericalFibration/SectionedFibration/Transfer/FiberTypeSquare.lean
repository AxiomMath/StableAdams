module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology Topology.Homotopy

/-!
# Square-level fibre transfer

**`fibAll_iff_of_square`**: for a commutative square of continuous maps whose vertical maps are weak equivalences,
"every homotopy fibre of the top map is weakly equivalent to `F`" holds iff the same holds for the bottom map.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr

universe u

/-- **Square-level fibre transfer**: along a commutative square whose vertical maps are weak equivalences, the
homotopy fibres of the two horizontal maps over corresponding points are weakly equivalent; hence the property
"every homotopy fibre is weakly equivalent to `F`" transfers. -/
theorem fibAll_iff_of_square {A A' B B' : Type u} [TopologicalSpace A] [TopologicalSpace A']
    [TopologicalSpace B] [TopologicalSpace B'] (f : C(A, B)) (f' : C(A', B')) (a : C(A, A')) (c : C(B, B'))
    (hsq : f'.comp a = c.comp f) (ha : IsCubicalWeakEquivalence a) (hc : IsCubicalWeakEquivalence c)
    (F : TopCat.{u}) :
    (∀ b, TopWE (TopCat.of (fiber (endpointMap f) b)) F) ↔
      (∀ b', TopWE (TopCat.of (fiber (endpointMap f') b')) F) := by
  have hfm : ∀ b, IsCubicalWeakEquivalence (fiberMapOver (mappingPathMap a c hsq) c
      (endpointMap_mappingPathMap a c hsq) b) := fun b =>
    isCubicalWeakEquivalence_fiberMapOver (isSerreFibration_endpointMap _) (isSerreFibration_endpointMap _) _ c
      _ (weq_mappingPathMap a c hsq ha) hc b
  have hW : ∀ b, TopWE (TopCat.of (fiber (endpointMap f) b)) (TopCat.of (fiber (endpointMap f') (c b))) :=
    fun b => TopWE.of_weq (A := TopCat.of _) (B := TopCat.of _) _ (hfm b)
  constructor
  · intro hX b'
    obtain ⟨b, hb⟩ := hc.1 b'
    exact ((topWE_fiber_of_joined _ hb).symm.trans (hW b).symm).trans (hX b)
  · intro hY b
    exact (hW b).trans (hY (c b))

end StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
