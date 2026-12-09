module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.HomologyTransport

/-!
# Path independence of the transport on the homology of the fibres

The transport maps `H_q(p⁻¹(b); A) ⟶ H_q(p⁻¹(b'); A)` along the paths from `b` to `b'` do not depend
on the path (`PathIndependentTransport`) over a simply connected base
(`pathIndependentTransport_of_simplyConnected`): any two paths with the same end points are
homotopic relative to the end points, so the transports are homotopic maps of the fibres
(`LiftingFunction.transport_homotopic_of_simplyConnected`) and induce the same map in homology by
homotopy invariance.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.EtaleHomotopyType.OddSphere.Fibration

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section SimplyConnected

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ)

/-- **Over a simply connected base the transport on homology is path independent**: any two paths
with the same end points are homotopic relative to the end points, so they induce homotopic
transport maps between the fibres, hence the same map on homology. -/
theorem pathIndependentTransport_of_simplyConnected [SimplyConnectedSpace B] :
    PathIndependentTransport A L q := fun _ _ γ γ' =>
  homologyMap_singMap_congr A (L.transport_homotopic_of_simplyConnected γ γ') q

end SimplyConnected

end StableAdams.EtaleHomotopyType.OddSphere.Serre
