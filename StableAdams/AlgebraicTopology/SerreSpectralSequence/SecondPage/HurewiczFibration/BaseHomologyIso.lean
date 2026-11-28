module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.Comparison
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.IdentityFibration
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# The `E²`-page of the Serre spectral sequence

Let `p : E → B` be a continuous map with a lifting function `L`, over a path connected base `B`,
with base point `b₀`, `A` a coefficient module and `q : ℕ`; write `M = H_q(p⁻¹(b₀); A)`.  Suppose
the transport on the homology of the fibres is independent of the path
(`PathIndependentTransport`; this holds over a simply connected base,
`pathIndependentTransport_of_simplyConnected`).  Then the local system `b ↦ H_q(p⁻¹(b); A)` is
trivial and

  `E²_{d,q} ≅ H_d(B; H_q(F; A))`

(`serreE2Iso`).  The proof compares the Serre filtration of `p` with the Serre filtration of the
identity fibration `id : B → B` (whose fibres are points) with coefficients `M` in row `0`: after
trivialization of the fibre homologies the matrix entries of `d¹` are the same on both sides, namely
the boundary maps of the nondegenerate simplices of `Sing B` (`d1_comp_trivMap`,
`e2CompareIso`).  The `E²`-page of the identity fibration, the skeletal couple of
`Sing B`, degenerates, and its base edge map is an isomorphism `H_d(Sing B; M) ≅ E²_{d,0}`
(`skelEdgeBaseIso`, cellular homology).

## Main definitions

* `serreE2IsoId`: `E²_{d,q}(p; A) ≅ E²_{d,0}(id_B; H_q(F; A))`.
* `serreE2Iso`: **`E²_{d,q} ≅ H_d(Sing B; H_q(Sing (p⁻¹(b₀)); A))`**.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.EtaleHomotopyType.OddSphere.Fibration StableAdams.EtaleHomotopyType.OddSphere.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section Iso

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ) [PathConnectedSpace B]
  (b₀ : B)

/-- **The `E²`-page of `p` is the `E²`-page of the identity fibration with coefficients in the fibre
homology.**  If the transport on `H_q` of the fibres is path independent, the Serre `E²`-term
`E²_{d,q}(p; A)` is isomorphic to the `E²`-term `E²_{d,0}(id_B; M)` of the skeletal filtration of
`Sing B` with coefficients `M = H_q(p⁻¹(b₀); A)`. -/
def serreE2IsoId (hpath : PathIndependentTransport A L q) (d : ℕ) :
    E2 A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      E2 (SSet.homology (Sing (fiber p b₀)) A q) (fil (singMap (ContinuousMap.id B)))
        (fil_mono (singMap (ContinuousMap.id B))) d 0 :=
  e2CompareIso A (SSet.homology (Sing (fiber p b₀)) A q) L (idLifting B) q 0
    (fun b => (trivIso A L q b₀ b).hom) (idFiberAug (SSet.homology (Sing (fiber p b₀)) A q) B)
    (isTransportInvariant_trivIso hpath)
    (isTransportInvariant_idFiberAug (SSet.homology (Sing (fiber p b₀)) A q) B) d

/-- **The `E²`-page of the Serre spectral sequence is the homology of the base with coefficients in
the homology of the fibre.**  Let `p : E → B` be a continuous map with a lifting function `L`, over
a path connected base `B` with base point `b₀`.  If the transport on the homology `H_q` of the
fibres is independent of the path (`PathIndependentTransport`; e.g. `B` simply connected, or `p` a
product projection), then `E²_{d,q} ≅ H_d(Sing B; H_q(Sing (p⁻¹(b₀)); A))`. -/
def serreE2Iso (hpath : PathIndependentTransport A L q) (d : ℕ) :
    E2 A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      SSet.homology (Sing B) (SSet.homology (Sing (fiber p b₀)) A q) d :=
  serreE2IsoId A L q b₀ hpath d ≪≫
    (skelEdgeBaseIso (SSet.homology (Sing (fiber p b₀)) A q) (Sing B) d).symm

end Iso

end StableAdams.EtaleHomotopyType.OddSphere.Serre
