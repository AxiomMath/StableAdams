module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.HurewiczFibration.FaceTransport
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.TopCat.ToSSet

/-!
# Fibre transport on the singular homology of the fibres

Let `p : E → B` be a continuous map with a lifting function `L`.  Transport along a path `γ` of `B`
is a continuous map `L.transport γ : p⁻¹(b) → p⁻¹(b')` between the fibres, and it induces a map
`transportMap A L q γ` on the singular homology `H_q(p⁻¹(b); A) → H_q(p⁻¹(b'); A)`.  By homotopy
invariance of singular homology (`homologyMap_singMap_congr`) this depends only on the homotopy
class of `γ` relative to its end points, is functorial for the concatenation of paths
(`transportMap_trans`), and is an isomorphism (`isIso_transportMap`).

The *local system* `b ↦ H_q(p⁻¹(b); A)` is trivial (the `E²`-term of the Serre spectral sequence is
then an ordinary homology group, see `serreE2Iso`) as soon as the transport does not depend on
the path (`PathIndependentTransport`); this holds for instance over a simply connected base
(`pathIndependentTransport_of_simplyConnected`).

## Main definitions and results

* `homologyMap_singMap_congr`: homotopic maps induce the same map on the homology of `Sing`.
* `transportMap`, `transportMap_trans`, `transportMap_comp_symm`, `isIso_transportMap`: the map
  induced by transport along a path.
* `PathIndependentTransport A L q`: the transport maps on `H_q` of the fibres do not depend on the
  path.
* `IsTransportInvariant`: a family of maps `T b : H_q(F_b) ⟶ N` out of the fibre homologies that is
  compatible with all transports, and `faceTransport_comp`: such a family is compatible with the
  face maps `faceTransport` of the `E¹`-page.
* `trivIso`: over a path-connected base, the isomorphisms `H_q(F_b) ≅ H_q(F_{b₀})` given by
  transport along a chosen path; they form a transport invariant family when the transport is path
  independent (`isTransportInvariant_trivIso`).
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

section Homotopy

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{u} C] [CategoryWithHomology C]
  (R : C) {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Homotopy invariance of singular homology for continuous maps**: homotopic continuous maps
`X → Y` induce the same map `H_n(Sing X; R) ⟶ H_n(Sing Y; R)`. -/
theorem homologyMap_singMap_congr {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) :
    SSet.homologyMap (singMap f) R n = SSet.homologyMap (singMap g) R n :=
  SSet.Homotopy.congr_homologyMap
    (TopCat.Homotopy.toSSet (f := TopCat.ofHom f) (g := TopCat.ofHom g) h.some) R n

/-- The map induced on homology by a composite of continuous maps is the composite of the induced
maps. -/
theorem homologyMap_singMap_comp (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    SSet.homologyMap (singMap (g.comp f)) R n =
      SSet.homologyMap (singMap f) R n ≫ SSet.homologyMap (singMap g) R n := by
  rw [← SSet.homologyMap_comp, ← Functor.map_comp]
  rfl

/-- The identity induces the identity on homology. -/
theorem homologyMap_singMap_id (n : ℕ) :
    SSet.homologyMap (singMap (ContinuousMap.id X)) R n = 𝟙 _ := by
  rw [show singMap (ContinuousMap.id X) = 𝟙 _ from rfl, SSet.homologyMap_id]

end Homotopy

section Transport

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ)

/-- **Transport on homology.**  The map `H_q(p⁻¹(b); A) ⟶ H_q(p⁻¹(b'); A)` induced by transport
along a path `γ` from `b` to `b'`. -/
abbrev transportMap {b b' : B} (γ : Path b b') :
    SSet.homology (Sing (fiber p b)) A q ⟶ SSet.homology (Sing (fiber p b')) A q :=
  SSet.homologyMap (singMap (L.transport γ)) A q

/-- **Path independence of transport on homology**: the maps induced on `H_q` of the fibres by
transport along any two paths with the same end points agree. -/
abbrev PathIndependentTransport : Prop :=
  ∀ (b b' : B) (γ γ' : Path b b'), transportMap A L q γ = transportMap A L q γ'

/-- A family of maps `T b : H_q(p⁻¹(b); A) ⟶ N` out of the homology of the fibres is *transport
invariant* if `T b' ∘ H_q(transport γ) = T b` for every path `γ` from `b` to `b'`. -/
def IsTransportInvariant {N : ModuleCat.{u} R}
    (T : ∀ b : B, SSet.homology (Sing (fiber p b)) A q ⟶ N) : Prop :=
  ∀ {b b' : B} (γ : Path b b'), transportMap A L q γ ≫ T b' = T b

variable {A L q}

/-- Transport along a concatenation of paths induces the composite of the transport maps. -/
theorem transportMap_trans {b b' b'' : B} (γ : Path b b') (δ : Path b' b'') :
    transportMap A L q (γ.trans δ) = transportMap A L q γ ≫ transportMap A L q δ :=
  (homologyMap_singMap_congr A (L.transport_trans γ δ) q).trans (homologyMap_singMap_comp A _ _ q)

/-- Transport along a path followed by transport along the reverse path is the identity on
homology. -/
theorem transportMap_comp_symm {b b' : B} (γ : Path b b') :
    transportMap A L q γ ≫ transportMap A L q γ.symm = 𝟙 _ :=
  (homologyMap_singMap_comp A _ _ q).symm.trans
    ((homologyMap_singMap_congr A (L.transport_symm_comp_transport γ) q).trans
      (homologyMap_singMap_id A q))

/-- Transport along any path induces an isomorphism on the homology of the fibres. -/
instance isIso_transportMap {b b' : B} (γ : Path b b') : IsIso (transportMap A L q γ) :=
  ⟨⟨transportMap A L q γ.symm, transportMap_comp_symm γ, by
    have := transportMap_comp_symm (A := A) (L := L) (q := q) γ.symm
    rwa [Path.symm_symm] at this⟩⟩

/-- The isomorphism `H_q(p⁻¹(b); A) ≅ H_q(p⁻¹(b'); A)` given by transport along a path. -/
def transportIso {b b' : B} (γ : Path b b') :
    SSet.homology (Sing (fiber p b)) A q ≅ SSet.homology (Sing (fiber p b')) A q :=
  asIso (transportMap A L q γ)

/-- The identification of the homology of two fibres over equal base points. -/
theorem homologyMap_singCast_comp {N : ModuleCat.{u} R}
    (T : ∀ b : B, SSet.homology (Sing (fiber p b)) A q ⟶ N) {b b' : B} (h : b = b') :
    SSet.homologyMap (singCast p h) A q ≫ T b' = T b := by
  subst h
  simp

/-- A transport invariant family of maps is compatible with the face maps `faceTransport` of the
`E¹`-page: the transports along the edge `0 → 1` of a simplex (for the face `d_0`) and the
identifications of the fibres (for the faces `d_i`, `i ≠ 0`) become trivial. -/
theorem faceTransport_comp {N : ModuleCat.{u} R}
    {T : ∀ b : B, SSet.homology (Sing (fiber p b)) A q ⟶ N} (hT : IsTransportInvariant A L q T)
    {d : ℕ} (i : Fin (d + 2)) (τ : (Sing B).nonDegenerate (d + 1)) :
    faceTransport A L i τ q ≫ T (simplexMap ((Sing B).δ i τ.1) (vertex0 d)) =
      T (simplexMap τ.1 (vertex0 (d + 1))) := by
  by_cases hi : i = 0
  · subst hi
    rw [faceTransport, faceFiberMap_zero, SSet.homologyMap_comp, Category.assoc,
      homologyMap_singCast_comp T]
    exact hT _
  · rw [faceTransport, faceFiberMap_of_ne L hi, homologyMap_singCast_comp T]

end Transport

section Trivialization

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) (q : ℕ) [PathConnectedSpace B]
  (b₀ : B)

/-- **Trivialization of the local system of fibre homologies** over a path-connected base: the
isomorphism `H_q(p⁻¹(b); A) ≅ H_q(p⁻¹(b₀); A)` given by transport along a chosen path from `b`
to `b₀`.  It is independent of the choice of path when the transport is path independent. -/
def trivIso (b : B) :
    SSet.homology (Sing (fiber p b)) A q ≅ SSet.homology (Sing (fiber p b₀)) A q :=
  transportIso (A := A) (L := L) (q := q) (PathConnectedSpace.somePath b b₀)

variable {A L q b₀}

/-- If the transport on homology is path independent, the trivialization isomorphisms `trivIso` are
compatible with all transports. -/
theorem isTransportInvariant_trivIso (hpath : PathIndependentTransport A L q) :
    IsTransportInvariant A L q (fun b => (trivIso A L q b₀ b).hom) := by
  intro b b' γ
  change transportMap A L q γ ≫ transportMap A L q (PathConnectedSpace.somePath b' b₀) =
    transportMap A L q (PathConnectedSpace.somePath b b₀)
  rw [← transportMap_trans]
  exact hpath _ _ _ _

end Trivialization

end StableAdams.EtaleHomotopyType.OddSphere.Serre
