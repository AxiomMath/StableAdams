module



public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexTrivializationFaces
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-!
# Identification of fibres over equal points, and the face transports

The fibres `p⁻¹(b)` and `p⁻¹(b')` over equal points `b = b'` are identified by a homeomorphism
(`fiberHomeo`), and so are their singular simplicial sets (`singCast`).  For a nondegenerate
`(d + 1)`-simplex `τ` of `Sing B` and `i : Fin (d + 2)`, `faceFiberMap L i τ` is the map
`Sing F_τ ⟶ Sing F_{d_i τ}` between the singular simplicial sets of the fibres over the first
vertices of `τ` and of its `i`-th face: for `i ≠ 0` the first vertex is preserved, and
`faceFiberMap` is the identification of the fibres; for `i = 0` the first vertex of `d_0 τ` is the
second vertex of `τ`, and `faceFiberMap` is the map induced by the transport `edgeTransport L τ`
along the edge `0 → 1` of `τ`, followed by the identification of the fibres.  `faceTransport` is
the induced map in homology.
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

section FiberCast

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] (p : C(E, B))

/-- The homeomorphism `p⁻¹(b) ≃ₜ p⁻¹(b')` between the fibres over equal points. -/
def fiberHomeo {b b' : B} (h : b = b') : fiber p b ≃ₜ fiber p b' where
  toFun x := ⟨x.1, x.2.trans h⟩
  invFun x := ⟨x.1, x.2.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
  continuous_invFun := Continuous.subtype_mk continuous_subtype_val _

/-- The continuous map `p⁻¹(b) → p⁻¹(b')` between the fibres over equal points. -/
def fiberCast {b b' : B} (h : b = b') : C(fiber p b, fiber p b') :=
  ⟨fiberHomeo p h, (fiberHomeo p h).continuous⟩

/-- The identification of the fibres does not change the underlying point of `E`. -/
@[simp] theorem fiberCast_val {b b' : B} (h : b = b') (x : fiber p b) :
    (fiberCast p h x : E) = x := rfl

/-- The identification of a fibre with itself is the identity. -/
@[simp] theorem fiberCast_rfl {b : B} : fiberCast p (rfl : b = b) = ContinuousMap.id _ := rfl

/-- The identifications of fibres compose. -/
theorem fiberCast_comp {b b' b'' : B} (h : b = b') (h' : b' = b'') :
    (fiberCast p h').comp (fiberCast p h) = fiberCast p (h.trans h') := rfl

/-- The map `Sing p⁻¹(b) ⟶ Sing p⁻¹(b')` induced by `fiberCast`. -/
def singCast {b b' : B} (h : b = b') : (Sing (fiber p b)) ⟶ Sing (fiber p b') :=
  singMap (fiberCast p h)

/-- The identification of a fibre with itself induces the identity. -/
@[simp] theorem singCast_rfl {b : B} : singCast p (rfl : b = b) = 𝟙 _ := rfl

/-- The identification of the singular simplicial sets of the fibres over equal points is an
isomorphism, with inverse the identification in the other direction. -/
def singCastIso {b b' : B} (h : b = b') : (Sing (fiber p b)) ≅ Sing (fiber p b') where
  hom := singCast p h
  inv := singCast p h.symm
  hom_inv_id := by subst h; rfl
  inv_hom_id := by subst h; rfl

/-- The identification of the fibres over equal points induces an isomorphism in homology. -/
instance {b b' : B} (h : b = b') : IsIso (singCast p h) :=
  (singCastIso p h).isIso_hom

end FiberCast

section FaceMap

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ}

/-- The singular simplex of a face is the restriction of the singular simplex to the face. -/
theorem simplexMap_δ (i : Fin (d + 2)) (s : (Sing B) _⦋d + 1⦌) :
    simplexMap ((Sing B).δ i s) = (simplexMap s).comp (realize (SimplexCategory.δ i)) :=
  
  singEquiv_map B (SimplexCategory.δ i) s

/-- The face `δ i`, `i ≠ 0`, preserves the vertex `0`. -/
theorem simplexMap_δ_vertex0 {i : Fin (d + 2)} (hi : i ≠ 0) (s : (Sing B) _⦋d + 1⦌) :
    simplexMap ((Sing B).δ i s) (vertex0 d) = simplexMap s (vertex0 (d + 1)) := by
  rw [simplexMap_δ]
  exact congrArg (simplexMap s) (realize_δ_vertex0 i hi)

/-- The face `δ 0` sends the vertex `0` to the vertex `1`. -/
theorem simplexMap_δ_zero_vertex0 (s : (Sing B) _⦋d + 1⦌) :
    simplexMap ((Sing B).δ 0 s) (vertex0 d) = simplexMap s (vertex1 d) := by
  rw [simplexMap_δ]
  exact congrArg (simplexMap s) δ_zero_vertex0

/-- The map `Sing F_τ ⟶ Sing F_{d_i τ}` between the singular simplicial sets of the fibres over
the first vertices of a `(d + 1)`-simplex `τ` of `Sing B` and of its `i`-th face: for `i ≠ 0` it
is the identification of the fibres (the face `δ i` preserves the vertex `0`), and for `i = 0` it
is the map induced by the transport `edgeTransport L (simplexMap τ)` along the edge `0 → 1` of
`τ` followed by the identification of the fibre over `τ (1)` with that over `(d_0 τ) (0)`. -/
def faceFiberMap (i : Fin (d + 2)) (τ : (Sing B).nonDegenerate (d + 1)) :
    (Sing (fiber p (simplexMap τ.1 (vertex0 (d + 1))))) ⟶
      Sing (fiber p (simplexMap ((Sing B).δ i τ.1) (vertex0 d))) :=
  if hi : i = 0 then
    singMap (edgeTransport L (simplexMap τ.1)) ≫
      singCast p (by subst hi; exact (simplexMap_δ_zero_vertex0 τ.1).symm)
  else singCast p (simplexMap_δ_vertex0 hi τ.1).symm

/-- For `i = 0`, `faceFiberMap` is induced by the transport along the edge `0 → 1`. -/
theorem faceFiberMap_zero (τ : (Sing B).nonDegenerate (d + 1)) :
    faceFiberMap L 0 τ = singMap (edgeTransport L (simplexMap τ.1)) ≫
      singCast p (simplexMap_δ_zero_vertex0 τ.1).symm := dite_eq_left rfl

/-- For `i ≠ 0`, `faceFiberMap` is the identification of the fibres. -/
theorem faceFiberMap_of_ne {i : Fin (d + 2)} (hi : i ≠ 0) (τ : (Sing B).nonDegenerate (d + 1)) :
    faceFiberMap L i τ = singCast p (simplexMap_δ_vertex0 hi τ.1).symm := dite_eq_right hi

end FaceMap

section Homology

variable {R : Type u} [Ring R] (A : ModuleCat.{u} R) {E B : Type u} [TopologicalSpace E]
  [TopologicalSpace B] {p : C(E, B)} (L : LiftingFunction p) {d : ℕ}

/-- The map in homology induced by `faceFiberMap`: the transport along the edge `0 → 1` for the
face `i = 0`, and the identification of the fibres for `i ≠ 0`. -/
def faceTransport (i : Fin (d + 2)) (τ : (Sing B).nonDegenerate (d + 1)) (q : ℕ) :
    SSet.homology (Sing (fiber p (simplexMap τ.1 (vertex0 (d + 1))))) A q ⟶
      SSet.homology (Sing (fiber p (simplexMap ((Sing B).δ i τ.1) (vertex0 d)))) A q :=
  SSet.homologyMap (faceFiberMap L i τ) A q

end Homology

end StableAdams.EtaleHomotopyType.OddSphere.Serre
