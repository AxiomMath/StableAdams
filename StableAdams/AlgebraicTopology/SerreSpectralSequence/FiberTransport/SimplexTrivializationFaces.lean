module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexTrivialization
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Compatibility of fibre homotopy triviality with the faces of a simplex

This module builds on
`StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexTrivialization`, where,
for a lifting function `L` of
`p : E → B` and a nondegenerate `d`-simplex `σ` of `Sing B` with fibre `F` over `b₀ = σ (0)`, the
simplicial maps `Φ̂ : Δ[d] ⊗ Sing F ⟶ Yσ` and `Ψ̂ : Yσ ⟶ Δ[d] ⊗ Sing F` over `Δ[d]`, the simplicial
homotopies `Ψ̂ ∘ Φ̂ ≃ id`, `Φ̂ ∘ Ψ̂ ≃ id` over `Δ[d]`, and the isomorphisms of relative homology
`cellPairIsoKunneth : H_n(Yσ, ∂Yσ) ≅ H_n(Δ[d] ⊗ Sing F, ∂Δ[d] ⊗ Sing F)` and
`cellHomologyIso : H_{m+d}(Yσ, ∂Yσ) ≅ H_m(F)` are constructed.  Here we prove the compatibility
of `Φ̂` with the faces of `σ`, which is needed for the differential `d¹` of the Serre spectral
sequence.

## Main results

* Faces: `fibreFaceMap` is the map `Yτ ⟶ Yσ` induced by the face `δ i : Δ[d] ⟶ Δ[d + 1]`
  (pasting of pullbacks), for `τ = d_i σ`.  For `i ≠ 0`,
  `fibreTrivPhi_face`: `(δ i ▷ Sing F) ≫ Φ̂ σ = Φ̂ τ ≫ fibreFaceMap` on the nose (the faces fixing
  the vertex `0` are compatible with the contractions).  For `i = 0`, `fibreTrivPhi_face_zero`: the
  same up to a simplicial homotopy over `Δ[d + 1]`, after precomposing with `Sing T`, where
  `T = edgeTransport L σ : F_{σ(0)} → F_{σ(1)}` is the transport along the edge `0 → 1` of `σ`.
* Horn pairs, needed to compute `d¹` via excision: `fibreHornPair f σ i = (Y_{Λ_i} ⊆ ∂Yσ)`, where
  `Y_{Λ_i}` is the preimage of the horn `Λ[d + 1, i]`, is the `Y`-side analogue of
  `kunnethHornPair`; `fibreExcisionPair` is the morphism of pairs `(∂Yτ ⊆ Yτ) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)`
  induced by `fibreFaceMap`; `fibreTrivPhiHornPair` is the morphism of pairs
  `(Λ[d + 1, i] ⊗ Sing F ⊆ ∂Δ[d + 1] ⊗ Sing F) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)` induced by `Φ̂ σ`.  Then
  `fibreTrivPhiPair_face` (`i ≠ 0`: the excision map `kunnethExcisionMap` followed by
  `fibreTrivPhiHornPair` equals `fibreTrivPhiPair τ` followed by `fibreExcisionPair`, strictly) and
  `homologyMap_fibreTrivPhiPair_face_zero` (`i = 0`: the same on relative homology after
  precomposing with the transport), and
  `homologyMap_fibreTrivPhiPair_comp_homologyδ_comp_homologyπ`
  (compatibility with the connecting maps of the triples).
* The `d¹` components, in terms of the isomorphisms `cellHomologyIso`:
  `cellHomologyIso_inv_comp_homologyδ_comp_homologyπ` (connecting map of `σ` followed by the
  projection to `(∂Yσ, Y_{Λ_i})` equals the Künneth connecting map `kunnethTripleδ` followed by
  `fibreTrivPhiHornPair`), `kunnethIso_inv_comp_excision_comp_fibreTrivPhiHornPair` (`i ≠ 0`) and
  `kunnethIso_inv_comp_excision_comp_fibreTrivPhiHornPair_zero` (`i = 0`, twisted by the
  transport), and finally `cellHomologyIso_inv_comp_homologyδ_comp_homologyπ_zero`: the `0`-th face
  component of `d¹` is the map induced by the transport `T` followed by `fibreExcisionPair`.
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Convexity
open StableAdams.EtaleHomotopyType.OddSphere.Fibration

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)

local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

open FiberTriv

/-! ### Faces -/

section FaceTop

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} (i : Fin (d + 2))

/-- Realization of the image of `α` under the face `δ i` is `|δ i| ∘ |α|`. -/
theorem FiberTriv.realizeCell_δ {m : ℕ} (α : (Δ[d] : SSet.{u}) _⦋m⦌) :
    realizeCell ((SSet.stdSimplex.δ i).app (op ⦋m⦌) α) =
      (realize (SimplexCategory.δ i)).comp (realizeCell α) :=
  realize_comp (SSet.stdSimplex.objEquiv α) (SimplexCategory.δ i)

/-- The face inclusion `δ i` fixes the vertex `0` if `i ≠ 0`. -/
theorem FiberTriv.realize_δ_vertex0 (hi : i ≠ 0) :
    realize (SimplexCategory.δ i) (vertex0 d) = vertex0 (d + 1) := by
  show StdSimplex.map _ (StdSimplex.single 0) = StdSimplex.single 0
  rw [StdSimplex.map_single]
  exact congrArg StdSimplex.single (Fin.succAbove_ne_zero_zero hi)

/-- The face inclusion `δ 0` sends the vertex `0` to the vertex `1`. -/
theorem FiberTriv.realize_δ_zero_vertex0 :
    realize (SimplexCategory.δ (0 : Fin (d + 2))) (vertex0 d) = StdSimplex.single 1 := by
  show StdSimplex.map _ (StdSimplex.single 0) = StdSimplex.single 1
  rw [StdSimplex.map_single]
  rfl

/-- For `i ≠ 0` the straight-line contraction of `Δ^d` is carried by `δ i` to that of `Δ^{d+1}`. -/
theorem FiberTriv.realize_δ_contr (hi : i ≠ 0) (x : TopSimplex d) (t : unitInterval) :
    realize (SimplexCategory.δ i) ((contr d).toContinuousMap (x, t)) =
      (contr (d + 1)).toContinuousMap (realize (SimplexCategory.δ i) x, t) :=
  stdSimplexContraction_natural (realize (SimplexCategory.δ i))
    (StdSimplex.isAffineMap_map ℝ _) (realize_δ_vertex0 i hi) x t

variable {σ' : C(TopSimplex (d + 1), B)} {τ' : C(TopSimplex d, B)} {b₀ : B}

/-- Strict naturality of `phiSimplex` for the faces `δ i`, `i ≠ 0`. -/
theorem FiberTriv.phiSimplex_face (hi : i ≠ 0) (hτ' : τ' = σ'.comp (realize (SimplexCategory.δ i)))
    (hbσ : σ' (vertex0 (d + 1)) = b₀) (hbτ : τ' (vertex0 d) = b₀) {m : ℕ}
    (α : (Δ[d] : SSet.{u}) _⦋m⦌) (ρ : C(TopSimplex m, fiber p b₀)) :
    phiSimplex L σ' hbσ ((SSet.stdSimplex.δ i).app (op ⦋m⦌) α) ρ = phiSimplex L τ' hbτ α ρ := by
  subst hτ'
  have h := contrPhi_natural L (contr (d + 1)) (contr d) σ' hbσ (realize (SimplexCategory.δ i))
    (realize_δ_contr i hi)
  refine ContinuousMap.ext fun t => ?_
  have h2 := congrArg (fun F => (F (realizeCell α t, ρ t)).1.2) h
  show (topPhi L σ' hbσ (realizeCell ((SSet.stdSimplex.δ i).app (op ⦋m⦌) α) t, ρ t)).1.2 =
    (topPhi L (σ'.comp (realize (SimplexCategory.δ i))) hbτ (realizeCell α t, ρ t)).1.2
  rw [realizeCell_δ]
  exact h2

end FaceTop

section FaceStrict

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} (σ : ((Sing B)).nonDegenerate (d + 1))
  (τ : ((Sing B)).nonDegenerate d) (i : Fin (d + 2))
  (hτ : τ.1 = (TopCat.toSSet.obj (TopCat.of B)).δ i σ.1)

include hτ in
/-- The singular simplex of a face is the restriction of the singular simplex to the face. -/
theorem FiberTriv.simplexMap_face :
    simplexMap τ.1 = (simplexMap σ.1).comp (realize (SimplexCategory.δ i)) := by
  rw [hτ]
  
  exact singEquiv_map B (SimplexCategory.δ i) σ.1

variable {b₀ : B} (hbσ : simplexMap σ.1 (vertex0 (d + 1)) = b₀)
  (hbτ : simplexMap τ.1 (vertex0 d) = b₀)

include hτ in
/-- Strict naturality of `phiE` for the faces `δ i`, `i ≠ 0`. -/
theorem FiberTriv.phiE_face (hi : i ≠ 0) :
    SSet.stdSimplex.δ i ▷ Sing (fiber p b₀) ≫ phiE L (simplexMap σ.1) hbσ =
      phiE L (simplexMap τ.1) hbτ := by
  refine hom_ext_sing fun m z => ?_
  show singEquiv E m ((phiE L (simplexMap σ.1) hbσ).app (op ⦋m⦌)
      ((SSet.stdSimplex.δ i ▷ Sing (fiber p b₀)).app (op ⦋m⦌) z)) =
    singEquiv E m ((phiE L (simplexMap τ.1) hbτ).app (op ⦋m⦌) z)
  rw [singEquiv_phiE, singEquiv_phiE]
  exact phiSimplex_face L i hi (simplexMap_face σ τ i hτ) hbσ hbτ z.1 _

include hτ in
/-- Strict compatibility of `Φ̂` with the faces `δ i`, `i ≠ 0`: for the face `τ = d_i σ`, the
square `(δ i ▷ Sing F) ≫ Φ̂ σ = Φ̂ τ ≫ (Yτ ⟶ Yσ)` commutes on the nose. -/
theorem fibreTrivPhi_face (hi : i ≠ 0) :
    SSet.stdSimplex.δ i ▷ Sing (fiber p b₀) ≫ fibreTrivPhi L σ hbσ =
      fibreTrivPhi L τ hbτ ≫ fibreFaceMap (singMap p) σ τ i hτ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreFaceMap_comp_fst, fibreTrivPhi_comp_fst,
      fibreTrivPhi_comp_fst, phiE_face L σ τ i hτ hbσ hbτ hi]
  · rw [Category.assoc, Category.assoc, fibreFaceMap_comp_snd, ← Category.assoc _ (sndMap _ τ),
      fibreTrivPhi_comp_snd, fibreTrivPhi_comp_snd, whiskerRight_fst]

end FaceStrict

/-! ### The twisted face `δ 0` -/

section FaceTwisted

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ}

/-- The vertex `1` of the topological standard simplex `Δ^{d+1}`. -/
def FiberTriv.vertex1 (d : ℕ) : TopSimplex (d + 1) := StdSimplex.single 1

/-- The transport `F_{σ(0)} → F_{σ(1)}` along the edge `0 → 1` of a singular simplex `σ : Δ^{d+1}
→ B`, i.e. along the path `t ↦ σ ((1 - t) v₀ + t v₁)`. -/
noncomputable def edgeTransport (σ' : C(TopSimplex (d + 1), B)) :
    C(fiber p (σ' (vertex0 (d + 1))), fiber p (σ' (vertex1 d))) :=
  L.transport (Path.map ((contr (d + 1)).toPath (vertex1 d)) σ'.continuous)

/-- The simplicial map `Δ[d] ⊗ Sing F ⟶ Sing E` obtained from a continuous map
`a : Δ^d × F → σ^* E`. -/
def FiberTriv.overMapE {Δ' : Type*} [TopologicalSpace Δ'] {σ' : C(Δ', B)} {b₀ : B}
    (a : C(TopSimplex d × fiber p b₀, pullbackSpace p σ')) :
    (Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀) ⟶ Sing E :=
  singMk (fun m z => (pullbackSnd p σ').comp (a.comp (zOfT (p := p) b₀ m z)))
    (fun θ z => by
      rw [zOfT_map]
      rfl)

/-- The singular simplex corresponding to a simplex of `overMapE`. -/
theorem FiberTriv.singEquiv_overMapE {Δ' : Type*} [TopologicalSpace Δ'] {σ' : C(Δ', B)} {b₀ : B}
    (a : C(TopSimplex d × fiber p b₀, pullbackSpace p σ')) {m : ℕ}
    (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    singEquiv E m ((overMapE a).app (op ⦋m⦌) z) =
      (pullbackSnd p σ').comp (a.comp (zOfT (p := p) b₀ m z)) := by
  unfold overMapE
  exact Equiv.apply_symm_apply (singEquiv E m) _

/-- `phiE` is `overMapE` of the map `Φ`. -/
theorem FiberTriv.phiE_eq_overMapE {σ' : C(TopSimplex d, B)} {b₀ : B} (hb : σ' (vertex0 d) = b₀) :
    phiE L σ' hb = overMapE (topPhi L σ' hb) := rfl

variable {σ' : C(TopSimplex (d + 1), B)}

variable (i : Fin (d + 2))

/-- The type of homotopies between maps `Δ^d × F → σ^* E` through maps commuting with the
projections to `Δ^{d+1}` and covering the face `δ i`. -/
abbrev FiberTriv.OverTopHom {b₀ : B} (σ' : C(TopSimplex (d + 1), B))
    (a b : C(TopSimplex d × fiber p b₀, pullbackSpace p σ')) :=
  ContinuousMap.HomotopyWith a b (fun h => (pullbackProj p σ').comp h =
    (realize (SimplexCategory.δ i)).comp ContinuousMap.fst)

/-- Every stage of a homotopy over `δ i ∘ fst` lies over `δ i ∘ fst`. -/
theorem FiberTriv.OverTopHom.proj {b₀ : B} {a b : C(TopSimplex d × fiber p b₀, pullbackSpace p σ')}
    (K : OverTopHom i σ' a b) (s : unitInterval) (q : TopSimplex d × fiber p b₀) :
    (K (s, q)).1.1 = realize (SimplexCategory.δ i) q.1 :=
  congrFun (congrArg DFunLike.coe (K.prop s)) q

section

variable (σ : ((Sing B)).nonDegenerate (d + 1)) {b₀ : B}
  {a b : C(TopSimplex d × fiber p b₀, pullbackSpace p (simplexMap σ.1))}
  (K : OverTopHom i (simplexMap σ.1) a b)

/-- The `E`-component of the simplicial homotopy between `overMapE a` and `overMapE b` induced by
a homotopy `K` over `δ i ∘ fst`. -/
noncomputable def FiberTriv.twHomE :
    ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) ⊗ (Δ[1] : SSet.{u}) ⟶ Sing E :=
  homotopyMk (zOfT (p := p) b₀) (fun θ z => zOfT_map b₀ θ z)
    ((pullbackSnd p (simplexMap σ.1)).comp K.toContinuousMap)

/-- The `E`-component of `twHom` is compatible with the pullback condition. -/
theorem FiberTriv.twHomE_comp :
    twHomE i σ K ≫ singMap p =
      (fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ i) ≫ cellMap σ := by
  refine hom_ext_sing fun m x => ?_
  show singEquiv B m ((singMap p).app (op ⦋m⦌)
      ((twHomE i σ K).app (op ⦋m⦌) x)) =
    singEquiv B m ((cellMap σ).app (op ⦋m⦌) ((SSet.stdSimplex.δ i).app (op ⦋m⦌) x.1.1))
  rw [singEquiv_hom, singEquiv_cellMap, twHomE, singEquiv_homotopyMk, realizeCell_δ]
  refine ContinuousMap.ext fun t => ?_
  have h1 := (K (coord x.2 t, zOfT (p := p) b₀ m x.1 t)).2
  have h2 := K.proj i (coord x.2 t) (zOfT (p := p) b₀ m x.1 t)
  show p ((K (coord x.2 t, zOfT (p := p) b₀ m x.1 t)).1.2) = _
  rw [← h1, h2]
  rfl

/-- The simplicial homotopy `Δ[d] ⊗ Sing F ⟶ Yσ` induced by a homotopy `K` over `δ i ∘ fst`. -/
noncomputable def FiberTriv.twHom :
    ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) ⊗ (Δ[1] : SSet.{u}) ⟶
      fibre (singMap p) σ :=
  fibreLift _ σ (twHomE i σ K) (fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ i) (twHomE_comp i σ K)

/-- The first projection of `twHom` is `twHomE`. -/
theorem FiberTriv.twHom_comp_fst : twHom i σ K ≫ fstMap _ σ = twHomE i σ K :=
  fibreLift_fst _ _ _ _ _

/-- Every stage of `twHom` lies over `δ i`. -/
theorem FiberTriv.twHom_comp_snd :
    twHom i σ K ≫ sndMap _ σ = fst _ _ ≫ fst _ _ ≫ SSet.stdSimplex.δ i :=
  fibreLift_snd _ _ _ _ _

/-- The homotopy `twHomE` starts at `overMapE a`. -/
theorem FiberTriv.ι₀_twHomE : SSet.ι₀ ≫ twHomE i σ K = overMapE a := by
  refine hom_ext_sing fun m z => ?_
  unfold twHomE
  rw [singEquiv_ι₀_homotopyMk, singEquiv_overMapE]
  refine ContinuousMap.ext fun t => ?_
  have h := K.apply_zero (zOfT (p := p) b₀ m z t)
  exact congrArg (fun q => q.1.2) h

/-- The homotopy `twHomE` ends at `overMapE b`. -/
theorem FiberTriv.ι₁_twHomE : SSet.ι₁ ≫ twHomE i σ K = overMapE b := by
  refine hom_ext_sing fun m z => ?_
  unfold twHomE
  rw [singEquiv_ι₁_homotopyMk, singEquiv_overMapE]
  refine ContinuousMap.ext fun t => ?_
  have h := K.apply_one (zOfT (p := p) b₀ m z t)
  exact congrArg (fun q => q.1.2) h

end

/-- `phiE` depends only on the simplex `σ`, not on the way it is presented. -/
theorem FiberTriv.phiE_congr {σ₁ σ₂ : C(TopSimplex d, B)} {b₀ : B} (h : σ₁ = σ₂)
    (hb₁ : σ₁ (vertex0 d) = b₀) (hb₂ : σ₂ (vertex0 d) = b₀) :
    phiE L σ₁ hb₁ = phiE L σ₂ hb₂ := by
  subst h
  rfl

/-- The vertex `0` of `Δ^d` is sent by the face `δ 0` to the vertex `1` of `Δ^{d+1}`. -/
theorem FiberTriv.δ_zero_vertex0 :
    realize (SimplexCategory.δ (0 : Fin (d + 2))) (vertex0 d) = vertex1 d :=
  realize_δ_zero_vertex0

/-- The topological twisted naturality of `Φ` for the face `δ 0`: a homotopy over `δ 0 ∘ fst`
from `Φ_σ ∘ (δ 0 × id)` to `(pullback map) ∘ Φ_{σ ∘ δ 0} ∘ (id × T)`. -/
theorem FiberTriv.exists_twisted_topHom (σ' : C(TopSimplex (d + 1), B)) :
    Nonempty (OverTopHom (0 : Fin (d + 2)) σ'
      ((topPhi L σ' rfl).comp ((realize (SimplexCategory.δ 0)).prodMap (ContinuousMap.id _)))
      ((pullbackMap p σ' (realize (SimplexCategory.δ 0))).comp
        ((topPhi L (σ'.comp (realize (SimplexCategory.δ 0)))
            (congrArg σ' δ_zero_vertex0)).comp
          ((ContinuousMap.id _).prodMap (edgeTransport L σ'))))) :=
  stdSimplex_contrPhi_natural_twisted L (⇑(ConcreteCategory.hom (SimplexCategory.δ 0)))
    (vertex0 d) (vertex0 (d + 1)) (vertex1 d) δ_zero_vertex0 σ'

section

variable (σ : ((Sing B)).nonDegenerate (d + 1)) (τ : ((Sing B)).nonDegenerate d)
  (hτ : τ.1 = (TopCat.toSSet.obj (TopCat.of B)).δ 0 σ.1)

include hτ in
/-- The face `δ 0` sends the vertex `0` to the vertex `1`: `τ(0) = σ(1)` for `τ = d_0 σ`. -/
theorem FiberTriv.simplexMap_face_zero_vertex0 :
    simplexMap τ.1 (vertex0 d) = simplexMap σ.1 (vertex1 d) := by
  rw [simplexMap_face σ τ 0 hτ]
  exact congrArg (simplexMap σ.1) δ_zero_vertex0

include hτ in
/-- Twisted compatibility of `Φ̂` with the face `δ 0`: for `τ = d_0 σ`, the maps
`(δ 0 ▷ Sing F_σ) ≫ Φ̂ σ` and `(Δ[d] ◁ Sing T) ≫ Φ̂ τ ≫ (Yτ ⟶ Yσ)` from `Δ[d] ⊗ Sing F_σ` to `Yσ`,
where `F_σ` and `F_τ` are the fibres over `σ(0)` and `σ(1) = τ(0)` and `T : F_σ → F_τ` is the
transport along the edge `0 → 1` of `σ`, are simplicially homotopic through maps over `δ 0`. -/
theorem fibreTrivPhi_face_zero :
    Nonempty (OverHomotopy (sndMap (singMap p) σ)
      (fst _ _ ≫ SSet.stdSimplex.δ 0)
      (SSet.stdSimplex.δ 0 ▷ Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1)))) ≫
        fibreTrivPhi L σ rfl)
      ((Δ[d] : SSet.{u}) ◁ singMap (edgeTransport L (simplexMap σ.1)) ≫
        fibreTrivPhi L τ (simplexMap_face_zero_vertex0 σ τ hτ) ≫
          fibreFaceMap (singMap p) σ τ 0 hτ)) := by
  obtain ⟨K⟩ := exists_twisted_topHom L (simplexMap σ.1)
  have hστ := simplexMap_face σ τ 0 hτ
  have hbτ := simplexMap_face_zero_vertex0 σ τ hτ
  have e₀ : SSet.ι₀ ≫ twHom 0 σ K = SSet.stdSimplex.δ 0 ▷ Sing (fiber p
      (simplexMap σ.1 (vertex0 (d + 1)))) ≫ fibreTrivPhi L σ rfl := by
    refine fibre_hom_ext _ σ ?_ ?_
    · rw [Category.assoc, Category.assoc, twHom_comp_fst, fibreTrivPhi_comp_fst, ι₀_twHomE]
      refine hom_ext_sing fun m z => ?_
      rw [singEquiv_overMapE]
      show _ = singEquiv E m ((phiE L (simplexMap σ.1) rfl).app (op ⦋m⦌)
        ((SSet.stdSimplex.δ 0 ▷ Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1))))).app
          (op ⦋m⦌) z))
      rw [singEquiv_phiE]
      refine ContinuousMap.ext fun t => ?_
      show (topPhi L (simplexMap σ.1) rfl (realize (SimplexCategory.δ 0) (realizeCell z.1 t),
          singEquiv _ m z.2 t)).1.2 =
        (topPhi L (simplexMap σ.1) rfl (realizeCell ((SSet.stdSimplex.δ 0).app (op ⦋m⦌) z.1) t,
          singEquiv _ m z.2 t)).1.2
      rw [realizeCell_δ]
      rfl
    · rw [Category.assoc, Category.assoc, twHom_comp_snd, fibreTrivPhi_comp_snd, ← Category.assoc,
        SSet.ι₀_fst, Category.id_comp, whiskerRight_fst]
  have e₁ : SSet.ι₁ ≫ twHom 0 σ K =
      (Δ[d] : SSet.{u}) ◁ singMap (edgeTransport L (simplexMap σ.1)) ≫
        fibreTrivPhi L τ hbτ ≫ fibreFaceMap (singMap p) σ τ 0 hτ := by
    refine fibre_hom_ext _ σ ?_ ?_
    · rw [Category.assoc, twHom_comp_fst, ι₁_twHomE, Category.assoc, Category.assoc,
        fibreFaceMap_comp_fst, fibreTrivPhi_comp_fst,
        phiE_congr L hστ hbτ (congrArg (simplexMap σ.1) δ_zero_vertex0)]
      refine hom_ext_sing fun m z => ?_
      rw [singEquiv_overMapE]
      show _ = singEquiv E m ((phiE L ((simplexMap σ.1).comp (realize (SimplexCategory.δ 0)))
        (congrArg (simplexMap σ.1) δ_zero_vertex0)).app (op ⦋m⦌)
        (((Δ[d] : SSet.{u}) ◁ singMap (edgeTransport L (simplexMap σ.1))).app
          (op ⦋m⦌) z))
      rw [singEquiv_phiE]
      refine ContinuousMap.ext fun t => ?_
      rfl
    · rw [Category.assoc, Category.assoc, Category.assoc, twHom_comp_snd, fibreFaceMap_comp_snd,
        ← Category.assoc _ (sndMap _ τ), fibreTrivPhi_comp_snd, ← Category.assoc, SSet.ι₁_fst,
        Category.id_comp, ← Category.assoc, whiskerLeft_fst]
  exact ⟨{ homotopy := mkHomotopy (twHom 0 σ K) e₀ e₁
           over := twHom_comp_snd 0 σ K }⟩

end

end FaceTwisted

section PhiHorn

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} {b₀ : B}
  (σ : (Sing B).nonDegenerate (d + 1))
  (hb : simplexMap σ.1 (vertex0 (d + 1)) = b₀) (i : Fin (d + 2))

/-- `Φ̂ σ` restricted to the horn: `Λ[d + 1, i] ⊗ Sing F ⟶ Y_{Λ_i}`. -/
def fibreTrivPhiHorn :
    ((Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Sing (fiber p b₀) ⟶
      ((fibreHorn (singMap p) σ i :
        (fibre (singMap p) σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift
    ((Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀) ≫
      fibreTrivPhi L σ hb)
    (range_le_preimage (sndMap _ σ) Λ[d + 1, i] _ (fst _ _) (by
      rw [Category.assoc, fibreTrivPhi_comp_snd, whiskerRight_fst]))

/-- The restriction of `Φ̂ σ` to the horn followed by the inclusion `Y_{Λ_i} ⊆ Yσ` is `Φ̂ σ`
precomposed with the inclusion `Λ[d + 1, i] ⊗ Sing F ⊆ Δ[d + 1] ⊗ Sing F`. -/
theorem fibreTrivPhiHorn_ι :
    fibreTrivPhiHorn L σ hb i ≫ (fibreHorn (singMap p) σ i).ι =
      (Λ[d + 1, i] : (Δ[d + 1] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀) ≫
        fibreTrivPhi L σ hb :=
  SSet.Subcomplex.lift_ι _ _

/-- The morphism of pairs
`Φ̂ σ : (Λ[d + 1, i] ⊗ Sing F ⊆ ∂Δ[d + 1] ⊗ Sing F) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)`: its right component is the
restriction of `Φ̂ σ` to the boundaries, `fibreTrivPhiBoundary`, and its left component is the
restriction of `Φ̂ σ` to `Λ[d + 1, i] ⊗ Sing F ⟶ Y_{Λ_i}`. -/
def fibreTrivPhiHornPair : kunnethHornPair d i (Sing (fiber p b₀)) ⟶
    fibreHornPair (singMap p) σ i :=
  SSetPair.homMk (fibreTrivPhiHorn L σ hb i) (fibreTrivPhiBoundary L σ hb) (by
    refine (cancel_mono (fibreBoundary (singMap p) σ).ι).1 ?_
    change (fibreTrivPhiHorn L σ hb i ≫ SSet.Subcomplex.homOfLE
        (fibreHorn_le_fibreBoundary (singMap p) σ i)) ≫
        (fibreBoundary (singMap p) σ).ι =
      (Kunneth.hornToBoundary d i ▷ Sing (fiber p b₀) ≫ fibreTrivPhiBoundary L σ hb) ≫
        (fibreBoundary (singMap p) σ).ι
    rw [Category.assoc, Category.assoc, SSet.Subcomplex.homOfLE_ι, fibreTrivPhiHorn_ι,
      fibreTrivPhiBoundary_ι, ← Category.assoc (Kunneth.hornToBoundary d i ▷ _),
      ← comp_whiskerRight, hornToBoundary_comp_ι])

/-- The left component of the morphism of pairs `Φ̂ σ` on horn pairs is the restriction of `Φ̂ σ`
to the horn. -/
@[simp] theorem fibreTrivPhiHornPair_left :
    (fibreTrivPhiHornPair L σ hb i).left = fibreTrivPhiHorn L σ hb i :=
  rfl

/-- The right component of the morphism of pairs `Φ̂ σ` on horn pairs is the restriction of `Φ̂ σ`
to the boundaries. -/
@[simp] theorem fibreTrivPhiHornPair_right :
    (fibreTrivPhiHornPair L σ hb i).right = fibreTrivPhiBoundary L σ hb :=
  rfl

end PhiHorn

section Relations

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} {b₀ : B}
  (σ : (Sing B).nonDegenerate (d + 1)) (τ : (Sing B).nonDegenerate d) (i : Fin (d + 2))
  (hτ : τ.1 = (Sing B).δ i σ.1)
  (hbσ : simplexMap σ.1 (vertex0 (d + 1)) = b₀) (hbτ : simplexMap τ.1 (vertex0 d) = b₀)

/-- `δ i ▷ Sing F` followed by `Φ̂ σ` lies over `δ i`. -/
theorem whiskerRight_δ_fibreTrivPhi_comp_snd :
    (SSet.stdSimplex.δ i ▷ Sing (fiber p b₀) ≫ fibreTrivPhi L σ hbσ) ≫
        sndMap (singMap p) σ =
      fst _ _ ≫ SSet.stdSimplex.δ i := by
  rw [Category.assoc, fibreTrivPhi_comp_snd, whiskerRight_fst]

/-- `Φ̂ τ` followed by the face map `Yτ ⟶ Yσ` lies over `δ i`. -/
theorem fibreTrivPhi_comp_fibreFaceMap_comp_snd :
    (fibreTrivPhi L τ hbτ ≫ fibreFaceMap (singMap p) σ τ i hτ) ≫
        sndMap (singMap p) σ =
      fst _ _ ≫ SSet.stdSimplex.δ i := by
  rw [Category.assoc, fibreFaceMap_comp_snd, ← Category.assoc, fibreTrivPhi_comp_snd]

/-- **(A)** The excision map of the Künneth pair followed by `Φ̂ σ` on horn pairs is the
morphism of pairs `overPair` of `(δ i ▷ Sing F) ≫ Φ̂ σ` (which lies over `δ i`). -/
theorem kunnethExcisionMap_comp_fibreTrivPhiHornPair :
    kunnethExcisionMap d i (Sing (fiber p b₀)) ≫ fibreTrivPhiHornPair L σ hbσ i =
      overPair (singMap p) σ i
        (SSet.stdSimplex.δ i ▷ Sing (fiber p b₀) ≫ fibreTrivPhi L σ hbσ)
        (whiskerRight_δ_fibreTrivPhi_comp_snd L σ i hbσ) := by
  apply MorphismProperty.Arrow.Hom.ext
  · show Kunneth.boundaryToHorn d i ▷ Sing (fiber p b₀) ≫ fibreTrivPhiHorn L σ hbσ i =
      overPairLeft (singMap p) σ i
        (SSet.stdSimplex.δ i ▷ Sing (fiber p b₀) ≫ fibreTrivPhi L σ hbσ)
        (whiskerRight_δ_fibreTrivPhi_comp_snd L σ i hbσ)
    refine (cancel_mono (fibreHorn (singMap p) σ i).ι).1 ?_
    rw [Category.assoc, fibreTrivPhiHorn_ι, overPairLeft_ι, ← Category.assoc,
      ← comp_whiskerRight, boundaryToHorn_comp_ι, comp_whiskerRight, Category.assoc]
  · show SSet.boundary.ι i ▷ Sing (fiber p b₀) ≫ fibreTrivPhiBoundary L σ hbσ =
      overPairRight (singMap p) σ i
        (SSet.stdSimplex.δ i ▷ Sing (fiber p b₀) ≫ fibreTrivPhi L σ hbσ)
        (whiskerRight_δ_fibreTrivPhi_comp_snd L σ i hbσ)
    refine (cancel_mono (fibreBoundary (singMap p) σ).ι).1 ?_
    rw [Category.assoc, fibreTrivPhiBoundary_ι, overPairRight_ι, ← Category.assoc,
      ← comp_whiskerRight, SSet.boundary.ι_ι]

/-- **(B)** `Φ̂ τ` on cell pairs followed by the morphism of pairs `fibreExcisionPair` is the
morphism of pairs `overPair` of `Φ̂ τ ≫ fibreFaceMap` (which lies over `δ i`). -/
theorem fibreTrivPhiPair_comp_fibreExcisionPair :
    fibreTrivPhiPair L τ hbτ ≫
        fibreExcisionPair (singMap p) σ τ i hτ =
      overPair (singMap p) σ i
        (fibreTrivPhi L τ hbτ ≫ fibreFaceMap (singMap p) σ τ i hτ)
        (fibreTrivPhi_comp_fibreFaceMap_comp_snd L σ τ i hτ hbτ) := by
  apply MorphismProperty.Arrow.Hom.ext
  · show fibreTrivPhiBoundary L τ hbτ ≫
        fibreExcisionLeft (singMap p) σ τ i hτ =
      overPairLeft (singMap p) σ i
        (fibreTrivPhi L τ hbτ ≫ fibreFaceMap (singMap p) σ τ i hτ)
        (fibreTrivPhi_comp_fibreFaceMap_comp_snd L σ τ i hτ hbτ)
    refine (cancel_mono (fibreHorn (singMap p) σ i).ι).1 ?_
    rw [Category.assoc, fibreExcisionLeft_ι, overPairLeft_ι, ← Category.assoc,
      fibreTrivPhiBoundary_ι, Category.assoc]
  · show fibreTrivPhi L τ hbτ ≫ fibreExcisionRight (singMap p) σ τ i hτ =
      overPairRight (singMap p) σ i
        (fibreTrivPhi L τ hbτ ≫ fibreFaceMap (singMap p) σ τ i hτ)
        (fibreTrivPhi_comp_fibreFaceMap_comp_snd L σ τ i hτ hbτ)
    refine (cancel_mono (fibreBoundary (singMap p) σ).ι).1 ?_
    rw [Category.assoc, fibreExcisionRight_ι, overPairRight_ι]

/-- **(C)** Strict compatibility of `Φ̂` on pairs with the faces `δ i`, `i ≠ 0`: for `τ = d_i σ`
the two morphisms of pairs `(∂Δ[d] ⊗ Sing F ⊆ Δ[d] ⊗ Sing F) ⟶ (Y_{Λ_i} ⊆ ∂Yσ)`, namely the
excision map followed by `Φ̂ σ` on horn pairs and `Φ̂ τ` followed by `fibreExcisionPair`, agree on
the nose. -/
theorem fibreTrivPhiPair_face (hi : i ≠ 0) :
    kunnethExcisionMap d i (Sing (fiber p b₀)) ≫ fibreTrivPhiHornPair L σ hbσ i =
      fibreTrivPhiPair L τ hbτ ≫
        fibreExcisionPair (singMap p) σ τ i hτ := by
  rw [kunnethExcisionMap_comp_fibreTrivPhiHornPair,
    fibreTrivPhiPair_comp_fibreExcisionPair L σ τ i hτ hbτ]
  exact overPair_congr _ σ i _ _ (fibreTrivPhi_face L σ τ i hτ hbσ hbτ hi)

end Relations

section HomologyFaces

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ}
  (σ : (Sing B).nonDegenerate (d + 1)) (τ : (Sing B).nonDegenerate d)

/-- Compatibility of `Φ̂` on pairs with the faces `δ i`, `i ≠ 0`, on relative homology, see
`fibreTrivPhiPair_face`. -/
theorem homologyMap_fibreTrivPhiPair_face (i : Fin (d + 2))
    (hτ : τ.1 = (Sing B).δ i σ.1) {b₀ : B}
    (hbσ : simplexMap σ.1 (vertex0 (d + 1)) = b₀) (hbτ : simplexMap τ.1 (vertex0 d) = b₀)
    (hi : i ≠ 0) (n : ℕ) :
    SSetPair.homologyMap (kunnethExcisionMap d i (Sing (fiber p b₀))) R n ≫
        SSetPair.homologyMap (fibreTrivPhiHornPair L σ hbσ i) R n =
      SSetPair.homologyMap (fibreTrivPhiPair L τ hbτ) R n ≫
        SSetPair.homologyMap
          (fibreExcisionPair (singMap p) σ τ i hτ) R n := by
  rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
    fibreTrivPhiPair_face L σ τ i hτ hbσ hbτ hi]

/-- **(D)** Twisted compatibility of `Φ̂` with the face `δ 0` on relative homology.  Let `F₀` and
`F₁` be the fibres over `σ(0)` and `σ(1) = τ(0)`, and `T : F₀ → F₁` the transport along the edge
`0 → 1` of `σ`.  Then the two maps
`H_n(Δ[d] ⊗ Sing F₀, ∂Δ[d] ⊗ Sing F₀) ⟶ H_n(∂Yσ, Y_{Λ_0})`, one given by the excision map of the
Künneth pair followed by `Φ̂ σ` on horn pairs, the other by `Sing T` followed by `Φ̂ τ` and
`fibreExcisionPair`, agree.  This follows from `fibreTrivPhi_face_zero` and homotopy invariance,
`homologyMap_overPair_eq_of_overHomotopy`. -/
theorem homologyMap_fibreTrivPhiPair_face_zero (hτ : τ.1 = (Sing B).δ 0 σ.1) (n : ℕ) :
    SSetPair.homologyMap
        (kunnethExcisionMap d 0 (Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1)))))) R n ≫
      SSetPair.homologyMap (fibreTrivPhiHornPair L σ rfl 0) R n =
    SSetPair.homologyMap
        (kunnethPairMap d (singMap (edgeTransport L (simplexMap σ.1))))
        R n ≫
      SSetPair.homologyMap (fibreTrivPhiPair L τ (simplexMap_face_zero_vertex0 σ τ hτ)) R n ≫
        SSetPair.homologyMap
          (fibreExcisionPair (singMap p) σ τ 0 hτ) R n := by
  obtain ⟨H⟩ := fibreTrivPhi_face_zero L σ τ hτ
  rw [← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp, ← SSetPair.homologyMap_comp,
    kunnethExcisionMap_comp_fibreTrivPhiHornPair,
    fibreTrivPhiPair_comp_fibreExcisionPair L σ τ 0 hτ (simplexMap_face_zero_vertex0 σ τ hτ),
    kunnethPairMap_comp_overPair]
  exact homologyMap_overPair_eq_of_overHomotopy R (singMap p) σ 0 _ _
    _ _ H n

end HomologyFaces

section Connecting

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} {b₀ : B}
  (σ : (Sing B).nonDegenerate (d + 1)) (hb : simplexMap σ.1 (vertex0 (d + 1)) = b₀)
  (i : Fin (d + 2))

/-- **(E)** Compatibility of `Φ̂` with the connecting maps.  The connecting map of the pair
`(∂Yσ ⊆ Yσ)` followed by the projection `H_n(∂Yσ) ⟶ H_n(∂Yσ, Y_{Λ_i})`, precomposed with `Φ̂ σ` on
relative homology, equals the connecting map of the triple `(Δ[d + 1] ⊗ Sing F, ∂Δ[d + 1] ⊗ Sing F,
Λ[d + 1, i] ⊗ Sing F)` (`kunnethTripleδ`) followed by `Φ̂ σ` on horn pairs.  This is naturality of
the connecting map and of the projection with respect to morphisms of pairs. -/
theorem homologyMap_fibreTrivPhiPair_comp_homologyδ_comp_homologyπ (n : ℕ) :
    SSetPair.homologyMap (fibreTrivPhiPair L σ hb) R (n + 1) ≫
        (cellPair (singMap p) σ).homologyδ R (n + 1) n ≫
          (fibreHornPair (singMap p) σ i).homologyπ R n =
      kunnethTripleδ R d i n (Sing (fiber p b₀)) ≫
        SSetPair.homologyMap (fibreTrivPhiHornPair L σ hb i) R n := by
  have h1 := pair_homologyδ_naturality R (fibreTrivPhiPair L σ hb) (n + 1) n rfl
  have h2 := pair_homologyπ_naturality R (fibreTrivPhiHornPair L σ hb i) n
  have e1 := Category.assoc (SSetPair.homologyMap (fibreTrivPhiPair L σ hb) R (n + 1))
    ((cellPair (singMap p) σ).homologyδ R (n + 1) n)
    ((fibreHornPair (singMap p) σ i).homologyπ R n)
  rw [← e1, ← h1]
  exact ((Category.assoc _ _ _).trans
    (congrArg (fun x => (kunnethPair (d + 1) (Sing (fiber p b₀))).homologyδ R (n + 1) n ≫ x)
      h2)).trans (Category.assoc _ _ _).symm

end Connecting

section Assembled

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ}
  (σ : (Sing B).nonDegenerate (d + 1)) (τ : (Sing B).nonDegenerate d)

/-- **The connecting map of `σ` in terms of Künneth.**  Under the isomorphism `cellHomologyIso`
the connecting map `H_{m+d+1}(Yσ, ∂Yσ) → H_{m+d}(∂Yσ)` followed by the projection
`H_{m+d}(∂Yσ) → H_{m+d}(∂Yσ, Y_{Λ_i})` becomes the connecting map `kunnethTripleδ` of the triple
`(Δ[d+1] ⊗ Sing F, ∂Δ[d+1] ⊗ Sing F, Λ[d+1,i] ⊗ Sing F)`, followed by `Φ̂ σ` on horn pairs. -/
theorem cellHomologyIso_inv_comp_homologyδ_comp_homologyπ {b₀ : B}
    (hb : simplexMap σ.1 (vertex0 (d + 1)) = b₀) (i : Fin (d + 2)) (m : ℕ) :
    (cellHomologyIso R L σ hb m).inv ≫
        (cellPair (singMap p) σ).homologyδ R (m + (d + 1)) (m + d) ≫
          (fibreHornPair (singMap p) σ i).homologyπ R (m + d) =
      (kunnethIso R (d + 1) m (Sing (fiber p b₀))).inv ≫
        kunnethTripleδ R d i (m + d) (Sing (fiber p b₀)) ≫
          SSetPair.homologyMap (fibreTrivPhiHornPair L σ hb i) R (m + d) := by
  have h := homologyMap_fibreTrivPhiPair_comp_homologyδ_comp_homologyπ R L σ hb i (m + d)
  simp only [cellHomologyIso, cellPairIsoKunneth, Iso.trans_inv, Category.assoc]
  exact congrArg (fun t => (kunnethIso R (d + 1) m (Sing (fiber p b₀))).inv ≫ t) h

/-- **Strict compatibility with the faces `δ i`, `i ≠ 0`, in terms of Künneth.**  For `τ = d_i σ`,
`(kunnethIso d m).inv` followed by the excision map `kunnethExcisionMap` of the Künneth pairs and
`Φ̂ σ` on horn pairs equals `(cellHomologyIso τ m).inv` followed by the excision map
`fibreExcisionPair` of the fibres. -/
theorem kunnethIso_inv_comp_excision_comp_fibreTrivPhiHornPair (i : Fin (d + 2))
    (hτ : τ.1 = (TopCat.toSSet.obj (TopCat.of B)).δ i σ.1) {b₀ : B}
    (hbσ : simplexMap σ.1 (vertex0 (d + 1)) = b₀) (hbτ : simplexMap τ.1 (vertex0 d) = b₀)
    (hi : i ≠ 0) (m : ℕ) :
    (kunnethIso R d m (Sing (fiber p b₀))).inv ≫
        SSetPair.homologyMap (kunnethExcisionMap d i (Sing (fiber p b₀))) R (m + d) ≫
          SSetPair.homologyMap (fibreTrivPhiHornPair L σ hbσ i) R (m + d) =
      (cellHomologyIso R L τ hbτ m).inv ≫
        SSetPair.homologyMap (fibreExcisionPair (singMap p) σ τ i hτ) R (m + d) := by
  have h := homologyMap_fibreTrivPhiPair_face R L σ τ i hτ hbσ hbτ hi (m + d)
  simp only [cellHomologyIso, cellPairIsoKunneth, Iso.trans_inv, Category.assoc]
  exact congrArg (fun t => (kunnethIso R d m (Sing (fiber p b₀))).inv ≫ t) h

/-- **Twisted compatibility with the face `δ 0` in terms of Künneth.**  For `τ = d_0 σ`, with
`T : F_σ → F_τ` the transport along the edge `0 → 1` of `σ`: `(kunnethIso d m).inv` followed by the
excision map `kunnethExcisionMap` and `Φ̂ σ` on horn pairs equals the map induced by `T` on
`H_m` followed by `(cellHomologyIso τ m).inv` and the excision map `fibreExcisionPair`. -/
theorem kunnethIso_inv_comp_excision_comp_fibreTrivPhiHornPair_zero
    (hτ : τ.1 = (TopCat.toSSet.obj (TopCat.of B)).δ 0 σ.1) (m : ℕ) :
    (kunnethIso R d m (Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1)))))).inv ≫
        SSetPair.homologyMap
          (kunnethExcisionMap d 0 (Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1)))))) R (m + d) ≫
          SSetPair.homologyMap (fibreTrivPhiHornPair L σ rfl 0) R (m + d) =
      SSet.homologyMap (singMap (edgeTransport L (simplexMap σ.1))) R m ≫
        (cellHomologyIso R L τ (simplexMap_face_zero_vertex0 σ τ hτ) m).inv ≫
          SSetPair.homologyMap (fibreExcisionPair (singMap p) σ τ 0 hτ) R (m + d) := by
  have h := homologyMap_fibreTrivPhiPair_face_zero R L σ τ hτ (m + d)
  have hnat := Kunneth.inv_comp_naturality
    (SSetPair.homologyMap
      (kunnethPairMap d (singMap (edgeTransport L (simplexMap σ.1)))) R (m + d))
    (SSet.homologyMap (singMap (edgeTransport L (simplexMap σ.1))) R m)
    (kunnethIso R d m (Sing (fiber p (simplexMap σ.1 (vertex0 (d + 1))))))
    (kunnethIso R d m (Sing (fiber p (simplexMap σ.1 (vertex1 d)))))
    (kunnethIso_naturality R d m (singMap (edgeTransport L (simplexMap σ.1))))
  simp only [cellHomologyIso, cellPairIsoKunneth, Iso.trans_inv, Category.assoc]
  rw [h, ← Category.assoc, ← hnat, Category.assoc]

/-- **The `0`-th face component of `d¹`.**  For `τ = d_0 σ`, with `T : F_σ → F_τ` the transport
along the edge `0 → 1` of `σ`: under the isomorphisms `cellHomologyIso`, the connecting map of
`(∂Yσ ⊆ Yσ)` followed by the projection `H(∂Yσ) → H(∂Yσ, Y_{Λ_0})` is the map induced by `T`
followed by the excision map `fibreExcisionPair`
`H_{m+d}(Yτ, ∂Yτ) → H_{m+d}(∂Yσ, Y_{Λ_0})`. -/
theorem cellHomologyIso_inv_comp_homologyδ_comp_homologyπ_zero
    (hτ : τ.1 = (TopCat.toSSet.obj (TopCat.of B)).δ 0 σ.1) (m : ℕ) :
    (cellHomologyIso R L σ rfl m).inv ≫
        (cellPair (singMap p) σ).homologyδ R (m + (d + 1)) (m + d) ≫
          (fibreHornPair (singMap p) σ 0).homologyπ R (m + d) =
      SSet.homologyMap (singMap (edgeTransport L (simplexMap σ.1))) R m ≫
        (cellHomologyIso R L τ (simplexMap_face_zero_vertex0 σ τ hτ) m).inv ≫
          SSetPair.homologyMap (fibreExcisionPair (singMap p) σ τ 0 hτ) R (m + d) := by
  rw [cellHomologyIso_inv_comp_homologyδ_comp_homologyπ R L σ rfl 0 m, ← Category.assoc,
    kunnethIso_succ_inv_kunnethTripleδ, Category.assoc,
    kunnethIso_inv_comp_excision_comp_fibreTrivPhiHornPair_zero R L σ τ hτ m]

end Assembled

end StableAdams.EtaleHomotopyType.OddSphere.Serre
