module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexContraction
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.CellTrivialization.CellPair
public import Mathlib.AlgebraicTopology.SingularSet
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar

/-!
# Fibre homotopy triviality over simplices, as simplicial homotopy equivalences

Let `p : E → B` be a continuous map with a lifting function `L` (a Hurewicz connection, see
`StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.LiftingFunction`) and let
`f = Sing p : Sing E ⟶ Sing B` be the induced map of
singular simplicial sets.  For a nondegenerate `d`-simplex `σ` of `Sing B`, viewed as a continuous
map `σ : Δ^d → B`, `Yσ = fibre f σ` is the pullback of `f` along the characteristic map
`Δ[d] ⟶ Sing B` of `σ` (the cell of `Sing E` over `σ`, see
`StableAdams.AlgebraicTopology.SerreSpectralSequence.Simplicial.SkeletalFiltration.Basic`),
`∂Yσ ⊆ Yσ` is the preimage of `∂Δ[d]`, and `cellPair f σ = (∂Yσ ⊆ Yσ)`.  Let `F = p⁻¹ (b₀)` be the
fibre over `b₀ = σ (0)`, the image of the vertex `0` of `Δ^d`.

Contracting `Δ^d` onto its vertex `0` along straight lines, the fibre homotopy triviality of
`StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.LiftingFunction` gives maps
`Φ : Δ^d × F → σ^* E`, `Ψ : σ^* E → Δ^d × F` over `Δ^d`
whose composites are fibrewise homotopic to the identities.  We transfer this to simplicial sets.
The compatibility with the faces of `σ` is in
`StableAdams.AlgebraicTopology.SerreSpectralSequence.FiberTransport.SimplexTrivializationFaces`.

## Main results

* `fibreTrivPhi`, `fibreTrivPsi`: the simplicial maps `Φ̂ : Δ[d] ⊗ Sing F ⟶ Yσ` and
  `Ψ̂ : Yσ ⟶ Δ[d] ⊗ Sing F` over `Δ[d]`.  An `m`-simplex `(α, ρ)` of `Δ[d] ⊗ Sing F`
  (`α : ⦋m⦌ ⟶ ⦋d⦌`, `ρ : Δ^m → F`) is sent by `Φ̂` to the simplex of the pullback whose `Sing E`
  component is `t ↦ (Φ (|α| t, ρ t)).2` and whose `Δ[d]` component is `α`, where
  `|α| : Δ^m → Δ^d` is the affine map induced by `α`; similarly for `Ψ̂`.
* `FiberTriv.homT`, `FiberTriv.homY`: the simplicial homotopies `Ψ̂ ∘ Φ̂ ≃ id` of
  `Δ[d] ⊗ Sing F` and `Φ̂ ∘ Ψ̂ ≃ id` of `Yσ`, `((x, τ) ↦ (t ↦ K (τ(t), x(t))))` for the
  topological fibrewise homotopies `K`.  Every stage commutes with the projection to `Δ[d]`
  (`FiberTriv.homT_comp_fst`, `FiberTriv.homY_comp_snd`); hence they restrict over `∂Δ[d]`
  (`FiberTriv.homTBoundary`, `FiberTriv.homYBoundary`).
* `cellPairIsoKunneth`: the isomorphism of relative homology
  `H_n(Yσ, ∂Yσ) ≅ H_n(Δ[d] ⊗ Sing F, ∂Δ[d] ⊗ Sing F)` (induced by `Ψ̂`, with inverse induced by
  `Φ̂`), and `cellHomologyIso`: the composite with `kunnethIso`,
  `H_{m+d}(Yσ, ∂Yσ) ≅ H_m(F)`, for coefficients in any abelian category with coproducts
  (for instance `ModuleCat ℤ`, `ModuleCat ℚ`).

The simplicial homotopies are obtained from the topological ones, which are `Nonempty` statements,
by choice.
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

/-- The topological standard `m`-simplex. -/
abbrev FiberTriv.TopSimplex (m : ℕ) : Type := StdSimplex ℝ (Fin (m + 1))

open FiberTriv

/-- The affine map `|θ| : Δ^m' → Δ^m` induced by a morphism `θ : ⦋m'⦌ ⟶ ⦋m⦌`. -/
def FiberTriv.realize {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) : C(TopSimplex m', TopSimplex m) :=
  ⟨StdSimplex.map θ, StdSimplex.continuous_map ℝ _⟩

/-- Realization is functorial: `|θ ≫ θ'| = |θ'| ∘ |θ|`. -/
theorem FiberTriv.realize_comp {m m' m'' : ℕ} (θ : ⦋m''⦌ ⟶ ⦋m'⦌) (θ' : ⦋m'⦌ ⟶ ⦋m⦌) :
    realize (θ ≫ θ') = (realize θ').comp (realize θ) := by
  ext x : 1
  exact StdSimplex.map_comp x (⇑(ConcreteCategory.hom θ)) (⇑(ConcreteCategory.hom θ'))

/-- The identification of the `m`-simplices of the singular simplicial set of `W` with the
continuous maps `Δ^m → W`. -/
def FiberTriv.singEquiv (W : Type u) [TopologicalSpace W] (m : ℕ) :
    (Sing W) _⦋m⦌ ≃ C(TopSimplex m, W) :=
  TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋m⦌)

/-- The simplicial operators of `Sing W` are given by precomposition with the realization. -/
theorem FiberTriv.singEquiv_map (W : Type u) [TopologicalSpace W] {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (x : (Sing W) _⦋m⦌) :
    singEquiv W m' ((TopCat.toSSet.obj (TopCat.of W)).map θ.op x) =
      (singEquiv W m x).comp (realize θ) := by
  ext z
  rfl

/-- The map `Sing g : Sing W ⟶ Sing W'` is postcomposition with `g`. -/
theorem FiberTriv.singEquiv_hom {W W' : Type u} [TopologicalSpace W] [TopologicalSpace W']
    (g : C(W, W'))
    {m : ℕ} (x : (Sing W) _⦋m⦌) :
    singEquiv W' m ((TopCat.toSSet.map (TopCat.ofHom g)).app (op ⦋m⦌) x) =
      g.comp (singEquiv W m x) := rfl

/-- A morphism `X ⟶ Sing W` from a compatible family of continuous maps. -/
def FiberTriv.singMk {X : SSet.{u}} {W : Type u} [TopologicalSpace W]
    (f : ∀ m : ℕ, X _⦋m⦌ → C(TopSimplex m, W))
    (hf : ∀ {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌),
      f m' (X.map θ.op x) = (f m x).comp (realize θ)) :
    X ⟶ Sing W where
  app n := TypeCat.ofHom fun x => (singEquiv W n.unop.len).symm (f n.unop.len x)
  naturality := by
    rintro ⟨⟨m⟩⟩ ⟨⟨m'⟩⟩ θ
    obtain ⟨θ, rfl⟩ : ∃ θ' : ⦋m'⦌ ⟶ ⦋m⦌, θ'.op = θ := ⟨θ.unop, rfl⟩
    ext x
    apply (singEquiv W m').injective
    show singEquiv W m' ((singEquiv W m').symm (f m' (X.map θ.op x))) =
      singEquiv W m' ((TopCat.toSSet.obj (TopCat.of W)).map θ.op ((singEquiv W m).symm (f m x)))
    rw [Equiv.apply_symm_apply, singEquiv_map, Equiv.apply_symm_apply, hf]

/-- The realization `|α| : Δ^m → Δ^d` of an `m`-simplex `α` of `Δ[d]`. -/
def FiberTriv.realizeCell {d m : ℕ} (α : (Δ[d] : SSet.{u}) _⦋m⦌) : C(TopSimplex m, TopSimplex d) :=
  realize (SSet.stdSimplex.objEquiv α)

/-- Realization of simplices of `Δ[d]` is compatible with the simplicial operators. -/
theorem FiberTriv.realizeCell_map {d m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (α : (Δ[d] : SSet.{u}) _⦋m⦌) :
    realizeCell ((Δ[d] : SSet.{u}).map θ.op α) = (realizeCell α).comp (realize θ) :=
  realize_comp θ (SSet.stdSimplex.objEquiv α)

/-- The coordinate `Δ^m → [0,1]` of an `m`-simplex of `Δ[1]`. -/
def FiberTriv.coord {m : ℕ} (τ : (Δ[1] : SSet.{u}) _⦋m⦌) : C(TopSimplex m, unitInterval) :=
  (⟨StdSimplex.homeomorphI, StdSimplex.homeomorphI.continuous⟩ :
    C(StdSimplex ℝ (Fin 2), unitInterval)).comp (realizeCell τ)

/-- The coordinate of a simplex of `Δ[1]` is compatible with the simplicial operators. -/
theorem FiberTriv.coord_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (τ : (Δ[1] : SSet.{u}) _⦋m⦌) :
    coord ((Δ[1] : SSet.{u}).map θ.op τ) = (coord τ).comp (realize θ) := by
  unfold coord
  rw [realizeCell_map]
  rfl

/-- Two maps `X ⟶ Sing W` are equal as soon as they agree on all simplices, viewed as
continuous maps `Δ^m → W`. -/
theorem FiberTriv.hom_ext_sing {X : SSet.{u}} {W : Type u} [TopologicalSpace W] {f g : X ⟶ Sing W}
    (h : ∀ (m : ℕ) (x : X _⦋m⦌),
      singEquiv W m (f.app (op ⦋m⦌) x) = singEquiv W m (g.app (op ⦋m⦌) x)) : f = g := by
  ext ⟨⟨m⟩⟩ x
  exact (singEquiv W m).injective (h m x)

/-! ### The maps `Φ̂` and `Ψ̂` -/

section Maps

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ}

/-- The vertex `0` of the topological standard simplex `Δ^d`. -/
def FiberTriv.vertex0 (d : ℕ) : TopSimplex d := StdSimplex.single 0

/-- The straight-line contraction of `Δ^d` onto its vertex `0`. -/
abbrev FiberTriv.contr (d : ℕ) : Contraction (TopSimplex d) (vertex0 d) :=
  stdSimplexContraction (vertex0 d)

/-- The continuous map `Δ^d → B` corresponding to a singular `d`-simplex of `B`. -/
def FiberTriv.simplexMap (s : (Sing B) _⦋d⦌) : C(TopSimplex d, B) := singEquiv B d s

variable (σt : C(TopSimplex d, B)) {b₀ : B} (hb : σt (vertex0 d) = b₀)

/-- The map `Φ : Δ^d × F → σ^* E` of fibre homotopy triviality. -/
abbrev FiberTriv.topPhi : C(TopSimplex d × fiber p b₀, pullbackSpace p σt) :=
  contrPhi L (contr d) σt hb

/-- The map `Ψ : σ^* E → Δ^d × F` of fibre homotopy triviality. -/
abbrev FiberTriv.topPsi : C(pullbackSpace p σt, TopSimplex d × fiber p b₀) :=
  contrPsi L (contr d) σt hb

/-- The singular simplex `t ↦ (Φ (|α| t, ρ t)).2` of `E`, for an `m`-simplex `α` of `Δ[d]` and a
singular simplex `ρ` of the fibre. -/
def FiberTriv.phiSimplex {m : ℕ} (α : (Δ[d] : SSet.{u}) _⦋m⦌) (ρ : C(TopSimplex m, fiber p b₀)) :
    C(TopSimplex m, E) :=
  (pullbackSnd p σt).comp ((topPhi L σt hb).comp ((realizeCell α).prodMk ρ))

/-- Compatibility of `phiSimplex` with the simplicial operators. -/
theorem FiberTriv.phiSimplex_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (α : (Δ[d] : SSet.{u}) _⦋m⦌)
    (ρ : C(TopSimplex m, fiber p b₀)) :
    phiSimplex L σt hb ((Δ[d] : SSet.{u}).map θ.op α) (ρ.comp (realize θ)) =
      (phiSimplex L σt hb α ρ).comp (realize θ) := by
  ext t
  simp only [phiSimplex, realizeCell_map]
  rfl

/-- The simplicial map `Δ[d] ⊗ Sing F ⟶ Sing E`, `(α, ρ) ↦ (t ↦ (Φ (|α| t, ρ t)).2)`. -/
def FiberTriv.phiE : (Δ[d] : SSet.{u}) ⊗ (Sing (fiber p b₀)) ⟶ Sing E :=
  singMk (fun m z => phiSimplex L σt hb z.1 (singEquiv _ m z.2))
    (fun θ z => by
      obtain ⟨α, y⟩ := z
      show phiSimplex L σt hb ((Δ[d] : SSet.{u}).map θ.op α)
        (singEquiv _ _ ((TopCat.toSSet.obj (TopCat.of (fiber p b₀))).map θ.op y)) =
          (phiSimplex L σt hb α (singEquiv _ _ y)).comp (realize θ)
      rw [singEquiv_map, phiSimplex_map])

/-- The singular simplex of the image of `α` under the characteristic map of `σ` is
`σ ∘ |α|`. -/
theorem FiberTriv.singEquiv_cellMap {B : Type u} [TopologicalSpace B] {d m : ℕ}
    (σ : ((Sing B)).nonDegenerate d) (α : (Δ[d] : SSet.{u}) _⦋m⦌) :
    singEquiv B m ((cellMap σ).app (op ⦋m⦌) α) = (simplexMap σ.1).comp (realizeCell α) := by
  rw [cellMap_app]
  exact singEquiv_map B _ σ.1

/-- The singular simplex corresponding to a simplex of `phiE`. -/
theorem FiberTriv.singEquiv_phiE {m : ℕ} (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    singEquiv E m ((phiE L σt hb).app (op ⦋m⦌) z) =
      phiSimplex L σt hb z.1 (singEquiv _ m z.2) := by
  unfold phiE
  exact Equiv.apply_symm_apply (singEquiv E m) _

variable (σ : ((Sing B)).nonDegenerate d)

/-- The map `phiE` lies over the characteristic map of `σ`: `p ∘ (Φ (|α| t, ρ t)).2 = σ (|α|
t)`. -/
theorem FiberTriv.phiE_comp (hb : simplexMap σ.1 (vertex0 d) = b₀) :
    phiE L (simplexMap σ.1) hb ≫ singMap p =
      fst _ _ ≫ cellMap σ := by
  refine hom_ext_sing fun m z => ?_
  show singEquiv B m ((singMap p).app (op ⦋m⦌)
      ((phiE L (simplexMap σ.1) hb).app (op ⦋m⦌) z)) =
    singEquiv B m ((cellMap σ).app (op ⦋m⦌) z.1)
  rw [singEquiv_hom, singEquiv_cellMap, singEquiv_phiE]
  ext t
  exact ((topPhi L (simplexMap σ.1) hb) ((realizeCell z.1) t, singEquiv _ m z.2 t)).2.symm

/-- The simplicial map `Φ̂ σ : Δ[d] ⊗ Sing F ⟶ Yσ` induced by the map `Φ : Δ^d × F → σ^* E` of
fibre homotopy triviality: an `m`-simplex `(α, ρ)` is sent to the pair of the singular simplex
`t ↦ (Φ (|α| t, ρ t)).2` of `E` and the simplex `α` of `Δ[d]`. -/
def fibreTrivPhi (hb : simplexMap σ.1 (vertex0 d) = b₀) :
    (Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀) ⟶ fibre (singMap p) σ :=
  pullback.lift (phiE L (simplexMap σ.1) hb) (fst _ _) (phiE_comp L σ hb)

/-- The first projection of `Φ̂ σ` is `phiE`. -/
theorem fibreFst_fibreTrivPhi (hb : simplexMap σ.1 (vertex0 d) = b₀) {m : ℕ}
    (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    fibreFst (singMap p) σ
      ((fibreTrivPhi L σ hb).app (op ⦋m⦌) z) = (phiE L (simplexMap σ.1) hb).app (op ⦋m⦌) z :=
  fibreFst_lift _ σ _ _ _ z

/-- The second projection of `Φ̂ σ` is the first projection of `Δ[d] ⊗ Sing F`: `Φ̂ σ` lies over
`Δ[d]`. -/
theorem fibreSnd_fibreTrivPhi (hb : simplexMap σ.1 (vertex0 d) = b₀) {m : ℕ}
    (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    fibreSnd (singMap p) σ
      ((fibreTrivPhi L σ hb).app (op ⦋m⦌) z) = z.1 :=
  fibreSnd_lift _ σ _ _ _ z

/-- The pair of an `m`-simplex of `Δ[d]` and a singular simplex `x` of `E` over `σ ∘ |α|`, as a
singular simplex of `σ^* E`. -/
def FiberTriv.pullbackMk {A : Type*} [TopologicalSpace A] {Z : Type*} [TopologicalSpace Z]
    (g : C(A, B))
    (a : C(Z, A)) (x : C(Z, E)) (h : ∀ z, g (a z) = p (x z)) : C(Z, pullbackSpace p g) :=
  ⟨fun z => ⟨(a z, x z), h z⟩, Continuous.subtype_mk (a.continuous.prodMk x.continuous) _⟩

/-- The two projections of a simplex of `Yσ` are compatible as continuous maps: a simplex `(x, α)`
of the pullback satisfies `σ (|α| t) = p (x t)`. -/
theorem FiberTriv.cond_fibre {m : ℕ} (z : (fibre (singMap p) σ) _⦋m⦌) (t : TopSimplex m) :
    simplexMap σ.1 (realizeCell (fibreSnd (singMap p) σ z) t) =
      p (singEquiv E m (fibreFst (singMap p) σ z) t) := by
  have h := fibre_simplex_condition (singMap p) z
  have h' := congrArg (singEquiv B m) h
  rw [singEquiv_hom, singEquiv_cellMap] at h'
  exact (congrFun (congrArg DFunLike.coe h') t).symm

/-- An `m`-simplex of the pullback `Yσ` as a singular simplex of the topological pullback
`σ^* E`. -/
def FiberTriv.fibreSimplex {m : ℕ} (z : (fibre (singMap p) σ) _⦋m⦌) :
    C(TopSimplex m, pullbackSpace p (simplexMap σ.1)) :=
  pullbackMk (simplexMap σ.1) (realizeCell (fibreSnd (singMap p) σ z))
    (singEquiv E m (fibreFst (singMap p) σ z)) (cond_fibre σ z)

/-- Compatibility of `fibreSimplex` with the simplicial operators. -/
theorem FiberTriv.fibreSimplex_map {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (z : (fibre (singMap p) σ) _⦋m⦌) :
    fibreSimplex σ ((fibre (singMap p) σ).map θ.op z) =
      (fibreSimplex σ z).comp (realize θ) := by
  refine ContinuousMap.ext fun t => Subtype.ext (Prod.ext ?_ ?_)
  · show realizeCell (fibreSnd _ σ ((fibre _ σ).map θ.op z)) t =
      realizeCell (fibreSnd _ σ z) (realize θ t)
    rw [fibreSnd_map, realizeCell_map]
    rfl
  · show singEquiv E m' (fibreFst _ σ ((fibre _ σ).map θ.op z)) t =
      singEquiv E m (fibreFst _ σ z) (realize θ t)
    rw [fibreFst_map, singEquiv_map]
    rfl

/-- The singular simplex `t ↦ (Ψ (|α| t, x t)).2` of the fibre `F`, for an `m`-simplex `(x, α)` of
the pullback `Yσ`. -/
def FiberTriv.psiSimplex (hb : simplexMap σ.1 (vertex0 d) = b₀) {m : ℕ}
    (z : (fibre (singMap p) σ) _⦋m⦌) : C(TopSimplex m, fiber p b₀) :=
  (ContinuousMap.snd : C(TopSimplex d × fiber p b₀, fiber p b₀)).comp
    ((topPsi L (simplexMap σ.1) hb).comp (fibreSimplex σ z))

/-- The simplicial map `Yσ ⟶ Sing F`, `(x, α) ↦ (t ↦ (Ψ (|α| t, x t)).2)`. -/
def FiberTriv.psiF (hb : simplexMap σ.1 (vertex0 d) = b₀) :
    fibre (singMap p) σ ⟶ Sing (fiber p b₀) :=
  singMk (fun _ z => psiSimplex L σ hb z) (fun θ z => by
    show psiSimplex L σ hb ((fibre (singMap p) σ).map θ.op z) = _
    unfold psiSimplex
    rw [fibreSimplex_map]
    rfl)

/-- The simplicial map `Ψ̂ σ : Yσ ⟶ Δ[d] ⊗ Sing F` induced by the map `Ψ : σ^* E → Δ^d × F` of
fibre homotopy triviality. -/
def fibreTrivPsi (hb : simplexMap σ.1 (vertex0 d) = b₀) :
    fibre (singMap p) σ ⟶ (Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀) :=
  lift (pullback.snd _ _) (psiF L σ hb)

end Maps

/-! ### Simplicial homotopies -/

/-- The coordinate of a simplex of `Δ[1]` all of whose vertices are `0` is `0`. -/
theorem FiberTriv.coord_const_zero {m : ℕ} (τ : (Δ[1] : SSet.{u}) _⦋m⦌) (h : ∀ k, τ k = 0) :
    coord τ = ContinuousMap.const _ 0 := by
  refine ContinuousMap.ext fun t => ?_
  have h1 : (⇑(ConcreteCategory.hom (SSet.stdSimplex.objEquiv τ)) : Fin (m + 1) → Fin (1 + 1)) =
      fun _ => 0 := funext h
  show StdSimplex.homeomorphI (StdSimplex.map _ t) = 0
  rw [h1, StdSimplex.map_const, StdSimplex.homeomorphI_single_zero]

/-- The coordinate of a simplex of `Δ[1]` all of whose vertices are `1` is `1`. -/
theorem FiberTriv.coord_const_one {m : ℕ} (τ : (Δ[1] : SSet.{u}) _⦋m⦌) (h : ∀ k, τ k = 1) :
    coord τ = ContinuousMap.const _ 1 := by
  refine ContinuousMap.ext fun t => ?_
  have h1 : (⇑(ConcreteCategory.hom (SSet.stdSimplex.objEquiv τ)) : Fin (m + 1) → Fin (1 + 1)) =
      fun _ => 1 := funext h
  show StdSimplex.homeomorphI (StdSimplex.map _ t) = 1
  rw [h1, StdSimplex.map_const, StdSimplex.homeomorphI_single_one]

/-- The coordinate of the `Δ[1]`-component of `ι₀` is `0`. -/
theorem FiberTriv.coord_ι₀ {X : SSet.{u}} {m : ℕ} (x : X _⦋m⦌) :
    coord (SSet.ι₀.app (op ⦋m⦌) x).2 = ContinuousMap.const _ 0 :=
  coord_const_zero _ (fun k => SSet.ι₀_app_snd_apply x k)

/-- The coordinate of the `Δ[1]`-component of `ι₁` is `1`. -/
theorem FiberTriv.coord_ι₁ {X : SSet.{u}} {m : ℕ} (x : X _⦋m⦌) :
    coord (SSet.ι₁.app (op ⦋m⦌) x).2 = ContinuousMap.const _ 1 :=
  coord_const_one _ (fun k => SSet.ι₁_app_snd_apply x k)

section Transfer

variable {Z : Type*} [TopologicalSpace Z] {W : Type u} [TopologicalSpace W]

/-- The singular simplex `t ↦ K (coord τ t, z t)`, for a homotopy `K : [0,1] × Z → W`, a singular
simplex `z` of `Z` and an `m`-simplex `τ` of `Δ[1]`. -/
def FiberTriv.homSimplex (K : C(unitInterval × Z, W)) {m : ℕ} (z : C(TopSimplex m, Z))
    (τ : (Δ[1] : SSet.{u}) _⦋m⦌) : C(TopSimplex m, W) :=
  K.comp ((coord τ).prodMk z)

/-- Compatibility of `homSimplex` with the simplicial operators. -/
theorem FiberTriv.homSimplex_map (K : C(unitInterval × Z, W)) {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (z : C(TopSimplex m, Z)) (τ : (Δ[1] : SSet.{u}) _⦋m⦌) :
    homSimplex K (z.comp (realize θ)) ((Δ[1] : SSet.{u}).map θ.op τ) =
      (homSimplex K z τ).comp (realize θ) := by
  unfold homSimplex
  rw [coord_map]
  rfl

/-- The morphism `X ⊗ Δ[1] ⟶ Sing W` induced by a homotopy `K : [0,1] × Z → W` and a realization
`zOf` of the simplices of `X` as singular simplices of `Z`. -/
def FiberTriv.homotopyMk {X : SSet.{u}} (zOf : ∀ m : ℕ, X _⦋m⦌ → C(TopSimplex m, Z))
    (hz : ∀ {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌),
      zOf m' (X.map θ.op x) = (zOf m x).comp (realize θ)) (K : C(unitInterval × Z, W)) :
    X ⊗ (Δ[1] : SSet.{u}) ⟶ Sing W :=
  singMk (fun m x => homSimplex K (zOf m x.1) x.2) (fun θ x => by
    obtain ⟨y, τ⟩ := x
    show homSimplex K (zOf _ (X.map θ.op y)) ((Δ[1] : SSet.{u}).map θ.op τ) =
      (homSimplex K (zOf _ y) τ).comp (realize θ)
    rw [hz, homSimplex_map])

/-- The singular simplex corresponding to a simplex of `homotopyMk`. -/
theorem FiberTriv.singEquiv_homotopyMk {X : SSet.{u}} (zOf : ∀ m : ℕ, X _⦋m⦌ → C(TopSimplex m, Z))
    (hz : ∀ {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌),
      zOf m' (X.map θ.op x) = (zOf m x).comp (realize θ)) (K : C(unitInterval × Z, W)) {m : ℕ}
    (x : (X ⊗ (Δ[1] : SSet.{u})) _⦋m⦌) :
    singEquiv W m ((homotopyMk zOf hz K).app (op ⦋m⦌) x) = homSimplex K (zOf m x.1) x.2 := by
  unfold homotopyMk
  exact Equiv.apply_symm_apply (singEquiv W m) _

/-- The restriction of `homotopyMk` along `ι₀` is the topological homotopy at time `0`. -/
theorem FiberTriv.singEquiv_ι₀_homotopyMk {X : SSet.{u}}
    (zOf : ∀ m : ℕ, X _⦋m⦌ → C(TopSimplex m, Z))
    (hz : ∀ {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌),
      zOf m' (X.map θ.op x) = (zOf m x).comp (realize θ)) (K : C(unitInterval × Z, W)) {m : ℕ}
    (x : X _⦋m⦌) :
    singEquiv W m ((SSet.ι₀ ≫ homotopyMk zOf hz K).app (op ⦋m⦌) x) =
      K.comp ((ContinuousMap.const _ 0).prodMk (zOf m x)) := by
  show singEquiv W m ((homotopyMk zOf hz K).app (op ⦋m⦌) (SSet.ι₀.app (op ⦋m⦌) x)) = _
  rw [singEquiv_homotopyMk]
  exact congrArg (fun c => K.comp (c.prodMk (zOf m x))) (coord_ι₀ x)

/-- The restriction of `homotopyMk` along `ι₁` is the topological homotopy at time `1`. -/
theorem FiberTriv.singEquiv_ι₁_homotopyMk {X : SSet.{u}}
    (zOf : ∀ m : ℕ, X _⦋m⦌ → C(TopSimplex m, Z))
    (hz : ∀ {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌) (x : X _⦋m⦌),
      zOf m' (X.map θ.op x) = (zOf m x).comp (realize θ)) (K : C(unitInterval × Z, W)) {m : ℕ}
    (x : X _⦋m⦌) :
    singEquiv W m ((SSet.ι₁ ≫ homotopyMk zOf hz K).app (op ⦋m⦌) x) =
      K.comp ((ContinuousMap.const _ 1).prodMk (zOf m x)) := by
  show singEquiv W m ((homotopyMk zOf hz K).app (op ⦋m⦌) (SSet.ι₁.app (op ⦋m⦌) x)) = _
  rw [singEquiv_homotopyMk]
  exact congrArg (fun c => K.comp (c.prodMk (zOf m x))) (coord_ι₁ x)

end Transfer

/-! ### The homotopies `Ψ̂ ∘ Φ̂ ≃ id` and `Φ̂ ∘ Ψ̂ ≃ id` -/

section Homotopies

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} {b₀ : B} (σ : ((Sing B)).nonDegenerate d)
  (hb : simplexMap σ.1 (vertex0 d) = b₀)

/-- The simplex `Φ̂ σ (α, ρ)` of `Yσ`, viewed as a singular simplex of `σ^* E`, is
`t ↦ Φ (|α| t, ρ t)`. -/
theorem FiberTriv.fibreSimplex_fibreTrivPhi {m : ℕ}
    (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    fibreSimplex σ ((fibreTrivPhi L σ hb).app (op ⦋m⦌) z) =
      (topPhi L (simplexMap σ.1) hb).comp
        ((realizeCell z.1).prodMk (singEquiv (fiber p b₀) m z.2)) := by
  refine ContinuousMap.ext fun t => Subtype.ext (Prod.ext ?_ ?_)
  · show realizeCell (fibreSnd _ σ ((fibreTrivPhi L σ hb).app (op ⦋m⦌) z)) t = realizeCell z.1 t
    rw [fibreSnd_fibreTrivPhi]
  · show singEquiv E m (fibreFst _ σ ((fibreTrivPhi L σ hb).app (op ⦋m⦌) z)) t =
      (topPhi L (simplexMap σ.1) hb (realizeCell z.1 t, singEquiv (fiber p b₀) m z.2 t)).1.2
    rw [fibreFst_fibreTrivPhi, singEquiv_phiE]
    rfl

/-- The singular simplex corresponding to a simplex of `psiF`. -/
theorem FiberTriv.singEquiv_psiF {m : ℕ} (z : (fibre (singMap p) σ) _⦋m⦌) :
    singEquiv (fiber p b₀) m ((psiF L σ hb).app (op ⦋m⦌) z) = psiSimplex L σ hb z := by
  unfold psiF
  exact Equiv.apply_symm_apply (singEquiv _ m) _

/-- The fibrewise homotopy `Ψ ∘ Φ ≃ id` of `Δ^d × F`. -/
noncomputable def FiberTriv.topHomT :
    ContinuousMap.HomotopyWith ((topPsi L (simplexMap σ.1) hb).comp (topPhi L (simplexMap σ.1) hb))
      (ContinuousMap.id _)
      (fun h => (ContinuousMap.fst : C(TopSimplex d × fiber p b₀, TopSimplex d)).comp h =
        ContinuousMap.fst) :=
  Classical.choice (contrPsi_comp_contrPhi_fibrewiseHomotopic L (contr d) (simplexMap σ.1) hb)

/-- The fibrewise homotopy `Φ ∘ Ψ ≃ id` of `σ^* E`. -/
noncomputable def FiberTriv.topHomY :
    ContinuousMap.HomotopyWith ((topPhi L (simplexMap σ.1) hb).comp (topPsi L (simplexMap σ.1) hb))
      (ContinuousMap.id _)
      (fun h => (pullbackProj p (simplexMap σ.1)).comp h = pullbackProj p (simplexMap σ.1)) :=
  Classical.choice (contrPhi_comp_contrPsi_fibrewiseHomotopic L (contr d) (simplexMap σ.1) hb)

/-- The realization of the simplices of `Δ[d] ⊗ Sing F` as singular simplices of `Δ^d × F`. -/
def FiberTriv.zOfT (b₀ : B) (m : ℕ) (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    C(TopSimplex m, TopSimplex d × fiber p b₀) :=
  (realizeCell z.1).prodMk (singEquiv (fiber p b₀) m z.2)

/-- Compatibility of `zOfT` with the simplicial operators. -/
theorem FiberTriv.zOfT_map (b₀ : B) {m m' : ℕ} (θ : ⦋m'⦌ ⟶ ⦋m⦌)
    (z : ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) _⦋m⦌) :
    zOfT (p := p) b₀ m' (((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)).map θ.op z) =
      (zOfT (p := p) b₀ m z).comp (realize θ) := by
  obtain ⟨α, y⟩ := z
  refine ContinuousMap.ext fun t => Prod.ext ?_ ?_
  · exact congrFun (congrArg DFunLike.coe (realizeCell_map θ α)) t
  · exact congrFun (congrArg DFunLike.coe (singEquiv_map _ θ y)) t

/-- The `F`-component of the simplicial homotopy `Ψ̂ ∘ Φ̂ ≃ id`: the transfer of the second
component of the fibrewise homotopy `Ψ ∘ Φ ≃ id`. -/
noncomputable def FiberTriv.homTF :
    ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) ⊗ (Δ[1] : SSet.{u}) ⟶ Sing (fiber p b₀) :=
  homotopyMk (zOfT (p := p) b₀) (fun θ z => zOfT_map b₀ θ z)
    ((ContinuousMap.snd : C(TopSimplex d × fiber p b₀, fiber p b₀)).comp
      (topHomT L σ hb).toContinuousMap)

/-- The simplicial homotopy `Ψ̂ ∘ Φ̂ ≃ id` of `Δ[d] ⊗ Sing F`. -/
noncomputable def FiberTriv.homT :
    ((Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀)) ⊗ (Δ[1] : SSet.{u}) ⟶
      (Δ[d] : SSet.{u}) ⊗ Sing (fiber p b₀) :=
  lift (fst _ _ ≫ fst _ _) (homTF L σ hb)

/-- The homotopy `homTF` starts at `Φ̂ ≫ Ψ̂` (second component). -/
theorem FiberTriv.ι₀_homTF :
    SSet.ι₀ ≫ homTF L σ hb = fibreTrivPhi L σ hb ≫ psiF L σ hb := by
  refine hom_ext_sing fun m z => ?_
  unfold homTF
  rw [singEquiv_ι₀_homotopyMk]
  show _ = singEquiv _ m ((psiF L σ hb).app (op ⦋m⦌) ((fibreTrivPhi L σ hb).app (op ⦋m⦌) z))
  rw [singEquiv_psiF, psiSimplex, fibreSimplex_fibreTrivPhi]
  refine ContinuousMap.ext fun t => ?_
  have h := (topHomT L σ hb).apply_zero (zOfT (p := p) b₀ m z t)
  exact congrArg Prod.snd h

/-- The homotopy `homTF` ends at the identity (second component). -/
theorem FiberTriv.ι₁_homTF : SSet.ι₁ ≫ homTF L σ hb = snd _ _ := by
  refine hom_ext_sing fun m z => ?_
  unfold homTF
  rw [singEquiv_ι₁_homotopyMk]
  refine ContinuousMap.ext fun t => ?_
  have h := (topHomT L σ hb).apply_one (zOfT (p := p) b₀ m z t)
  exact congrArg Prod.snd h

/-- `Φ̂ σ` lies over `Δ[d]`: it commutes with the projections to `Δ[d]`. -/
theorem fibreTrivPhi_comp_snd :
    fibreTrivPhi L σ hb ≫ pullback.snd (singMap p) (cellMap σ) =
      fst _ _ :=
  pullback.lift_snd _ _ _

/-- `Ψ̂ σ` lies over `Δ[d]`: it commutes with the projections to `Δ[d]`. -/
theorem fibreTrivPsi_comp_fst :
    fibreTrivPsi L σ hb ≫ fst _ _ = pullback.snd (singMap p) (cellMap σ) :=
  lift_fst _ _

/-- Every stage of `homT` lies over `Δ[d]`. -/
theorem FiberTriv.homT_comp_fst : homT L σ hb ≫ fst _ _ = fst _ _ ≫ fst _ _ := lift_fst _ _

/-- The homotopy `homT` starts at `Φ̂ ≫ Ψ̂`. -/
theorem FiberTriv.ι₀_homT : SSet.ι₀ ≫ homT L σ hb = fibreTrivPhi L σ hb ≫ fibreTrivPsi L σ hb := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, homT_comp_fst, ← Category.assoc, SSet.ι₀_fst, Category.id_comp,
      Category.assoc, fibreTrivPsi_comp_fst, fibreTrivPhi_comp_snd]
  · rw [Category.assoc, Category.assoc]
    have h1 : homT L σ hb ≫ snd _ _ = homTF L σ hb := lift_snd _ _
    have h2 : fibreTrivPsi L σ hb ≫ snd _ _ = psiF L σ hb := lift_snd _ _
    rw [h1, h2, ι₀_homTF]

/-- The homotopy `homT` ends at the identity. -/
theorem FiberTriv.ι₁_homT : SSet.ι₁ ≫ homT L σ hb = 𝟙 _ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, homT_comp_fst, ← Category.assoc, SSet.ι₁_fst, Category.id_comp]
  · rw [Category.assoc, Category.id_comp]
    have h1 : homT L σ hb ≫ snd _ _ = homTF L σ hb := lift_snd _ _
    rw [h1, ι₁_homTF]

/-- Every stage of the fibrewise homotopy `topHomY` lies over `Δ^d`. -/
theorem FiberTriv.topHomY_proj (s : unitInterval) (q : pullbackSpace p (simplexMap σ.1)) :
    ((topHomY L σ hb) (s, q)).1.1 = q.1.1 :=
  congrFun (congrArg DFunLike.coe ((topHomY L σ hb).prop s)) q

/-- The `E`-component of the simplicial homotopy `Φ̂ ∘ Ψ̂ ≃ id` of `Yσ`: the transfer of the
second projection of the fibrewise homotopy `Φ ∘ Ψ ≃ id` of `σ^* E`. -/
noncomputable def FiberTriv.homYE :
    fibre (singMap p) σ ⊗ (Δ[1] : SSet.{u}) ⟶ Sing E :=
  homotopyMk (fun _ z => fibreSimplex σ z) (fun θ z => fibreSimplex_map σ θ z)
    ((pullbackSnd p (simplexMap σ.1)).comp (topHomY L σ hb).toContinuousMap)

/-- The `E`-component of `homY` is compatible with the pullback condition. -/
theorem FiberTriv.homYE_comp :
    homYE L σ hb ≫ singMap p =
      (fst _ _ ≫ pullback.snd (singMap p) (cellMap σ)) ≫ cellMap σ := by
  refine hom_ext_sing fun m x => ?_
  show singEquiv B m ((singMap p).app (op ⦋m⦌)
      ((homYE L σ hb).app (op ⦋m⦌) x)) =
    singEquiv B m ((cellMap σ).app (op ⦋m⦌) (fibreSnd _ σ x.1))
  rw [singEquiv_hom, singEquiv_cellMap, homYE, singEquiv_homotopyMk]
  refine ContinuousMap.ext fun t => ?_
  have h1 := ((topHomY L σ hb) (coord x.2 t, fibreSimplex σ x.1 t)).2
  have h2 := topHomY_proj L σ hb (coord x.2 t) (fibreSimplex σ x.1 t)
  show p (((topHomY L σ hb) (coord x.2 t, fibreSimplex σ x.1 t)).1.2) = _
  rw [← h1, h2]
  rfl

/-- The simplicial homotopy `Φ̂ ∘ Ψ̂ ≃ id` of `Yσ`. -/
noncomputable def FiberTriv.homY :
    fibre (singMap p) σ ⊗ (Δ[1] : SSet.{u}) ⟶
      fibre (singMap p) σ :=
  pullback.lift (homYE L σ hb) (fst _ _ ≫ pullback.snd _ _) (homYE_comp L σ hb)

/-- The homotopy `homYE` starts at `Ψ̂ ≫ phiE`. -/
theorem FiberTriv.ι₀_homYE :
    SSet.ι₀ ≫ homYE L σ hb = fibreTrivPsi L σ hb ≫ phiE L (simplexMap σ.1) hb := by
  refine hom_ext_sing fun m z => ?_
  unfold homYE
  rw [singEquiv_ι₀_homotopyMk]
  show _ = singEquiv E m ((phiE L (simplexMap σ.1) hb).app (op ⦋m⦌)
    ((fibreTrivPsi L σ hb).app (op ⦋m⦌) z))
  rw [singEquiv_phiE]
  -- `singEquiv ∘ singEquiv.symm = id` is not definitional
  rw [show singEquiv (fiber p b₀) m ((fibreTrivPsi L σ hb).app (op ⦋m⦌) z).2 = psiSimplex L σ hb z
    from singEquiv_psiF L σ hb z]
  refine ContinuousMap.ext fun t => ?_
  have h := (topHomY L σ hb).apply_zero (fibreSimplex σ z t)
  exact congrArg (fun q => q.1.2) h

/-- The homotopy `homYE` ends at the first projection. -/
theorem FiberTriv.ι₁_homYE :
    SSet.ι₁ ≫ homYE L σ hb = pullback.fst (singMap p) (cellMap σ) := by
  refine hom_ext_sing fun m z => ?_
  unfold homYE
  rw [singEquiv_ι₁_homotopyMk]
  refine ContinuousMap.ext fun t => ?_
  have h := (topHomY L σ hb).apply_one (fibreSimplex σ z t)
  exact congrArg (fun q => q.1.2) h

/-- The first projection of `homY` is `homYE`. -/
theorem FiberTriv.homY_comp_fst : homY L σ hb ≫ fstMap _ σ = homYE L σ hb :=
  pullback.lift_fst _ _ _

/-- Every stage of `homY` lies over `Δ[d]`. -/
theorem FiberTriv.homY_comp_snd : homY L σ hb ≫ sndMap _ σ = fst _ _ ≫ sndMap _ σ :=
  pullback.lift_snd _ _ _

/-- The first projection of `Φ̂ σ` is `phiE`. -/
theorem FiberTriv.fibreTrivPhi_comp_fst :
    fibreTrivPhi L σ hb ≫ fstMap _ σ = phiE L (simplexMap σ.1) hb :=
  pullback.lift_fst _ _ _

/-- The homotopy `homY` starts at `Ψ̂ ≫ Φ̂`. -/
theorem FiberTriv.ι₀_homY : SSet.ι₀ ≫ homY L σ hb = fibreTrivPsi L σ hb ≫ fibreTrivPhi L σ hb := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, Category.assoc, fibreTrivPhi_comp_fst, homY_comp_fst, ι₀_homYE]
  · rw [Category.assoc, Category.assoc, fibreTrivPhi_comp_snd, fibreTrivPsi_comp_fst, homY_comp_snd,
      ← Category.assoc, SSet.ι₀_fst, Category.id_comp]

/-- The homotopy `homY` ends at the identity. -/
theorem FiberTriv.ι₁_homY : SSet.ι₁ ≫ homY L σ hb = 𝟙 _ := by
  refine fibre_hom_ext _ σ ?_ ?_
  · rw [Category.assoc, homY_comp_fst, ι₁_homYE, Category.id_comp]
  · rw [Category.assoc, homY_comp_snd, ← Category.assoc, SSet.ι₁_fst, Category.id_comp]

/-! ### Restriction to the boundary -/

section Boundary

/-- The map `∂Yσ ⟶ ∂Δ[d]` induced by the second projection `Yσ ⟶ Δ[d]`. -/
noncomputable def fibreBoundaryToBoundary :
    ((fibreBoundary (singMap p) σ : (fibre
        (singMap p) σ).Subcomplex) : SSet.{u}) ⟶
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBoundary (singMap p) σ).ι ≫ sndMap _ σ)
    (by
      rintro n _ ⟨⟨x, hx⟩, rfl⟩
      exact hx)

/-- The map `∂Yσ ⟶ ∂Δ[d]` followed by the inclusion `∂Δ[d] ⟶ Δ[d]` is the second projection
restricted to `∂Yσ`. -/
theorem fibreBoundaryToBoundary_ι :
    fibreBoundaryToBoundary (p := p) σ ≫ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι =
      (fibreBoundary (singMap p) σ).ι ≫ sndMap _ σ :=
  SSet.Subcomplex.lift_ι _ _

/-- `Φ̂` restricted to the boundaries: `∂Δ[d] ⊗ Sing F ⟶ ∂Yσ`. -/
noncomputable def fibreTrivPhiBoundary :
    ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Sing (fiber p b₀) ⟶
      ((fibreBoundary (singMap p) σ : (fibre
        (singMap p) σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀) ≫
    fibreTrivPhi L σ hb)
    (range_le_preimage (sndMap _ σ) ∂Δ[d] _ (fst _ _) (by
      rw [Category.assoc, fibreTrivPhi_comp_snd, whiskerRight_fst]))

/-- The restriction of `Φ̂ σ` to the boundaries followed by the inclusion `∂Yσ ⟶ Yσ` is
`Φ̂ σ` precomposed with the inclusion `∂Δ[d] ⊗ Sing F ⟶ Δ[d] ⊗ Sing F`. -/
theorem fibreTrivPhiBoundary_ι :
    fibreTrivPhiBoundary L σ hb ≫ (fibreBoundary (singMap p) σ).ι =
      (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀) ≫ fibreTrivPhi L σ hb :=
  SSet.Subcomplex.lift_ι _ _

/-- `Ψ̂` restricted to the boundaries: `∂Yσ ⟶ ∂Δ[d] ⊗ Sing F`. -/
noncomputable def fibreTrivPsiBoundary :
    ((fibreBoundary (singMap p) σ : (fibre
        (singMap p) σ).Subcomplex) : SSet.{u}) ⟶
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Sing (fiber p b₀) :=
  lift (fibreBoundaryToBoundary σ) ((fibreBoundary (singMap p) σ).ι ≫
    psiF L σ hb)

/-- The restriction of `Ψ̂ σ` to the boundaries followed by the inclusion
`∂Δ[d] ⊗ Sing F ⟶ Δ[d] ⊗ Sing F` is the inclusion `∂Yσ ⟶ Yσ` followed by `Ψ̂ σ`. -/
theorem fibreTrivPsiBoundary_ι :
    fibreTrivPsiBoundary L σ hb ≫ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀) =
      (fibreBoundary (singMap p) σ).ι ≫ fibreTrivPsi L σ hb := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, whiskerRight_fst, ← Category.assoc, fibreTrivPsiBoundary, lift_fst,
      fibreBoundaryToBoundary_ι, Category.assoc, fibreTrivPsi_comp_fst]
  · rw [Category.assoc, whiskerRight_snd, fibreTrivPsiBoundary, lift_snd, Category.assoc]
    have h2 : fibreTrivPsi L σ hb ≫ snd _ _ = psiF L σ hb := lift_snd _ _
    rw [h2]

/-- The homotopy `Ψ̂ ∘ Φ̂ ≃ id` restricted to `∂Δ[d] ⊗ Sing F`. -/
noncomputable def FiberTriv.homTBoundary :
    (((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Sing (fiber p b₀)) ⊗
        (Δ[1] : SSet.{u}) ⟶
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⊗ Sing (fiber p b₀) :=
  lift (fst _ _ ≫ fst _ _)
    (((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀)) ▷ (Δ[1] : SSet.{u}) ≫
      homTF L σ hb)

/-- The restriction `homTBoundary` of `homT` to the boundary is compatible with the inclusion. -/
theorem FiberTriv.homTBoundary_ι :
    homTBoundary L σ hb ≫ (∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀) =
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀)) ▷ (Δ[1] : SSet.{u}) ≫
        homT L σ hb := by
  have h1 : homTBoundary L σ hb ≫ fst _ _ = fst _ _ ≫ fst _ _ := lift_fst _ _
  have h2 : homTBoundary L σ hb ≫ snd _ _ =
      ((∂Δ[d] : (Δ[d] : SSet.{u}).Subcomplex).ι ▷ Sing (fiber p b₀)) ▷ (Δ[1] : SSet.{u}) ≫
        homTF L σ hb := lift_snd _ _
  have h3 : homT L σ hb ≫ snd _ _ = homTF L σ hb := lift_snd _ _
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · simp only [Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc, reassoc_of% h1,
      homT_comp_fst L σ hb]
  · simp only [Category.assoc, whiskerRight_snd, h2, h3]

/-- The homotopy `Φ̂ ∘ Ψ̂ ≃ id` restricted to the boundary `∂Yσ`. -/
noncomputable def FiberTriv.homYBoundary :
    ((fibreBoundary (singMap p) σ : (fibre
        (singMap p) σ).Subcomplex) : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶
      ((fibreBoundary (singMap p) σ : (fibre
        (singMap p) σ).Subcomplex) : SSet.{u}) :=
  SSet.Subcomplex.lift ((fibreBoundary (singMap p) σ).ι ▷
      (Δ[1] : SSet.{u}) ≫ homY L σ hb)
    (range_le_preimage (sndMap _ σ) ∂Δ[d] _ (fst _ _ ≫ fibreBoundaryToBoundary σ) (by
      rw [Category.assoc, homY_comp_snd, ← Category.assoc, whiskerRight_fst, Category.assoc,
        Category.assoc, fibreBoundaryToBoundary_ι]))

/-- The restriction `homYBoundary` of `homY` to the boundary is compatible with the inclusion. -/
theorem FiberTriv.homYBoundary_ι :
    homYBoundary L σ hb ≫ (fibreBoundary (singMap p) σ).ι =
      (fibreBoundary (singMap p) σ).ι ▷ (Δ[1] : SSet.{u}) ≫
        homY L σ hb :=
  SSet.Subcomplex.lift_ι _ _

/-- The morphism of pairs `Φ̂ σ : (∂Δ[d] ⊗ Sing F ⊆ Δ[d] ⊗ Sing F) ⟶ (∂Yσ ⊆ Yσ)`. -/
noncomputable def fibreTrivPhiPair :
    kunnethPair d (Sing (fiber p b₀)) ⟶ cellPair (singMap p) σ :=
  SSetPair.homMk (fibreTrivPhiBoundary L σ hb) (fibreTrivPhi L σ hb)
    (fibreTrivPhiBoundary_ι L σ hb)

/-- The morphism of pairs `Ψ̂ σ : (∂Yσ ⊆ Yσ) ⟶ (∂Δ[d] ⊗ Sing F ⊆ Δ[d] ⊗ Sing F)`. -/
noncomputable def fibreTrivPsiPair :
    cellPair (singMap p) σ ⟶ kunnethPair d (Sing (fiber p b₀)) :=
  SSetPair.homMk (fibreTrivPsiBoundary L σ hb) (fibreTrivPsi L σ hb)
    (fibreTrivPsiBoundary_ι L σ hb)

/-- The left component of the morphism of pairs `Φ̂ σ` is the restriction of `Φ̂ σ` to the
boundaries. -/
@[simp] theorem fibreTrivPhiPair_left :
    (fibreTrivPhiPair L σ hb).left = fibreTrivPhiBoundary L σ hb :=
  rfl

/-- The right component of the morphism of pairs `Φ̂ σ` is `Φ̂ σ`. -/
@[simp] theorem fibreTrivPhiPair_right : (fibreTrivPhiPair L σ hb).right = fibreTrivPhi L σ hb :=
  rfl

/-- The left component of the morphism of pairs `Ψ̂ σ` is the restriction of `Ψ̂ σ` to the
boundaries. -/
@[simp] theorem fibreTrivPsiPair_left :
    (fibreTrivPsiPair L σ hb).left = fibreTrivPsiBoundary L σ hb :=
  rfl

/-- The right component of the morphism of pairs `Ψ̂ σ` is `Ψ̂ σ`. -/
@[simp] theorem fibreTrivPsiPair_right : (fibreTrivPsiPair L σ hb).right = fibreTrivPsi L σ hb :=
  rfl

end Boundary

end Homotopies

section HomologyIso

variable {C : Type*} [Category* C] [Abelian C] [HasCoproducts.{u} C] (R : C)
  {E B : Type u} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}
  (L : LiftingFunction p) {d : ℕ} {b₀ : B} (σ : ((Sing B)).nonDegenerate d)
  (hb : simplexMap σ.1 (vertex0 d) = b₀)

/-- The right component of the composite of the morphisms of pairs `Ψ̂ σ` and `Φ̂ σ`. -/
theorem fibreTrivPsiPair_comp_fibreTrivPhiPair_right :
    (fibreTrivPsiPair L σ hb ≫ fibreTrivPhiPair L σ hb).right =
      fibreTrivPsi L σ hb ≫ fibreTrivPhi L σ hb := rfl

/-- The right component of the composite of the morphisms of pairs `Φ̂ σ` and `Ψ̂ σ`. -/
theorem fibreTrivPhiPair_comp_fibreTrivPsiPair_right :
    (fibreTrivPhiPair L σ hb ≫ fibreTrivPsiPair L σ hb).right =
      fibreTrivPhi L σ hb ≫ fibreTrivPsi L σ hb := rfl

/-- `Ψ̂ σ` followed by `Φ̂ σ` induces the identity on relative homology (homotopy invariance of
relative homology). -/
theorem homologyMap_fibreTrivPsiPair_comp (n : ℕ) :
    SSetPair.homologyMap (fibreTrivPsiPair L σ hb) R n ≫
      SSetPair.homologyMap (fibreTrivPhiPair L σ hb) R n = 𝟙 _ := by
  have h₀ : SSet.ι₀ ≫ homY L σ hb = (fibreTrivPsiPair L σ hb ≫ fibreTrivPhiPair L σ hb).right :=
    ι₀_homY L σ hb
  have h₁ : SSet.ι₁ ≫ homY L σ hb =
      ((𝟙 _ : cellPair (singMap p) σ ⟶ cellPair (singMap p) σ)).right := ι₁_homY L σ hb
  rw [← SSetPair.homologyMap_comp,
    homologyMap_pair_eq_of_homotopy (φ := fibreTrivPsiPair L σ hb ≫ fibreTrivPhiPair L σ hb)
      (ψ := 𝟙 (cellPair (singMap p) σ)) R (homY L σ hb)
      (homYBoundary L σ hb)
      h₀ h₁ (homYBoundary_ι L σ hb).symm n,
    SSetPair.homologyMap_id]

/-- `Φ̂ σ` followed by `Ψ̂ σ` induces the identity on relative homology (homotopy invariance of
relative homology). -/
theorem homologyMap_fibreTrivPhiPair_comp (n : ℕ) :
    SSetPair.homologyMap (fibreTrivPhiPair L σ hb) R n ≫
      SSetPair.homologyMap (fibreTrivPsiPair L σ hb) R n = 𝟙 _ := by
  have h₀ : SSet.ι₀ ≫ homT L σ hb = (fibreTrivPhiPair L σ hb ≫ fibreTrivPsiPair L σ hb).right :=
    ι₀_homT L σ hb
  have h₁ : SSet.ι₁ ≫ homT L σ hb =
      ((𝟙 _ : kunnethPair d (Sing (fiber p b₀)) ⟶ kunnethPair d (Sing (fiber p b₀)))).right :=
    ι₁_homT L σ hb
  rw [← SSetPair.homologyMap_comp,
    homologyMap_pair_eq_of_homotopy (φ := fibreTrivPhiPair L σ hb ≫ fibreTrivPsiPair L σ hb)
      (ψ := 𝟙 (kunnethPair d (Sing (fiber p b₀)))) R (homT L σ hb)
      (homTBoundary L σ hb)
      h₀ h₁ (homTBoundary_ι L σ hb).symm n,
    SSetPair.homologyMap_id]

/-- The isomorphism of relative homology `H_n(Yσ, ∂Yσ) ≅ H_n(Δ[d] ⊗ Sing F, ∂Δ[d] ⊗ Sing F)`,
induced by the morphism of pairs `Ψ̂ σ`, with inverse induced by `Φ̂ σ`. -/
noncomputable def cellPairIsoKunneth (n : ℕ) :
    (cellPair (singMap p) σ).homology R n ≅
      (kunnethPair d (Sing (fiber p b₀))).homology R n where
  hom := SSetPair.homologyMap (fibreTrivPsiPair L σ hb) R n
  inv := SSetPair.homologyMap (fibreTrivPhiPair L σ hb) R n
  hom_inv_id := homologyMap_fibreTrivPsiPair_comp R L σ hb n
  inv_hom_id := homologyMap_fibreTrivPhiPair_comp R L σ hb n

/-- The isomorphism `H_{m+d}(Yσ, ∂Yσ) ≅ H_m(Sing F)`: the composite of `cellPairIsoKunneth` with
the Künneth isomorphism `kunnethIso`. -/
noncomputable def cellHomologyIso (m : ℕ) :
    (cellPair (singMap p) σ).homology R (m + d) ≅
      (Sing (fiber p b₀)).homology R m :=
  cellPairIsoKunneth R L σ hb (m + d) ≪≫ kunnethIso R d m (Sing (fiber p b₀))

end HomologyIso

end StableAdams.EtaleHomotopyType.OddSphere.Serre
