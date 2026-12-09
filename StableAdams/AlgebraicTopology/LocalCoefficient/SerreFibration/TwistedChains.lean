module

public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import TauCeti.AlgebraicTopology.Singular.Twisted.Basic
public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.TwistedChains
import all Mathlib.Basic.Real.Basic
import all Mathlib.Geometry.Convex.ConvexSpace.Topology
import all TauCeti.AlgebraicTopology.Singular.Twisted.Basic
import all TauCeti.AlgebraicTopology.TopologicalSimplex
import all Mathlib.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficients of the twisted chains of `Sing p` versus the Tau Ceti coefficients

For `p : E ⟶ B` with
`Sing p` a Kan fibration (e.g. a Serre fibration), let `L = monodromySystem R n p` be the
path-monodromy local system `x ↦ H_n(Sing p⁻¹ x; R)`. Then:

* the coefficient of a singular simplex `τ` of `B` in the Tau Ceti model, `L(τ(0))`, is identified
  with the coefficient `H_n((Sing p)⁻¹(τ(0)))` of the simplicial model (`coefIso`);
* under these identifications the Tau Ceti face transports `L(σ(0) → (δᵢσ)(0))` are the face
  coefficients of the simplicial model (`map_vertexTransport_coefIso`): for `i > 0` both are the
  identifications of equal fibres, and for `i = 0` both are the transport along the first edge of
  `σ`, by the identification of the path monodromy with the edge transport.

The simplicial model is that of
`StableAdams.ArithmeticFractureSquare.SimplicialModel.twistedChains R n (Sing p)`; both sides are
built on Mathlib's singular functor `TopCat.toSSet`.
-/

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SimplicialObject

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSingularTransport

open SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
open TauCeti TauCeti.LocalCoefficientSystem

variable {B : TopCat.{u}}

/-- The point of the initial vertex of a singular simplex. -/
lemma toSSetObj₀Equiv_vertex0 {k : ℕ} (τ : (TopCat.toSSet.obj B) _⦋k⦌) :
    TopCat.toSSetObj₀Equiv (vertex0 τ) = (initialVertex τ).as := by
  exact (congrArg FundamentalGroupoid.as
    ((initialVertex_eq_initialVertex_map (SSet.stdSimplex.objEquiv (v0.{u} k)).op τ rfl).trans
      (initialVertex_zero (vertex0 τ)))).symm

lemma vtx_initialVertex {k : ℕ} (τ : (TopCat.toSSet.obj B) _⦋k⦌) :
    vtx (initialVertex τ).as = vertex0 τ := by
  rw [← toSSetObj₀Equiv_vertex0]
  exact Equiv.symm_apply_apply _ _

/-! ### The edge path of the topological `1`-simplex -/

/-- The path `t ↦ (1 - t, t)` in the topological `1`-simplex, from its initial vertex to the
initial vertex of its zeroth face. -/
def edgePath : Path (SimplexCategory.toTopInitialVertex.{u} ⦋1⦌)
    (SimplexCategory.toTop.{u}.map (SimplexCategory.δ 0)
      (SimplexCategory.toTopInitialVertex ⦋0⦌)) where
  toFun t := ULift.up (Convexity.StdSimplex.homeomorphI.symm t)
  continuous_toFun := continuous_uliftUp.comp Convexity.StdSimplex.homeomorphI.symm.continuous
  source' := by
    refine ULift.ext ?_
    rw [SimplexCategory.toTopInitialVertex_down]
    exact Convexity.StdSimplex.homeomorphI_symm_zero
  target' := by
    refine ULift.ext ?_
    rw [SimplexCategory.toTop_map_toTopInitialVertex_down]
    exact Convexity.StdSimplex.homeomorphI_symm_one

/-- Running a singular edge along the edge path returns the edge itself. -/
lemma pathSimplex_edgePath (e : (TopCat.toSSet.obj B) _⦋1⦌) :
    pathSimplex (edgePath.map (TauCeti.TopCat.simplexMap e).continuous).toContinuousMap = e := by
  apply toSSet_ext
  intro z
  rw [toSSetObjEquiv_pathSimplex]
  have : Convexity.StdSimplex.homeomorphI.symm (edgeCoord z) =
      (Convexity.StdSimplex.toStdSimplexSet _).symm z := by
    rw [Homeomorph.symm_apply_eq]
    rfl
  change TauCeti.TopCat.simplexMap e (ULift.up _) = _
  rw [this]
  rfl

/-! ### The coefficient identification -/

variable (R : Type u) [CommRing R] (n : ℕ) {E : TopCat.{u}} (p : E ⟶ B)

/-- Moving the fibre identification along an equality of points. -/
lemma fibreNH_eqToHom {x x' : B} (h : x = x')
    (e : NH R n (TopCat.toSSet.obj (fiberTop p x)) = NH R n (TopCat.toSSet.obj (fiberTop p x')))
    {w w' : (TopCat.toSSet.obj B) _⦋0⦌} (hw : vtx x = w) (hw' : vtx x' = w') :
    eqToHom e ≫ (fibreNH R n p x').hom ≫ (fibreCongr R n (TopCat.toSSet.map p) hw').hom =
      (fibreNH R n p x).hom ≫ (fibreCongr R n (TopCat.toSSet.map p) hw).hom ≫
        (fibreCongr R n (TopCat.toSSet.map p) (hw.symm.trans ((congrArg vtx h).trans hw'))).hom := by
  subst h
  subst hw
  simp

variable [Fibration (TopCat.toSSet.map p)]

/-- Moving a fibre identification through an edge transport. -/
lemma fibreCongr_edgeTransport' {X Y : SSet.{u}} (q : X ⟶ Y) [Fibration q] (e : Y _⦋1⦌)
    {y₀ y₁ y₀' y₁' : Y _⦋0⦌} (h₀ : Y.δ 1 e = y₀) (h₁ : Y.δ 0 e = y₁) (h₀' : Y.δ 1 e = y₀')
    (h₁' : Y.δ 0 e = y₁') (a : y₀ = y₀') (b : y₁ = y₁') :
    (fibreCongr R n q a).hom ≫ (edgeTransport' R n q e y₀' y₁' h₀' h₁').hom =
      (edgeTransport' R n q e y₀ y₁ h₀ h₁).hom ≫ (fibreCongr R n q b).hom := by
  subst a b
  simp

/-- **The coefficient identification** `L(τ(0)) ≅ H_n((Sing p)⁻¹(τ(0)))` for the monodromy
system `L` of `p`. -/
def coefIso {k : ℕ} (τ : (TopCat.toSSet.obj B) _⦋k⦌) :
    (monodromySystem R n p).obj (initialVertex τ) ≅ Coef R n (TopCat.toSSet.map p) τ :=
  fibreNH R n p (initialVertex τ).as ≪≫ fibreCongr R n (TopCat.toSSet.map p) (vtx_initialVertex τ)

/-- **Faces `i > 0`**: the Tau Ceti transport and the simplicial face coefficient agree. -/
lemma map_vertexTransport_coefIso_succ {k : ℕ} (σ : (TopCat.toSSet.obj B) _⦋k + 1⦌)
    (j : Fin (k + 1)) :
    (monodromySystem R n p).map (vertexTransport (SimplexCategory.δ j.succ).op σ) ≫
        (coefIso R n p ((TopCat.toSSet.obj B).map (SimplexCategory.δ j.succ).op σ)).hom =
      (coefIso R n p σ).hom ≫ (faceCoef R n (TopCat.toSSet.map p) σ j.succ).hom := by
  rw [vertexTransport_eq_eqToHom (SimplexCategory.δ j.succ).op σ
    (SimplexCategory.δ_toOrderHom_zero (Fin.succ_ne_zero j)), eqToHom_map, faceCoef_succ]
  have hx := congrArg FundamentalGroupoid.as
    (initialVertex_eq_initialVertex_map (SimplexCategory.δ j.succ).op σ
      (SimplexCategory.δ_toOrderHom_zero (Fin.succ_ne_zero j)))
  refine (fibreNH_eqToHom R n p hx _ (vtx_initialVertex σ) _).trans ?_
  rw [fibreCongr_trans]
  show _ = ((fibreNH R n p (initialVertex σ).as).hom ≫
    (fibreCongr R n (TopCat.toSSet.map p) (vtx_initialVertex σ)).hom) ≫
      (fibreCongr R n (TopCat.toSSet.map p) (vertex0_δ_succ σ j)).hom
  rw [Category.assoc, fibreCongr_trans]
  rfl

/-- The bookkeeping for the zeroth face: a monodromy conjugated by equalities of points. -/
lemma monodromy_conj_eqToHom {a x₀ y₀ b : B} (ha : a = x₀) (hb : y₀ = b) (γ : Path x₀ y₀)
    (e₁ : NH R n (TopCat.toSSet.obj (fiberTop p a)) = NH R n (TopCat.toSSet.obj (fiberTop p x₀)))
    (e₂ : NH R n (TopCat.toSSet.obj (fiberTop p y₀)) = NH R n (TopCat.toSSet.obj (fiberTop p b)))
    {w₀ w₁ : (TopCat.toSSet.obj B) _⦋0⦌} (hw₀ : vtx a = w₀) (hw₁ : vtx b = w₁)
    (T : NH R n (fibre (TopCat.toSSet.map p) w₀ : SSet.{u}) ⟶
      NH R n (fibre (TopCat.toSSet.map p) w₁ : SSet.{u}))
    (hT : (fibreCongr R n (TopCat.toSSet.map p) (ha ▸ hw₀ : vtx x₀ = w₀)).hom ≫ T =
      (edgeTransport' R n (TopCat.toSSet.map p) (pathSimplex γ.toContinuousMap) (vtx x₀) (vtx y₀)
        (δ_one_pathSimplex_eq γ.source) (δ_zero_pathSimplex_eq γ.target)).hom ≫
        (fibreCongr R n (TopCat.toSSet.map p) (hb ▸ hw₁ : vtx y₀ = w₁)).hom) :
    eqToHom e₁ ≫ (monodromy R n p γ).hom ≫ eqToHom e₂ ≫ (fibreNH R n p b).hom ≫
        (fibreCongr R n (TopCat.toSSet.map p) hw₁).hom =
      (fibreNH R n p a).hom ≫ (fibreCongr R n (TopCat.toSSet.map p) hw₀).hom ≫ T := by
  subst ha hb
  simp only [eqToHom_refl, Category.id_comp]
  rw [← Category.assoc, monodromy_hom_eq_edgeTransport, Category.assoc, hT]

set_option maxHeartbeats 1600000 in
/-- **Face `0`**: the Tau Ceti transport along the first edge is the simplicial edge transport. -/
lemma map_vertexTransport_coefIso_zero {k : ℕ} (σ : (TopCat.toSSet.obj B) _⦋k + 1⦌) :
    (monodromySystem R n p).map (vertexTransport (SimplexCategory.δ 0).op σ) ≫
        (coefIso R n p ((TopCat.toSSet.obj B).map (SimplexCategory.δ 0).op σ)).hom =
      (coefIso R n p σ).hom ≫ (faceCoef R n (TopCat.toSSet.map p) σ 0).hom := by
  set e := (TopCat.toSSet.obj B).map (SimplexCategory.mkOfLe (n := k + 1) 0 1 (by simp)).op σ
    with he
  have h₁ : initialVertex σ = (⟨TauCeti.TopCat.simplexMap e
      (SimplexCategory.toTopInitialVertex ⦋1⦌)⟩ : FundamentalGroupoid B) :=
    congrArg (fun t => (⟨TauCeti.TopCat.simplexMap σ t⟩ : FundamentalGroupoid B))
      (SimplexCategory.toTop_map_mkOfLe_toTopInitialVertex k).symm
  have h₂ : (⟨TauCeti.TopCat.simplexMap e (SimplexCategory.toTop.map (SimplexCategory.δ 0)
      (SimplexCategory.toTopInitialVertex ⦋0⦌))⟩ : FundamentalGroupoid B) =
      initialVertex ((TopCat.toSSet.obj B).map (SimplexCategory.δ 0).op σ) :=
    congrArg (fun t => (⟨TauCeti.TopCat.simplexMap σ t⟩ : FundamentalGroupoid B))
      (SimplexCategory.toTop_map_mkOfLe_toTop_map_δ_zero k)
  have hv := (conj_eqToHom_iff_heq' _ _ h₁ h₂).2 (vertexTransport_δ_zero_heq σ)
  rw [hv, Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map,
    pathTransport_eq_mk e edgePath]
  have hpe : pathSimplex (edgePath.map (TauCeti.TopCat.simplexMap e).continuous).toContinuousMap =
      edge01 σ := pathSimplex_edgePath e
  have key := monodromy_conj_eqToHom R n p (congrArg FundamentalGroupoid.as h₁)
    (congrArg FundamentalGroupoid.as h₂) (edgePath.map (TauCeti.TopCat.simplexMap e).continuous)
    (congrArg (monodromySystem R n p).obj h₁) (congrArg (monodromySystem R n p).obj h₂)
    (vtx_initialVertex σ) (vtx_initialVertex _) (faceCoef R n (TopCat.toSSet.map p) σ 0).hom (by
      rw [faceCoef_zero]
      rw [edgeTransport'_congr_edge R n (TopCat.toSSet.map p) hpe _ _ _ _
        (by rw [← hpe]; exact δ_one_pathSimplex_eq (Path.source _))
        (by rw [← hpe]; exact δ_zero_pathSimplex_eq (Path.target _))]
      exact fibreCongr_edgeTransport' R n _ _ _ _ _ _ _ _)
  simp only [Category.assoc]
  exact key

/-- **The face coefficients agree**: under the coefficient identifications, the Tau Ceti
transport `L(σ(0) → (δᵢ σ)(0))` is the simplicial face coefficient `cᵢ`. -/
lemma map_vertexTransport_coefIso {k : ℕ} (σ : (TopCat.toSSet.obj B) _⦋k + 1⦌)
    (i : Fin (k + 2)) :
    (monodromySystem R n p).map (vertexTransport (SimplexCategory.δ i).op σ) ≫
        (coefIso R n p ((TopCat.toSSet.obj B).map (SimplexCategory.δ i).op σ)).hom =
      (coefIso R n p σ).hom ≫ (faceCoef R n (TopCat.toSSet.map p) σ i).hom := by
  cases i using Fin.cases with
  | zero => exact map_vertexTransport_coefIso_zero R n p σ
  | succ j => exact map_vertexTransport_coefIso_succ R n p σ j

end StableAdams.ArithmeticFractureSquare.SerreSingularTransport
