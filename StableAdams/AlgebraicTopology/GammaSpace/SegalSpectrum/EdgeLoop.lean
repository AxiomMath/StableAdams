module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopGenerators
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.BasepointSimplex
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopRelations
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Positive.ZeroSpaceComponents
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edge loops of `∇(B)₁ = diag B(S¹)`

For a Γ-space `B` (any universe), the simplicial set `X = ∇(B)₁` (the diagonal of
`(k, q) ↦ B(S¹ₖ)_q`) has a single vertex (`x1_unique`), so the edge-loop machinery of
`EdgeGen`/`EdgeRel` applies. We prove:

* `edgeLoop_eq_deg`: every edge loop `[e]`, `e ∈ B(S¹₁)₁`, equals the edge loop of the
  `q`-degenerate edge `s₀ d₁ e` (the `2`-simplex `B(i)(s₀ e)`, `i : S¹₁ → S¹₂` the first
  inclusion, has faces `e`, the basepoint edge and `s₀ d₁ e`);
* `deg_eq_structEdge`: every `q`-degenerate edge `s₀ w` is the structure-map edge
  `σ(ι ∧ s₀ v)` of a vertex `v` of `∇(B)₀ = B(𝟏)`;
* `realLoop_eq`: the loop `t ↦ α₀(v)(t)` of the realized adjoint structure map is the edge path of
  `σ(ι ∧ s₀ v)`.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.NablaEdge

open SSet RealizationPiZero PtSSet StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath GammaSpace Spectrum

variable (B : GammaSpace.{u})

/-- `∇(B)₁` as a simplicial set. -/
abbrev X1 : SSet.{u} := toSSet.obj ((nablaFunctor.obj B).E 1)

/-- Its basepoint vertex. -/
abbrev x1 : (X1 B) _⦋0⦌ := OmegaSpectrumReplacement.pt0 ((nablaFunctor.obj B).E 1)

/-- **`∇(B)₁` has a single vertex.** -/
lemma x1_unique (v : (X1 B) _⦋0⦌) : v = x1 B :=
  @Subsingleton.elim _ (B.property (op ⦋0⦌)) v _

/-- The `q`-direction pointed simplicial set `B(S¹ₙ)`. -/
abbrev Yq (n : ℕ) : PtSSet.{u} := B.obj.obj ((sphere 1).obj (op ⦋n⦌))

lemma X1_map {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (y : (X1 B).obj K) :
    (X1 B).map θ y = ((B.obj.obj ((sphere 1).obj L)).map θ).toFun
      (B.act ((sphere 1).map θ) K y) := rfl

/-! ### The `2`-simplex `B(i)(s₀ e)` -/

/-- The first inclusion `S¹₁ → S¹₂`. -/
def incl : (sphere 1).obj (op ⦋1⦌) ⟶ (sphere 1).obj (op ⦋2⦌) :=
  ⟨fun j => if (j : ℕ) = 0 then 0 else 1, rfl⟩

lemma incl_d0 : incl ≫ (sphere 1).map (SimplexCategory.δ 0).op = FinPt.zeroHom _ _ :=
  FinPt.hom_ext fun j => by fin_cases j <;> decide

lemma incl_d1 : incl ≫ (sphere 1).map (SimplexCategory.δ 1).op = 𝟙 _ :=
  FinPt.hom_ext fun j => by fin_cases j <;> decide

lemma incl_d2 : incl ≫ (sphere 1).map (SimplexCategory.δ 2).op = 𝟙 _ :=
  FinPt.hom_ext fun j => by fin_cases j <;> decide

/-- The `2`-simplex `B(i)(s₀ e)` of `∇(B)₁`. -/
def tri (e : (X1 B) _⦋1⦌) : (X1 B) _⦋2⦌ :=
  B.act incl (op ⦋2⦌) (((Yq B 1).map (SimplexCategory.σ 0).op).toFun e)

/-- The `q`-degenerate edge `s₀ w` on a vertex `w ∈ B(S¹₁)₀`. -/
def deg (w : ((Yq B 1).obj (op ⦋0⦌))) : (X1 B) _⦋1⦌ :=
  ((Yq B 1).map (SimplexCategory.σ 0).op).toFun w

/-- The `q`-source vertex `d₁ e ∈ B(S¹₁)₀` of an edge. -/
def src (e : (X1 B) _⦋1⦌) : (Yq B 1).obj (op ⦋0⦌) :=
  ((Yq B 1).map (SimplexCategory.δ 1).op).toFun e

lemma tri_d0 (e : (X1 B) _⦋1⦌) :
    (X1 B).δ 0 (tri B e) = (((nablaFunctor.obj B).E 1).obj (op ⦋1⦌)).point := by
  change ((Yq B 1).map (SimplexCategory.δ 0).op).toFun
    (B.act ((sphere 1).map (SimplexCategory.δ 0).op) _ (B.act incl _ _)) = _
  rw [← B.act_comp, incl_d0, B.act_zeroHom]
  exact ((Yq B 1).map _).map_point

lemma tri_d1 (e : (X1 B) _⦋1⦌) : (X1 B).δ 1 (tri B e) = e := by
  change ((Yq B 1).map (SimplexCategory.δ 1).op).toFun
    (B.act ((sphere 1).map (SimplexCategory.δ 1).op) _ (B.act incl _ _)) = _
  rw [← B.act_comp, incl_d1, B.act_id]
  have h1 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 _ :=
    SimplexCategory.δ_comp_σ_succ
  have h : (Yq B 1).map (SimplexCategory.σ (0 : Fin 2)).op ≫
      (Yq B 1).map (SimplexCategory.δ (1 : Fin 3)).op = 𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, h1, op_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun φ : (Yq B 1).obj (op ⦋1⦌) ⟶ (Yq B 1).obj (op ⦋1⦌) => φ.toFun e) h

lemma tri_d2 (e : (X1 B) _⦋1⦌) : (X1 B).δ 2 (tri B e) = deg B (src B e) := by
  change ((Yq B 1).map (SimplexCategory.δ 2).op).toFun
    (B.act ((sphere 1).map (SimplexCategory.δ 2).op) _ (B.act incl _ _)) = _
  rw [← B.act_comp, incl_d2, B.act_id]
  have h1 : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (1 : Fin 2) := by
    ext k
    fin_cases k <;> rfl
  have h : (Yq B 1).map (SimplexCategory.σ (0 : Fin 2)).op ≫
      (Yq B 1).map (SimplexCategory.δ (2 : Fin 3)).op =
      (Yq B 1).map (SimplexCategory.δ (1 : Fin 2)).op ≫
        (Yq B 1).map (SimplexCategory.σ (0 : Fin 1)).op := by
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp, h1]
  exact congrArg (fun φ : (Yq B 1).obj (op ⦋1⦌) ⟶ (Yq B 1).obj (op ⦋1⦌) => φ.toFun e) h

/-- The basepoint edge has trivial edge loop. -/
lemma edgeLoop_point :
    edgeLoop (x1_unique B) (((nablaFunctor.obj B).E 1).obj (op ⦋1⦌)).point = 1 :=
  edgeLoop_eq_one_of_const (x1_unique B) _ fun z =>
    (Wedge.simplex_point z).trans (vertex_pt0 _).symm

/-- **Every edge loop of `∇(B)₁` is the edge loop of a `q`-degenerate edge.** -/
theorem edgeLoop_eq_deg (e : (X1 B) _⦋1⦌) :
    edgeLoop (x1_unique B) e = edgeLoop (x1_unique B) (deg B (src B e)) := by
  have h := edgeLoop_face (x1_unique B) (tri B e)
  rw [tri_d0, tri_d1, tri_d2, edgeLoop_point, one_mul] at h
  exact h

/-! ### Structure-map edges -/

/-- The nondegenerate `1`-simplex `ι` of `Δ[1]`. -/
abbrev iota : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The degenerate edge `s₀ v` of a vertex of `∇(B)₀`. -/
abbrev deg0 (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) :
    (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋1⦌ :=
  (toSSet.obj ((nablaFunctor.obj B).E 0)).map (SimplexCategory.σ 0).op v

/-- **The structure-map edge** `σ(ι ∧ s₀ v)` of a vertex `v` of `∇(B)₀`. -/
def structEdge (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) : (X1 B) _⦋1⦌ :=
  (nablaFunctor.obj B).structApp 0 (op ⦋1⦌) (deg0 B v, iota)

/-- The map `𝟏 → S¹₁`, `1 ↦ ι ∧ 1`. -/
abbrev jmap : (sphere 0).obj (op ⦋1⦌) ⟶ (sphere 1).obj (op ⦋1⦌) :=
  FinPt.smashLeft (circle.obj (op ⦋1⦌)) 1 ((sphere 0).obj (op ⦋1⦌))

/-- Its inverse. -/
def rmap : (sphere 1).obj (op ⦋1⦌) ⟶ (sphere 0).obj (op ⦋0⦌) := ⟨fun j => j, rfl⟩

lemma rmap_jmap : rmap ≫ jmap = 𝟙 _ :=
  FinPt.hom_ext fun j => by fin_cases j <;> decide

lemma quot_iota : (CircleQuotient.quot.{u}.app (op ⦋1⦌) iota).down = 1 := by
  change Circle.act (SSet.stdSimplex.objEquiv (iota : (Δ[1] : SSet.{u}) _⦋1⦌)).toOrderHom 1 = 1
  rw [Equiv.apply_symm_apply, SimplexCategory.id_toOrderHom]
  exact Circle.act_id 1

lemma structEdge_eq (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) :
    structEdge B v = deg B (B.act jmap (op ⦋0⦌) v) := by
  have hv : deg0 B v = ((B.obj.obj (FinPt.of 1)).map (SimplexCategory.σ 0).op).toFun v := by
    change ((B.obj.obj (FinPt.of 1)).map (SimplexCategory.σ 0).op).toFun
      (B.act (𝟙 _) _ v) = _
    exact congrArg (((B.obj.obj (FinPt.of 1)).map (SimplexCategory.σ 0).op).toFun) (B.act_id _ _)
  change B.act (FinPt.smashLeft (circle.obj (op ⦋1⦌))
    (CircleQuotient.quot.{u}.app (op ⦋1⦌) iota).down ((sphere 0).obj (op ⦋1⦌))) _
      (deg0 B v) = _
  rw [quot_iota, hv]
  exact B.act_naturality jmap (SimplexCategory.σ 0).op v

/-- **Every `q`-degenerate edge is a structure-map edge.** -/
theorem deg_eq_structEdge (w : (Yq B 1).obj (op ⦋0⦌)) :
    deg B w = structEdge B (B.act rmap (op ⦋0⦌) w) := by
  refine Eq.trans ?_ (structEdge_eq B _).symm
  unfold deg
  refine congrArg ((Yq B 1).map (SimplexCategory.σ 0).op).toFun ?_
  exact ((B.act_id _ w).symm.trans (by rw [← rmap_jmap])).trans (B.act_comp rmap jmap _ w)

/-! ### The realized adjoint structure map on a vertex -/

lemma symm_interval (t : I) :
    stdSimplexHomeomorphUnitInterval.symm t = SingularMul.seg t := by
  rw [Homeomorph.symm_apply_eq]
  rfl

lemma simplex_deg0 (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌)
    (z : stdSimplex ℝ (Fin 2)) : simplex (deg0 B v) z = vertex v := by
  rw [RealizationPiZero.simplex_map]
  have h := vertex_map v (𝟙 ⦋0⦌)
  rw [op_id, Functor.map_id_apply] at h
  rw [h]
  exact congrArg (simplex v) (Subsingleton.elim _ _)

lemma simplex_iota (z : stdSimplex ℝ (Fin 2)) :
    simplex (iota : (Δ[1] : SSet.{u}) _⦋1⦌) z = RealizationPiZero.stdSimplexHomeo 1 z := by
  rw [simplex_stdSimplex, Equiv.apply_symm_apply, SimplexCategory.id_toOrderHom]
  exact congrArg _ (stdSimplex.map_id_apply z)

/-- **The loop of the realized adjoint at a vertex is the edge path of the structure edge.** -/
theorem realLoop_eq (v : (toSSet.obj ((nablaFunctor.obj B).E 0)) _⦋0⦌) (t : I) :
    (nablaFunctor.obj B).realLoop 0 (vertex v) t = simplex (structEdge B v) (SingularMul.seg t) := by
  change SSet.toTop.map ((nablaFunctor.obj B).structSimplicial 0)
    ((ProdSimplex.coordEquiv _ _).symm (vertex v, intervalHomeo t)) = _
  have hc : (ProdSimplex.coordEquiv _ _).symm (vertex v, intervalHomeo t) =
      simplex (K := toSSet.obj ((nablaFunctor.obj B).E 0) ⊗ (Δ[1] : SSet.{u}))
        ((deg0 B v, iota) : (toSSet.obj ((nablaFunctor.obj B).E 0) ⊗ (Δ[1] : SSet.{u})) _⦋1⦌)
        (SingularMul.seg t) := by
    rw [Equiv.symm_apply_eq, ProdSimplex.coordEquiv_apply]
    refine Eq.trans ?_ (ProdSimplex.coord_simplex _ _ _ _).symm
    change _ = (simplex (deg0 B v) _, simplex iota _)
    rw [simplex_deg0, simplex_iota, intervalHomeo, Homeomorph.trans_apply, symm_interval]
  rw [hc]
  exact simplex_naturality _ _ _

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.NablaEdge
