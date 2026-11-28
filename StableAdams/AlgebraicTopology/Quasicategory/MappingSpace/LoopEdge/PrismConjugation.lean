module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.FundamentalGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prism conjugation of positive edge loops

For any simplicial set `Y`:

* `ePath_face₂`, `ePath_face₀`, `ePath_face₁`: the realized edge path of a face of a `2`-simplex
  is the corresponding edge path of the realized `2`-simplex (as functions);
* `edgePath e h₀ h₁`: the positive edge path of a `1`-simplex `e` between literal realized vertices;
* **`edgeLoop_conj_of_prism`**: two `2`-simplices `τ₁, τ₂` with `d₂τ₁ = l₀` (a loop at `y₀`),
  `d₀τ₁ = e = d₂τ₂` (an edge `y₀ → y₁`), `d₀τ₂ = l₁` (a loop at `y₁`) and a common long edge
  `d₁τ₁ = d₁τ₂` give `edgeLoop y₁ l₁ = fundamentalGroupMulEquivOfPath (edgePath e) (edgeLoop y₀ l₀)`,
  i.e. `[l₁] = [e]⁻¹ ≫ [l₀] ≫ [e]`: positive loops are conjugated by the positive edge path.
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.SingularCube
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

variable {Y : SSet.{u}}

lemma ePath_map_fun {m : ℕ} (s : Y _⦋m⦌) (f : ⦋1⦌ ⟶ ⦋m⦌) :
    ⇑(ePath (simplex (Y.map f.op s)) 0 1) = ⇑(ePath (simplex s) (f.toOrderHom 0) (f.toOrderHom 1)) := by
  funext t
  rw [ePath_apply, ePath_apply, ComponentMonoidGroupCompletion.EdgePath.simplex_map]
  exact congrArg (simplex s) (map_segP f.toOrderHom 0 1 t)

lemma ePath_face₂ (τ : Y _⦋2⦌) : ⇑(ePath (simplex (Y.δ 2 τ)) 0 1) = ⇑(ePath (simplex τ) 0 1) :=
  ePath_map_fun τ (SimplexCategory.δ 2)

lemma ePath_face₀ (τ : Y _⦋2⦌) : ⇑(ePath (simplex (Y.δ 0 τ)) 0 1) = ⇑(ePath (simplex τ) 1 2) :=
  ePath_map_fun τ (SimplexCategory.δ 0)

lemma ePath_face₁ (τ : Y _⦋2⦌) : ⇑(ePath (simplex (Y.δ 1 τ)) 0 1) = ⇑(ePath (simplex τ) 0 2) :=
  ePath_map_fun τ (SimplexCategory.δ 1)

lemma vtx_face (τ : Y _⦋2⦌) (k : Fin 3) (i : Fin 2) :
    simplex (Y.δ k τ) (vtx i) = simplex τ (vtx ((SimplexCategory.δ k).toOrderHom i)) := by
  change simplex (Y.map (SimplexCategory.δ k).op τ) (vtx i) = _
  rw [ComponentMonoidGroupCompletion.EdgePath.simplex_map]
  change simplex τ (stdSimplex.map (SimplexCategory.δ k).toOrderHom (vtx i)) = _
  rw [stdSimplex.map_vertex]

lemma homotopic_cast {T : Type*} [TopologicalSpace T] {a b a' b' : T} {p q : Path a b}
    (h : p.Homotopic q) (ha : a' = a) (hb : b' = b) : (p.cast ha hb).Homotopic (q.cast ha hb) := by
  subst ha hb
  exact h

lemma cast_trans {T : Type*} [TopologicalSpace T] {a b c a' b' c' : T} (p : Path a b) (q : Path b c)
    (ha : a' = a) (hb : b' = b) (hc : c' = c) :
    (p.trans q).cast ha hc = (p.cast ha hb).trans (q.cast hb hc) := by
  subst ha hb hc
  rfl

/-- The positive edge path of a `1`-simplex between prescribed realized endpoints. -/
def edgePath (e : Y _⦋1⦌) {a b : |Y|} (h₀ : simplex e (vtx 0) = a) (h₁ : simplex e (vtx 1) = b) :
    Path a b :=
  (ePath (simplex e) 0 1).cast h₀.symm h₁.symm

lemma edgeLoop_eq_pc (x : Y _⦋0⦌) (s : (Core.LMap x x) _⦋0⦌) :
    edgeLoop x s = .of (pc (edgePath s.1 (simplex_vtx_loop x s 0) (simplex_vtx_loop x s 1))) := rfl

/-- The long edge of a `2`-simplex is homotopic to the composite of the two short edges. -/
lemma triangle_homotopic (τ : Y _⦋2⦌) {a b c : |Y|} (ha : simplex τ (vtx 0) = a)
    (hb : simplex τ (vtx 1) = b) (hc : simplex τ (vtx 2) = c) :
    ((ePath (simplex τ) 0 2).cast ha.symm hc.symm).Homotopic
      (((ePath (simplex τ) 0 1).cast ha.symm hb.symm).trans
        ((ePath (simplex τ) 1 2).cast hb.symm hc.symm)) := by
  rw [← cast_trans]
  exact homotopic_cast (ePath_trans (simplex τ) 0 1 2) _ _

/-- **Prism conjugation of positive edge loops.** -/
theorem edgeLoop_conj_of_prism {y₀ y₁ : Y _⦋0⦌} (l₀ : (Core.LMap y₀ y₀) _⦋0⦌)
    (l₁ : (Core.LMap y₁ y₁) _⦋0⦌) (e : Y _⦋1⦌) (h₀ : simplex e (vtx 0) = vertex y₀)
    (h₁ : simplex e (vtx 1) = vertex y₁) (τ₁ τ₂ : Y _⦋2⦌)
    (e₁₂ : Y.δ 2 τ₁ = l₀.1) (e₁₀ : Y.δ 0 τ₁ = e) (e₂₂ : Y.δ 2 τ₂ = e) (e₂₀ : Y.δ 0 τ₂ = l₁.1)
    (ed : Y.δ 1 τ₁ = Y.δ 1 τ₂) :
    edgeLoop y₁ l₁ =
      FundamentalGroup.fundamentalGroupMulEquivOfPath (edgePath e h₀ h₁) (edgeLoop y₀ l₀) := by
  -- realized vertices of τ₁ and τ₂
  have v₁₀ : simplex τ₁ (vtx 0) = vertex y₀ := by
    have h := vtx_face τ₁ 2 0; rw [e₁₂] at h; exact h.symm.trans (simplex_vtx_loop y₀ l₀ 0)
  have v₁₁ : simplex τ₁ (vtx 1) = vertex y₀ := by
    have h := vtx_face τ₁ 2 1; rw [e₁₂] at h; exact h.symm.trans (simplex_vtx_loop y₀ l₀ 1)
  have v₁₂ : simplex τ₁ (vtx 2) = vertex y₁ := by
    have h := vtx_face τ₁ 0 1; rw [e₁₀] at h; exact h.symm.trans h₁
  have v₂₀ : simplex τ₂ (vtx 0) = vertex y₀ := by
    have h := vtx_face τ₂ 2 0; rw [e₂₂] at h; exact h.symm.trans h₀
  have v₂₁ : simplex τ₂ (vtx 1) = vertex y₁ := by
    have h := vtx_face τ₂ 2 1; rw [e₂₂] at h; exact h.symm.trans h₁
  have v₂₂ : simplex τ₂ (vtx 2) = vertex y₁ := by
    have h := vtx_face τ₂ 0 1; rw [e₂₀] at h; exact h.symm.trans (simplex_vtx_loop y₁ l₁ 1)
  set P0 := edgePath l₀.1 (simplex_vtx_loop y₀ l₀ 0) (simplex_vtx_loop y₀ l₀ 1)
  set P1 := edgePath l₁.1 (simplex_vtx_loop y₁ l₁ 0) (simplex_vtx_loop y₁ l₁ 1)
  set Pe := edgePath e h₀ h₁
  -- the paths of τ₁ and τ₂
  have hP0 : P0 = (ePath (simplex τ₁) 0 1).cast v₁₀.symm v₁₁.symm := by
    ext t; change ePath (simplex l₀.1) 0 1 t = _; rw [← e₁₂]; exact congrFun (ePath_face₂ τ₁) t
  have hPe₁ : Pe = (ePath (simplex τ₁) 1 2).cast v₁₁.symm v₁₂.symm := by
    ext t; change ePath (simplex e) 0 1 t = _; rw [← e₁₀]; exact congrFun (ePath_face₀ τ₁) t
  have hPe₂ : Pe = (ePath (simplex τ₂) 0 1).cast v₂₀.symm v₂₁.symm := by
    ext t; change ePath (simplex e) 0 1 t = _; rw [← e₂₂]; exact congrFun (ePath_face₂ τ₂) t
  have hP1 : P1 = (ePath (simplex τ₂) 1 2).cast v₂₁.symm v₂₂.symm := by
    ext t; change ePath (simplex l₁.1) 0 1 t = _; rw [← e₂₀]; exact congrFun (ePath_face₀ τ₂) t
  have hlong : (ePath (simplex τ₁) 0 2).cast v₁₀.symm v₁₂.symm =
      (ePath (simplex τ₂) 0 2).cast v₂₀.symm v₂₂.symm := by
    ext t
    change ePath (simplex τ₁) 0 2 t = ePath (simplex τ₂) 0 2 t
    rw [← congrFun (ePath_face₁ τ₁) t, ← congrFun (ePath_face₁ τ₂) t, ed]
  have key : pc P0 ≫ pc Pe = pc Pe ≫ pc P1 := by
    calc pc P0 ≫ pc Pe = pc (P0.trans Pe) := (pc_trans _ _).symm
      _ = pc (((ePath (simplex τ₁) 0 1).cast v₁₀.symm v₁₁.symm).trans
            ((ePath (simplex τ₁) 1 2).cast v₁₁.symm v₁₂.symm)) := by rw [← hP0, ← hPe₁]
      _ = pc ((ePath (simplex τ₁) 0 2).cast v₁₀.symm v₁₂.symm) :=
            (pc_of_homotopic (triangle_homotopic τ₁ v₁₀ v₁₁ v₁₂)).symm
      _ = pc ((ePath (simplex τ₂) 0 2).cast v₂₀.symm v₂₂.symm) := by rw [hlong]
      _ = pc (((ePath (simplex τ₂) 0 1).cast v₂₀.symm v₂₁.symm).trans
            ((ePath (simplex τ₂) 1 2).cast v₂₁.symm v₂₂.symm)) :=
            pc_of_homotopic (triangle_homotopic τ₂ v₂₀ v₂₁ v₂₂)
      _ = pc (Pe.trans P1) := by rw [← hPe₂, ← hP1]
      _ = pc Pe ≫ pc P1 := pc_trans _ _
  rw [edgeLoop_eq_pc, edgeLoop_eq_pc]
  change End.of (pc P1) = End.of (Groupoid.inv (pc Pe) ≫ pc P0 ≫ pc Pe)
  rw [key]
  simp

end StableAdams.PicardFundamentalGroup
