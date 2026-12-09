module

public import StableAdams.AlgebraicTopology.Quasicategory.Functor.CurryEvaluation
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Morphism identities for the pointwise criterion

Path evaluation of curried maps, constant paths, endpoint evaluation, degenerate edges of `E^K`, and
the two triangles of `Δ[1] × Δ[1]`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

namespace PW

open SSet FunComplex QCat

variable {E : SSet.{u}}

/-- A pair of simplices as a simplex of the product. -/
def pr2 {X Y : SSet.{u}} {U : SimplexCategoryᵒᵖ} (a : X.obj U) (b : Y.obj U) : (X ⊗ Y).obj U := (a, b)

/-- **Evaluating a curried path.** -/
lemma evM_curryM {Z K : SSet.{u}} (F : (Δ[1] : SSet.{u}) ⊗ K ⟶ E) (Y : Z ⟶ K) (t : Z ⟶ Δ[1]) :
    lift (Y ≫ curryM F) t ≫ evM E = lift t Y ≫ F := by
  ext U z
  change SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm (t.app U z)) (𝟙 _) ≫
      ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (Y.app U z)) ≫ F) = F.app U (t.app U z, Y.app U z)
  rw [← Category.assoc, yonedaEquiv_comp]
  congr 1
  have hL : lift (SSet.yonedaEquiv.symm (t.app U z)) (𝟙 _) ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm (Y.app U z)) =
      SSet.yonedaEquiv.symm (pr2 (t.app U z) (Y.app U z) : ((Δ[1] : SSet.{u}) ⊗ K).obj (op U.unop)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerLeft_fst, lift_fst, SSet.yonedaEquiv_symm_comp]; rfl
    · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, SSet.yonedaEquiv_symm_comp]; rfl
  rw [hL, Equiv.apply_symm_apply]
  rfl

/-- Constant paths are the curried projection. -/
lemma constPath_curry : (curryM (snd (Δ[1] : SSet.{u}) E) : E ⟶ pathObj E).app = fun U =>
    ↾fun x => constPath x := by
  funext U
  ext x
  change ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) ≫ snd _ _ = snd _ _ ≫ SSet.yonedaEquiv.symm x
  rw [whiskerLeft_snd]

/-- **Endpoint evaluation.** -/
lemma evM_const {Z : SSet.{u}} (p : Z ⟶ pathObj E) (i : Fin 2) :
    lift p (SSet.const ((stdSimplex.obj₀Equiv (n := 1)).symm i : (Δ[1] : SSet.{u}) _⦋0⦌)) ≫ evM E = p ≫ eval E i := by
  ext U z
  change SSet.yonedaEquiv (lift (SSet.yonedaEquiv.symm ((Δ[1] : SSet.{u}).map (U.unop.const ⦋0⦌ 0).op
      ((stdSimplex.obj₀Equiv (n := 1)).symm i))) (𝟙 _) ≫ p.app U z) = SSet.yonedaEquiv (vertexSection i U.unop ≫ p.app U z)
  congr 2

/-- **A family constant in the `Δ[1]` direction is a degenerate edge of `E^K`.** -/
lemma degen_edge_fun {K : SSet.{u}} [E.Quasicategory] (w : K ⟶ E) :
    IsEquivEdge (SSet.Edge.mk' (X := Fun K E) (fst K Δ[1] ≫ w)) := by
  have h : (fst K Δ[1] ≫ w : (Fun K E) _⦋1⦌) = (Fun K E).σ 0 (fst K Δ[0] ≫ w) := by
    change _ = (K ◁ SSet.stdSimplex.map (SimplexCategory.σ 0)) ≫ fst K Δ[0] ≫ w
    rw [whiskerLeft_fst_assoc]
  rw [h]
  exact Core.isEquivEdge_degen _

/-! ### Maps into `Δ[1]` -/

/-- The order map `[2] → [1]`, `(0, 1, 1)`. -/
def τ011 : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else 1, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

/-- The order map `[2] → [1]`, `(0, 0, 1)`. -/
def τ001 : ⦋2⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 2 then 1 else 0, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

end PW

end StableAdams.SectionedFibrationClassification
