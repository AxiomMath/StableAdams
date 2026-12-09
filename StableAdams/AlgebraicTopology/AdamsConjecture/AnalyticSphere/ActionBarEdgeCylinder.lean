module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.LabelProjection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre cylinder over a specified edge of the analytic action bar

A label (g) defines an edge in the label bar. Applying the ordinary
bar operators to that edge and to the object coordinate gives a
cylinder whose two ends differ by the action of (g).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite StableAdams.AlgebraicPermutativeCategories
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}}
  {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

private abbrev eval (Y : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (s : SimplexCategoryᵒᵖ) :=
  TopCat.toSSetObjEquiv (Y.obj s) s

private def edgeValue (A : TopSimpAct X H) (g : H) {s : SimplexCategoryᵒᵖ}
    (σ : (diagSing X).obj s) (β : (Δ[1] : SSet.{0}).obj s) :
    (diagSing (topDiag A)).obj s :=
  (eval (topDiag A) s).symm ⟨fun z =>
    nerveOp (A.D.act s) (SSet.stdSimplex.objEquiv β) (eval X s σ z, fun _ => g),
    by
      simp only [nerveOp]
      exact ((A.cont s).comp ((eval X s σ).continuous.prodMk continuous_const)).prodMk
        continuous_const⟩

private theorem edgeValue_natural (A : TopSimpAct X H) (g : H) {s t : SimplexCategoryᵒᵖ}
    (α : s ⟶ t) (σ : (diagSing X).obj s) (β : (Δ[1] : SSet.{0}).obj s) :
    edgeValue A g ((diagSing X).map α σ) ((Δ[1] : SSet.{0}).map α β) =
      (diagSing (topDiag A)).map α (edgeValue A g σ β) := by
  apply (eval (topDiag A) t).injective
  apply ContinuousMap.ext
  intro z
  let u := eval X s σ (Convexity.StdSimplex.map α.unop.toOrderHom z)
  rw [edgeValue, Equiv.apply_symm_apply]
  have hβ : SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α β) =
      α.unop ≫ SSet.stdSimplex.objEquiv β := by
    rw [SSet.stdSimplex.map_apply, Equiv.apply_symm_apply]
  change nerveOp (A.D.act t) (SSet.stdSimplex.objEquiv ((Δ[1] : SSet.{0}).map α β))
      (X.map α u, fun _ => g) =
    nerveOp (A.D.act t) α.unop
      (X.map α (eval (topDiag A) s (edgeValue A g σ β) (Convexity.StdSimplex.map α.unop.toOrderHom z)).1,
        (eval (topDiag A) s (edgeValue A g σ β) (Convexity.StdSimplex.map α.unop.toOrderHom z)).2)
  rw [hβ, nerveOp_comp, edgeValue, Equiv.apply_symm_apply]
  exact congrArg (nerveOp (A.D.act t) α.unop) (A.D.nerveOp_map α (SSet.stdSimplex.objEquiv β) (u, fun _ => g))

/-- The bar cylinder of a specified group element. -/
def analyticActionBarEdgeCylinder (A : TopSimpAct X H) (g : H) :
    diagSing X ⊗ Δ[1] ⟶ diagSing (topDiag A) where
  app _ := ↾fun p => edgeValue A g p.1 p.2
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun p => edgeValue_natural A g α p.1 p.2

private def edgeLabel (g : H) : (diagSing (topDiag (trivTopAct H))) _⦋1⦌ :=
  (eval (topDiag (trivTopAct H)) (op ⦋1⦌)).symm
    (ContinuousMap.const _ (PUnit.unit, fun _ => g))

/-- The literal label edge represented by the constant singular group element. -/
def analyticActionBarLabelEdge (g : H) : (Δ[1] : SSet.{0}) ⟶ diagSing (topDiag (trivTopAct H)) :=
  SSet.yonedaEquiv.symm (edgeLabel g)

/-- The analytic action-bar cylinder projects to the specified edge with its
literal simplicial parameter. -/
theorem analyticActionBarEdgeCylinder_proj (A : TopSimpAct X H) (g : H) :
    analyticActionBarEdgeCylinder A g ≫ diagSingMap (forgetCoord A).topDiagHom =
      CartesianMonoidalCategory.snd _ _ ≫ analyticActionBarLabelEdge g := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro p
  apply (eval (topDiag (trivTopAct H)) s).injective
  apply ContinuousMap.ext
  intro z
  let α := SSet.stdSimplex.objEquiv p.2
  change (PUnit.unit, (eval (topDiag A) s (edgeValue A g p.1 p.2) z).2) =
    eval (topDiag (trivTopAct H)) s
      ((analyticActionBarLabelEdge g).app s p.2) z
  rw [edgeValue, Equiv.apply_symm_apply]
  change (PUnit.unit, (nerveOp (A.D.act s) α (eval X s p.1 z, fun _ => g)).2) = _
  rw [analyticActionBarLabelEdge, SSet.yonedaEquiv_symm_app]
  change (PUnit.unit, _) = nerveOp ((trivTopAct H).D.act s) α
    ((((Functor.const _).obj (TopCat.of PUnit)).map α.op)
      ((eval (topDiag (trivTopAct H)) (op ⦋1⦌) (edgeLabel g)
        (Convexity.StdSimplex.map α.toOrderHom z)).1),
      (eval (topDiag (trivTopAct H)) (op ⦋1⦌) (edgeLabel g)
        (Convexity.StdSimplex.map α.toOrderHom z)).2)
  rw [edgeLabel, Equiv.apply_symm_apply]
  rfl

/-- At a constant endpoint the labels are identities. The object
coordinate is acted on by the prefix of the original edge at that endpoint. -/
theorem analyticActionBarEdgeCylinder_endpoint (A : TopSimpAct X H) (g : H)
    {s : SimplexCategoryᵒᵖ} (σ : (diagSing X).obj s)
    (β : (Δ[1] : SSet.{0}).obj s) (i : Fin 2)
    (hi : ∀ j, (SSet.stdSimplex.objEquiv β).toOrderHom j = i)
    (z : stdSimplex ℝ (Fin (s.unop.len + 1))) :
    eval (topDiag A) s ((analyticActionBarEdgeCylinder A g).app s (σ, β))
        ((Convexity.StdSimplex.toStdSimplexSet _).symm z) =
      ((A.D.act s).act (eval X s σ ((Convexity.StdSimplex.toStdSimplexSet _).symm z))
        (prefixProd (fun _ : Fin 1 => g) i), fun _ => 1) := by
  change eval (topDiag A) s (edgeValue A g σ β) _ = _
  simp only [edgeValue, Equiv.apply_symm_apply, nerveOp, hi, inv_mul_cancel]
  rfl


end StableAdams.ArithmeticFractureSquare.PointNerve
