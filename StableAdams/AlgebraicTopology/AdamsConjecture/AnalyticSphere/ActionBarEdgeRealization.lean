module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.SphereFiber
public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.BottMap.RealizationAdjunctHomotopy
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.Topology.Compactness.CompactlyGenerated.ProdLocallyCompact
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.FiniteProductRealization
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realization of the analytic action-bar fibre cylinder

The ordinary interval coordinates preserve the specified label edge.
At the endpoints the cylinder restricts to the identity-labelled
insertion and to its composite with the right action of the label.
-/

open CategoryTheory Simplicial Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull StableAdams.ArithmeticFractureSquare.ClassicalAdams.FrSum
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex
open StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.Spectrum
open scoped Topology unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}}
  {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- The right action of a fixed label on the analytic object coordinate. -/
def analyticActionBarAct (A : TopSimpAct X H) (g : H) : X ⟶ X where
  app s := TopCat.ofHom ⟨fun x => (A.D.act s).act x g,
    (A.cont s).comp (continuous_id.prodMk continuous_const)⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun x => (A.D.equivariant α x g).symm

private theorem endpoint_parameter {K : SSet.{0}} (i : Fin 2)
    (s : SimplexCategoryᵒᵖ) (simplexVal : K.obj s) (j : Fin (s.unop.len + 1)) :
    (SSet.stdSimplex.objEquiv ((inclV i).app s simplexVal).2).toOrderHom j = i.rev := by
  change (SSet.stdSimplex.objEquiv
    ((CircleQuotient.vertex i).app s ((toStdZero K).app s simplexVal))).toOrderHom j = _
  change (SimplexCategory.δ i).toOrderHom
    ((SSet.stdSimplex.objEquiv ((toStdZero K).app s simplexVal)).toOrderHom j) = _
  have h : (SSet.stdSimplex.objEquiv ((toStdZero K).app s simplexVal)).toOrderHom j = 0 :=
    Subsingleton.elim _ _
  rw [h]
  fin_cases i <;> rfl

/-- Each actual simplicial cylinder end is the insertion after the
action of the corresponding prefix of the chosen label edge. -/
theorem analyticActionBarEdgeCylinder_inclV (A : TopSimpAct X H) (g : H) (i : Fin 2) :
    inclV i ≫ analyticActionBarEdgeCylinder A g =
      diagSingMap (analyticActionBarAct A (prefixProd (fun _ : Fin 1 => g) i.rev) ≫ fibIncl A) := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro simplexVal
  apply (TopCat.toSSetObjEquivSet ((topDiag A).obj s) s).injective
  apply ContinuousMap.ext
  intro z
  exact analyticActionBarEdgeCylinder_endpoint A g simplexVal ((inclV i).app s simplexVal).2 i.rev
    (endpoint_parameter i s simplexVal) z

/-- The realization of the specified edge with the usual interval parameter. -/
def realizedAnalyticActionBarLabelEdge (g : H) :
    C(I, SSet.toTop.obj (diagSing (topDiag (trivTopAct H)))) :=
  (SSet.toTop.map (analyticActionBarLabelEdge g)).hom.comp ⟨intervalHomeo, intervalHomeo.continuous⟩

/-- The actual realized normalizer cylinder. -/
def realizedAnalyticActionBarEdgeCylinder (A : TopSimpAct X H) (g : H) :
    C(SSet.toTop.obj (diagSing X) × I, SSet.toTop.obj (diagSing (topDiag A))) := by
  let : CompactlyGeneratedSpace (SSet.toTop.obj (diagSing X) × I) :=
    compactlyGeneratedSpace_prod
  refine ⟨fun z => SSet.toTop.map (analyticActionBarEdgeCylinder A g)
    ((cgwhProductHomeo (diagSing X) (Δ[1] : SSet.{0})).symm
      (show KSpace (_ × _) from (z.1, intervalHomeo z.2))), ?_⟩
  exact (SSet.toTop.map (analyticActionBarEdgeCylinder A g)).hom.continuous.comp
    ((cgwhProductHomeo _ _).symm.continuous.comp
      (continuous_toKSpace (Y := _ × _) _
        (continuous_fst.prodMk (intervalHomeo.continuous.comp continuous_snd))))

/-- Projection to the actual specified edge with the same parameter. -/
theorem realizedAnalyticActionBarEdgeCylinder_proj (A : TopSimpAct X H) (g : H)
    (z : SSet.toTop.obj (diagSing X) × I) :
    SSet.toTop.map (diagSingMap (forgetCoord A).topDiagHom)
        (realizedAnalyticActionBarEdgeCylinder A g z) =
      realizedAnalyticActionBarLabelEdge g z.2 := by
  let K := diagSing X
  let y := (cgwhProductHomeo K (Δ[1] : SSet.{0})).symm
    (show KSpace (_ × _) from (z.1, intervalHomeo z.2))
  change (SSet.toTop.map (analyticActionBarEdgeCylinder A g) ≫
    SSet.toTop.map (diagSingMap (forgetCoord A).topDiagHom)) y = _
  rw [← Functor.map_comp, analyticActionBarEdgeCylinder_proj, Functor.map_comp,
    ConcreteCategory.comp_apply]
  have hs : SSet.toTop.map (CartesianMonoidalCategory.snd K (Δ[1] : SSet.{0})) y =
      intervalHomeo z.2 := by
    rw [← cgwhProductHomeo_snd, Homeomorph.apply_symm_apply]
  rw [hs]
  rfl

/-- The realized restriction at a specified simplex vertex comes from
the already identified identity-labelled insertion. -/
theorem realizedAnalyticActionBarEdgeCylinder_endpoint (A : TopSimpAct X H) (g : H)
    (i : Fin 2) (t : I)
    (ht : intervalHomeo t = simplex
      ((CircleQuotient.vertex.{0} i).app _ (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))
      (default : stdSimplex ℝ (Fin 1)))
    (x : SSet.toTop.obj (diagSing X)) :
    realizedAnalyticActionBarEdgeCylinder A g (x, t) =
      SSet.toTop.map (diagSingMap
        (analyticActionBarAct A (prefixProd (fun _ : Fin 1 => g) i.rev) ≫ fibIncl A)) x := by
  change SSet.toTop.map (analyticActionBarEdgeCylinder A g)
    ((cgwhProductHomeo (diagSing X) (Δ[1] : SSet.{0})).symm
      (show KSpace (_ × _) from (x, intervalHomeo t))) = _
  rw [ht, cgwh_inclV, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    analyticActionBarEdgeCylinder_inclV]


theorem realizedAnalyticActionBarEdgeCylinder_zero (A : TopSimpAct X H) (g : H)
    (x : SSet.toTop.obj (diagSing X)) :
    realizedAnalyticActionBarEdgeCylinder A g (x, 0) =
      SSet.toTop.map (diagSingMap (fibIncl A)) x := by
  have hid : analyticActionBarAct A 1 = 𝟙 X :=
    NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ ((A.D.act s).act_one))
  rw [realizedAnalyticActionBarEdgeCylinder_endpoint A g 1 0 intervalHomeo_zero x]
  change SSet.toTop.map (diagSingMap
    (analyticActionBarAct A (prefixProd (fun _ : Fin 1 => g) 0) ≫ fibIncl A)) x = _
  rw [prefixProd_zero, hid, Category.id_comp]

theorem realizedAnalyticActionBarEdgeCylinder_one (A : TopSimpAct X H) (g : H)
    (x : SSet.toTop.obj (diagSing X)) :
    realizedAnalyticActionBarEdgeCylinder A g (x, 1) =
      SSet.toTop.map (diagSingMap (analyticActionBarAct A g ≫ fibIncl A)) x := by
  rw [realizedAnalyticActionBarEdgeCylinder_endpoint A g 0 1 intervalHomeo_one x]
  have h : prefixProd (fun _ : Fin 1 => g) (0 : Fin 2).rev = g := by
    change prefixProd (fun _ : Fin 1 => g) (0 : Fin 1).succ = g
    simp only [prefixProd_succ, Fin.castSucc_zero, prefixProd_zero, one_mul]
  rw [h]


end StableAdams.ArithmeticFractureSquare.PointNerve
