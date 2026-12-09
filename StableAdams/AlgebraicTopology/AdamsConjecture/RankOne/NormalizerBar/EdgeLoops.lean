module

public import StableAdams.AlgebraicTopology.BarConstruction.ActionNerve.SimplyConnected
import all StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeCylinder
public import StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeRealization
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopGenerators
public import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.BaseVertex
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopRelations
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgePathPresentation
import StableAdams.AlgebraicTopology.AdamsConjecture.RankOne.NormalizerBar.EdgeMonodromy
import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.WeakEquivalenceIso
import Std.Internal.Order.Automation

@[expose] public section

/-!
# Constant labels represent the edges of the analytic label bar

The triangle formed by a varying label and its terminal value has a
degenerate third face. Thus every edge loop has a constant-label
representative at the same bar vertex.
-/

open CategoryTheory Simplicial Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath StableAdams.ArithmeticFractureSquare.DiskSphere.BarSC StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open HomotopicalAlgebra
open scoped unitInterval

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.RankOneFiberDegree

variable {H : Type} [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

private abbrev K (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] :=
  diagSing (topDiag (trivTopAct H))

private abbrev uAct (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] :=
  ((trivTopAct H).D.act (op ⦋0⦌))

private abbrev ev (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H] (n : ℕ) :=
  TopCat.toSSetObjEquivSet ((topDiag (trivTopAct H)).obj (op ⦋n⦌)) (op ⦋n⦌)

private abbrev uniqueVertex (H : Type) [TopologicalSpace H] [Group H] [IsTopologicalGroup H]
    (v : (K H) _⦋0⦌) : v = analyticBarUnitVertex H :=
  (analyticBarZero_subsingleton H).elim _ _

/-- The terminal value of the singular group label of an analytic bar edge. -/
def analyticBarEdgeTerminalLabel (e : (K H) _⦋1⦌) : H :=
  (ev H 1 e v1).2 0

open private edgeLabel from StableAdams.AlgebraicTopology.AdamsConjecture.AnalyticSphere.ActionBarEdgeCylinder

private theorem ev_edgeLabel (g : H) :
    ev H 1 (edgeLabel g) = ContinuousMap.const _ (PUnit.unit, fun _ => g) := by
  apply ContinuousMap.ext
  intro x
  rw [edgeLabel]
  exact congrFun (congrArg DFunLike.coe (Equiv.apply_symm_apply
    (TopCat.toSSetObjEquiv ((topDiag (trivTopAct H)).obj (op ⦋1⦌)) (op ⦋1⦌))
    (ContinuousMap.const _ (PUnit.unit, fun _ => g))))
    ((Convexity.StdSimplex.toStdSimplexSet _).symm x)

private theorem edgeLabel_one :
    edgeLabel (1 : H) = (K H).σ 0 (analyticBarUnitVertex H) := by
  apply (ev H 1).injective
  apply ContinuousMap.ext
  intro x
  change ev H 1 (edgeLabel (1 : H)) x =
    nerveOp (uAct H) (SimplexCategory.σ 0)
      ((PUnit.unit, fun _ : Fin 0 => (1 : H)) : PUnit × (Fin 0 → H))
  rw [ev_edgeLabel, nerveOp_σ]
  change (PUnit.unit, fun _ : Fin 1 => (1 : H)) = (PUnit.unit, _)
  refine Prod.ext rfl ?_
  funext k
  have hk : k = 0 := Subsingleton.elim _ _
  subst k
  simp

variable [SequentialSpace H] [T2Space H]

private theorem labelFace_eq (i : Fin 3) (f : C(stdSimplex ℝ (Fin 3), PUnit × (Fin 2 → H))) :
    ev H 1 ((K H).δ i ((ev H 2).symm f)) =
      faceU (StableAdams.ConnectiveComplexKTheory.pointAction H) continuous_const i f := by
  apply ContinuousMap.ext
  intro x
  change nerveOp (uAct H) (SimplexCategory.δ i)
    (ev H 2 ((ev H 2).symm f) (stdSimplex.map (SimplexCategory.δ i) x)) = _
  rw [Equiv.apply_symm_apply]
  let p := f (stdSimplex.map (SimplexCategory.δ i) x)
  change nerveOp (uAct H) (SimplexCategory.δ i) p =
    face2 (StableAdams.ConnectiveComplexKTheory.pointAction H) i p
  fin_cases i
  · change nerveOp (uAct H) (SimplexCategory.δ 0) p =
      face2 (StableAdams.ConnectiveComplexKTheory.pointAction H) 0 p
    rw [nerveOp_δ_zero]
    refine Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  · change nerveOp (uAct H) (SimplexCategory.δ ((0 : Fin 1).succ.castSucc)) p =
      face2 (StableAdams.ConnectiveComplexKTheory.pointAction H) 1 p
    rw [nerveOp_δ_mid]
    refine Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  · change nerveOp (uAct H) (SimplexCategory.δ (Fin.last 2)) p =
      face2 (StableAdams.ConnectiveComplexKTheory.pointAction H) 2 p
    rw [nerveOp_δ_last]
    refine Prod.ext (Subsingleton.elim (α := PUnit) _ _) (funext fun k => ?_)
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl

/-- The edge loop of each singular edge equals the loop of its constant
terminal label. -/
theorem analyticBarEdgeLoop_eq_label (e : (K H) _⦋1⦌) :
    edgeLoop (uniqueVertex H) e =
      edgeLoop (uniqueVertex H) (edgeLabel (analyticBarEdgeTerminalLabel e)) := by
  let α := StableAdams.ConnectiveComplexKTheory.pointAction H
  let g : C(stdSimplex ℝ (Fin 2), H) :=
    ⟨fun z => (ev H 1 e z).2 0, (continuous_apply 0).comp (continuous_snd.comp (ev H 1 e).continuous)⟩
  let τ := (ev H 2).symm (tau3 PUnit.unit g)
  have h₂ : (K H).δ 2 τ = e := by
    apply (ev H 1).injective
    rw [labelFace_eq, tau3_d2]
    apply ContinuousMap.ext
    intro x
    exact Prod.ext (Subsingleton.elim _ _) (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim _ _
      rfl)
  have h₁ : (K H).δ 1 τ = edgeLabel (g v1) := by
    apply (ev H 1).injective
    rw [labelFace_eq, tau3_d1, ev_edgeLabel]
    rfl
  have h₀ : (K H).δ 0 τ = edgeLabel (1 : H) := by
    apply (ev H 1).injective
    rw [labelFace_eq, tau3_d0, ev_edgeLabel]
    rfl
  have hunit : edgeLoop (uniqueVertex H) (edgeLabel (1 : H)) = 1 := by
    apply edgeLoop_eq_one_of_const
    intro x
    rw [edgeLabel_one]
    change simplex ((K H).map (SimplexCategory.σ 0).op (analyticBarUnitVertex H)) x = _
    rw [StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath.simplex_map]
    change simplex (analyticBarUnitVertex H) (stdSimplex.map (SimplexCategory.σ 0) x) = _
    exact (TopCat.toSSetObj₀Equiv_eq_toSSetObjEquivSet _ _).symm
  have he := edgeLoop_face (uniqueVertex H) τ
  rw [h₀, h₁, h₂, hunit, one_mul] at he
  exact he.symm

private def analyticBarLabelLoop (g : H) :
    Path (vertex (analyticBarUnitVertex H)) (vertex (analyticBarUnitVertex H)) :=
  ⟨realizedAnalyticActionBarLabelEdge g, realizedAnalyticActionBarLabelEdge_zero g,
    realizedAnalyticActionBarLabelEdge_one g⟩

omit [SequentialSpace H] [T2Space H] in
private theorem analyticBarLabelLoop_pc (g : H) :
    (.of (pc (analyticBarLabelLoop g)) : FundamentalGroup |K H| (vertex (analyticBarUnitVertex H))) =
      edgeLoop (uniqueVertex H) (edgeLabel g) := by
  unfold edgeLoop
  apply congrArg End.of
  apply congrArg pc
  ext t
  change SSet.toTop.map (analyticActionBarLabelEdge g) (intervalHomeo t) =
    simplex (edgeLabel g) (segP 0 1 t)
  have ht : stdSimplexHomeomorphUnitInterval.symm t = segP 0 1 t := by
    have hc : coord1 (stdSimplexHomeomorphUnitInterval.symm t) = t :=
      stdSimplexHomeomorphUnitInterval.apply_symm_apply t
    simpa only [hc] using
      EdgePathPresentation.EdgePres.eq_segP (stdSimplexHomeomorphUnitInterval.symm t)
  suffices h : intervalHomeo t = stdSimplexHomeo 1 (stdSimplexHomeomorphUnitInterval.symm t) by
    rw [h, ht]
    exact (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.simplex_apply (edgeLabel g) (segP 0 1 t)).symm
  rfl

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- The monodromy of every loop on the marked analytic action-bar fibre is
trivial if every group label acts trivially on the object coordinate's
homology. -/
theorem analyticActionBar_monodromy_id_of_label (R : Type) [CommRing R] (n : ℕ)
    {X : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} (A : TopSimpAct X H)
    (ha : ∀ g : H,
      nH R n (TopCat.toSSet.map (SSet.toTop.map (diagSingMap (analyticActionBarAct A g)))) = 𝟙 _) :
    let b := vertex (analyticBarUnitVertex H)
    let p := (SSet.toTop.map (diagSingMap (forgetCoord A).topDiagHom)).hom
    let q := TopCat.ofHom (endpointMap p)
    let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
    ∀ γ : Path b b, (monodromy R n q γ).hom = 𝟙 _ := by
  let b := vertex (analyticBarUnitVertex H)
  let p := (SSet.toTop.map (diagSingMap (forgetCoord A).topDiagHom)).hom
  let q := TopCat.ofHom (endpointMap p)
  let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
  let F := monodromySystem R n q
  let x := FundamentalGroupoid.mk b
  let ψ : FundamentalGroup |K H| b →* (End (F.obj x))ˣ := (F.mapEnd x).toHomUnits
  have hψ : ψ = 1 := pi1_hom_ext_of_edgeLoops (uniqueVertex H) ψ 1 (fun e => by
    rw [analyticBarEdgeLoop_eq_label, ← analyticBarLabelLoop_pc]
    apply Units.ext
    apply End.ext
    change F.map (Path.Homotopic.Quotient.mk (analyticBarLabelLoop (analyticBarEdgeTerminalLabel e))) =
      𝟙 _
    rw [monodromySystem_map_mk]
    let g := analyticBarEdgeTerminalLabel e
    let i := TopCat.ofHom (analyticActionBarFibreInclusion A)
    let j := weakSingularHomologyIso R n i (analyticActionBarFibreInclusion_weak A)
    apply (cancel_epi j.hom).mp
    have h := analyticActionBarLabelEdge_monodromy R n A g
    dsimp only at h
    rw [ha g, Category.id_comp] at h
    change _ ≫ (monodromy' R n q (realizedAnalyticActionBarLabelEdge g)
      (realizedAnalyticActionBarLabelEdge_zero g) (realizedAnalyticActionBarLabelEdge_one g)).hom =
      _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact h)
  change ∀ γ : Path b b, (monodromy R n q γ).hom = 𝟙 _
  intro γ
  have h := DFunLike.congr_fun hψ (.of (pc γ))
  have h' := congrArg (fun u => u.val.asHom) h
  change (monodromy R n q γ).hom = 𝟙 _ at h'
  exact h'

end StableAdams.RankOneFiberDegree
