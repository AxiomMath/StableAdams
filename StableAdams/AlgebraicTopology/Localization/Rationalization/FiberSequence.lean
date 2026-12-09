module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.Completion.Rational.EilenbergMacLane.RationalizationMap
import StableAdams.AlgebraicTopology.Completion.Rational.SimplyConnected
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiberSequence
import StableAdams.AlgebraicTopology.Localization.Rationalization.UnitHomotopy
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

abbrev rationalRealization : SSet.{u} ⥤ TopCat.{u} :=
  ratCompletionFunctor ⋙ SSet.toTop

theorem rationalRealization_unit_natural {K L : SSet.{u}} (f : K ⟶ L) :
    (rationalRealization.map f).hom.comp (aU K) =
      (aU L).comp (SSet.toTop.map f).hom := by
  have h := congrArg (fun g ↦ (SSet.toTop.map g).hom) (ratCompletionUnit_naturality f)
  exact (toTop_map_comp_hom _ _).symm.trans (h.symm.trans (toTop_map_comp_hom _ _))

private theorem simplyConnected_rationalRealization (K : SSet.{u}) [SSet.KanComplex K]
    (x : K _⦋0⦌) (h0 : Subsingleton K.π₀)
    (h1 : ∀ y, Subsingleton (KanCx.π K 1 y)) :
    SimplyConnectedSpace (rationalRealization.obj K) := by
  let _ := kanComplex_ratCompletion K x
  let _ : SSet.KanComplex (ratCompletionFunctor.obj K) := kanComplex_ratCompletion K x
  obtain ⟨q0, q1, -⟩ := ratCompletion_simplyConnected_rational K x
    (reducedHomology_vanish_of_simplyConnected K x h0 h1)
  exact simplyConnectedSpace_realization ((ratCompletionUnit K).app _ x) q0 (q1 _)

theorem rationalCompletion_fibre {KF KE KB : SSet.{u}}
    [SSet.KanComplex KF] [SSet.KanComplex KE] [SSet.KanComplex KB]
    (jK : KF ⟶ KE) (pK : KE ⟶ KB) (xF : KF _⦋0⦌) (xB : KB _⦋0⦌)
    (hF0 : Subsingleton KF.π₀) (hF1 : ∀ y, Subsingleton (KanCx.π KF 1 y))
    (hE0 : Subsingleton KE.π₀) (hE1 : ∀ y, Subsingleton (KanCx.π KE 1 y))
    (hB0 : Subsingleton KB.π₀) (hB1 : ∀ y, Subsingleton (KanCx.π KB 1 y))
    [SimplyConnectedSpace (SSet.toTop.obj KF)]
    [SimplyConnectedSpace (SSet.toTop.obj KE)]
    [SimplyConnectedSpace (SSet.toTop.obj KB)]
    (hz : ∀ z, (SSet.toTop.map pK).hom ((SSet.toTop.map jK).hom z) = realPt KB xB)
    (hz' : ∀ z, (rationalRealization.map pK).hom ((rationalRealization.map jK).hom z) =
      aU KB (realPt KB xB))
    (hfib : IsCubicalWeakEquivalence
      (cmp₀ (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom (realPt KB xB) hz)) :
    IsCubicalWeakEquivalence (cmp' (rationalRealization.map jK).hom
      (rationalRealization.map pK).hom (aU KB) (realPt KB xB) hz') := by
  have := simplyConnected_rationalRealization KF xF hF0 hF1
  have := simplyConnected_rationalRealization KE (jK.app _ xF) hE0 hE1
  have := simplyConnected_rationalRealization KB xB hB0 hB1
  have hjb : (SSet.toTop.map jK).hom (realPt KF xF) = realPt KE (jK.app _ xF) :=
    realMap_base jK rfl
  refine weq_cmp' SQ (SSet.toTop.map jK).hom (SSet.toTop.map pK).hom
    (rationalRealization.map jK).hom (rationalRealization.map pK).hom
    (aU KF) (aU KE) (aU KB) (realPt KB xB) (realPt KF xF) hz hz'
    (rationalRealization_unit_natural jK).symm (rationalRealization_unit_natural pK) hfib
    ?_ (bijective_tens_rationalUnit KB xB hB0 hB1)
    (bijective_tens_rationalUnit KF xF hF0 hF1) ?_
    (isLocalMul_rationalCompletion KB xB hB0 hB1)
    (isLocalMul_rationalCompletion KF xF hF0 hF1)
  · intro x hx k
    rw [hx, hjb]
    exact bijective_tens_rationalUnit KE _ hE0 hE1 k
  · intro x hx k
    rw [hx, hjb]
    exact isLocalMul_rationalCompletion KE _ hE0 hE1 k

theorem rationalCompletion_zero_of_const {KF KE KB : SSet.{u}} [SSet.KanComplex KB]
    (jK : KF ⟶ KE) (pK : KE ⟶ KB) (xB : KB _⦋0⦌) (hc : jK ≫ pK = SSet.const xB) :
    (∀ z, (SSet.toTop.map pK).hom ((SSet.toTop.map jK).hom z) = realPt KB xB) ∧
      ∀ z, (rationalRealization.map pK).hom ((rationalRealization.map jK).hom z) =
        aU KB (realPt KB xB) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨(zero_of_const 2 jK pK xB hc).1, ?_⟩
  let v0 : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hy : (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB).app _ v0 = xB := by
    rw [SSet.const_app]
    change KB.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op xB = xB
    rw [show (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ from
      SimplexCategory.Hom.ext _ _ (by ext i; fin_cases i; rfl)]
    simp
  have hb := realMap_base (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB) hy
  have : Subsingleton (rationalRealization.obj (Δ[0] : SSet.{u})) :=
    StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.real_sub _
      (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.ratCompletion_sub _ lsub_pt)
      ((ratCompletionUnit (Δ[0] : SSet.{u})).app _ v0)
  intro z
  have e : (rationalRealization.map pK).hom ((rationalRealization.map jK).hom z) =
      (rationalRealization.map (jK ≫ pK)).hom z := by
    rw [Functor.map_comp]
    rfl
  rw [e, hc, const_factor, Functor.map_comp, TopCat.hom_comp, ContinuousMap.comp_apply]
  have hn := DFunLike.congr_fun
    (rationalRealization_unit_natural (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB))
    (realPt _ v0)
  simp only [ContinuousMap.comp_apply, hb] at hn
  exact (congrArg (rationalRealization.map (SSet.const xB : (Δ[0] : SSet.{u}) ⟶ KB)).hom
    (Subsingleton.elim _ _)).trans hn

theorem rationalCompletion_fibre_const {KF KE KB : SSet.{u}}
    [SSet.KanComplex KF] [SSet.KanComplex KE] [SSet.KanComplex KB]
    (jK : KF ⟶ KE) (pK : KE ⟶ KB) (xF : KF _⦋0⦌) (xB : KB _⦋0⦌)
    (hc : jK ≫ pK = SSet.const xB)
    (hF0 : Subsingleton KF.π₀) (hF1 : ∀ y, Subsingleton (KanCx.π KF 1 y))
    (hE0 : Subsingleton KE.π₀) (hE1 : ∀ y, Subsingleton (KanCx.π KE 1 y))
    (hB0 : Subsingleton KB.π₀) (hB1 : ∀ y, Subsingleton (KanCx.π KB 1 y))
    [SimplyConnectedSpace (SSet.toTop.obj KF)]
    [SimplyConnectedSpace (SSet.toTop.obj KE)]
    [SimplyConnectedSpace (SSet.toTop.obj KB)]
    (hfib : IsCubicalWeakEquivalence (cmp₀ (SSet.toTop.map jK).hom
      (SSet.toTop.map pK).hom (realPt KB xB) (rationalCompletion_zero_of_const jK pK xB hc).1)) :
    IsCubicalWeakEquivalence (cmp' (rationalRealization.map jK).hom
      (rationalRealization.map pK).hom (aU KB) (realPt KB xB)
      (rationalCompletion_zero_of_const jK pK xB hc).2) :=
  rationalCompletion_fibre jK pK xF xB hF0 hF1 hE0 hE1 hB0 hB1 _ _ hfib

end StableAdams.RankOneFiberDegree
