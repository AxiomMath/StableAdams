module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.HigherStageInjective
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.SimplyConnected
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Objectwise
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.EdgePath
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Closing paths in the replaced fracture base

At rank one the zero section is the grading fibre. Reedy fibrancy and the connectivity of the
retained Adams ladder give closing simplices whose realizations represent all endpoint-relative
closing paths at the chosen vertex.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureZero

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureClose

universe u

private def pathOfSimplex {K : SSet.{u}} {a b : K _⦋0⦌} (c : K.Edge a b) :
    Path (vertex a) (vertex b) :=
  let η := sSetTopAdj.unit.app K
  (SingularEdges.pathOfEdge (η.app (op ⦋1⦌) c.edge)).cast
    (congrArg TopCat.toSSetObj₀Equiv (c.map η).src_eq).symm
    (congrArg TopCat.toSSetObj₀Equiv (c.map η).tgt_eq).symm

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "D" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "Xr" => X₁ p E eP eS eE e₁ e₃
local notation "fX" => f₁ p E eP eS eE e₁ e₃

/-- The rank-one grading fibre of the replaced fracture base is Kan. -/
theorem rankOne_kan : SSet.KanComplex Xr := by
  let F := (Constr.RF.obj D).X.sec 1 rankOne
  let t : IsTerminal ((⊤_ (RS 1 ⥤ SSet.{1})).obj (zeroRS 1)) :=
    IsTerminal.isTerminalObj ((evaluation (RS 1) SSet.{1}).obj (zeroRS 1)) _ terminalIsTerminal
  let : SSet.KanComplex (F.obj (zeroRS 1)) :=
    (StableAdams.SectionedFibrationClassification.KanLim.kanComplex_iff_of_isTerminal ((terminal.from F).app (zeroRS 1)) t).2
      (kan_zero_of_reedyFib 1 F (Constr.R_reedy_fibrant D 1 rankOne))
  exact StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso (Constr.zSecIso (Constr.RF.obj D) 1 rankOne)

/-- The realization of a closing simplex follows the affine edge from the Adams image back to
 the original vertex. -/
def closingPath (x : (Xr).obj (op ⦋0⦌)) (c : (Xr).Edge ((fX).app (op ⦋0⦌) x) x) :
    Path (vertex ((fX).app (op ⦋0⦌) x)) (vertex x) := pathOfSimplex c

/-- Evaluation along the positively parametrized topological simplex. -/
theorem closingPath_apply (x : (Xr).obj (op ⦋0⦌)) (c : (Xr).Edge ((fX).app (op ⦋0⦌) x) x)
    (t : unitInterval) :
    closingPath p E eP eS eE e₁ e₃ x c t =
      simplex c.edge (stdSimplexHomeomorphUnitInterval.symm t) := by
  have h : Convexity.StdSimplex.homeomorphI.symm t =
      (Convexity.StdSimplex.toStdSimplexSet _).symm (stdSimplexHomeomorphUnitInterval.symm t) := by
    rw [Homeomorph.symm_apply_eq, Convexity.StdSimplex.homeomorphI_toStdSimplexSet_symm,
      Homeomorph.apply_symm_apply]
  exact congrArg (TopCat.toSSetObjEquiv _ _ ((sSetTopAdj.unit.app _).app (op ⦋1⦌) c.edge)) h

variable
  (eS₁ eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (hαG : AlphaWeak p _ goodFactors_DGL) (hpq : p ≠ q)
  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))
  (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0})))

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT

/-- The realized rank-one fibre of the replaced fracture base is simply connected. -/
theorem rankOne_simplyConnected : SimplyConnectedSpace (SSet.toTop.obj Xr) :=
  let e := TopCat.homeoOfIso (SSet.toTop.mapIso (Constr.zSecIso (Constr.RF.obj D) 1 rankOne))
  e.toHomotopyEquiv.simplyConnectedSpace_iff.1
    (RankOneSC.sc_RF_afs p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃
      e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT rankOne (zeroRS 1))

/-- The actual rank-one grade is inhabited, not just the rank-zero pointed grade. -/
theorem exists_rankOne_vertex : Nonempty ((Xr).obj (op ⦋0⦌)) := by
  let := rankOne_simplyConnected p E eP eS eE e₁ e₃ eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃
    eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  obtain ⟨z⟩ := (inferInstance : Nonempty (SSet.toTop.obj Xr))
  obtain ⟨x, -⟩ := exists_joined_vertex z
  exact ⟨x⟩

/-- Every vertex of rank one has a closing simplex in the actual Adams direction. -/
theorem exists_closing (x : (Xr).obj (op ⦋0⦌)) :
    Nonempty ((Xr).Edge ((fX).app (op ⦋0⦌) x) x) := by
  let := rankOne_kan p E eP eS eE e₁ e₃
  let := rankOne_simplyConnected p E eP eS eE e₁ e₃ eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃
    eR₁ eR eR₃ e0 eT hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT
  obtain ⟨s, hs, ht⟩ := StableAdams.ArithmeticFractureSquare.BKCompleteness.StageTwo.exists_edge_of_subsingleton_π₀
    (PlTop.pi01_of_sc Xr).1 ((fX).app (op ⦋0⦌) x) x
  exact ⟨SSet.Edge.mk s hs ht⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureClose
