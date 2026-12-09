module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.AnalyticInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticComposition
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.SphereFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.CoordinateInclusion
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.AnalyticPowerMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.FieldPoints.TopologicalSpherePower
import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneFiber.FullSupportSection
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.SphereModel
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet StableAdams.SectionedFibrationClassification.ContArrowFunctor.nerveMap StableAdams.AlgebraicPermutativeCategories.realizedData StableAdams.SectionedFibrationClassification.KBar.KArrowCat.internalNerve

/-!
# The identity-label sphere fibre and its analytic power

The support coordinates are inserted with identity labels in the analytic
bar and identity in its regular comparison factor.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneReal StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFull
open StableAdams.ArithmeticFractureSquare.PointNerve

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- Include the support sphere product over the identity labels of the literal
analytic nerve, with the regular factor at its unit. -/
def analyticSphereProductIncl : anSphXG fixedSN J S ⟶ topDiag (anAct J S) :=
  topProdLift (fibIncl (anSphAct J S))
    (constPt (KHsn J) _ ≫ fibIncl (anRegAct J)) ≫ (anActSplitIso J S).inv

/-- The actual coordinate power. Rank zero has the identity map. -/
def analyticSphereCoordinatePower (q : ℕ) : (r : ℕ) →
    anXiS fixedSN r ⟶ anXiS fixedSN r
  | 0 => 𝟙 _
  | m + 1 => powTopSK q (m + 1)

/-- The power on each indicated sphere coordinate. -/
def analyticSphereProductPower (q : ℕ) : anSphXG fixedSN J S ⟶ anSphXG fixedSN J S where
  app s := TopCat.ofHom ⟨fun z i => (analyticSphereCoordinatePower q (J (sEnum S i))).app s (z i),
    continuous_pi fun i => ((analyticSphereCoordinatePower q (J (sEnum S i))).app s).hom.continuous.comp
      (continuous_apply i)⟩
  naturality _ _ α := ConcreteCategory.hom_ext _ _ fun z => funext fun i =>
    ConcreteCategory.congr_hom ((analyticSphereCoordinatePower q (J (sEnum S i))).naturality α) (z i)

private theorem analyticSphereProductIncl_obj (s : SimplexCategoryᵒᵖ)
    (z : (anSphXG fixedSN J S).obj s) :
    oisPtHomeo J S s (((analyticSphereProductIncl J S).app s z).1) = (z, 1) := by
  change oisPtHomeo J S s ((oisPtHomeo J S s).symm (z, 1)) = _
  exact (oisPtHomeo J S s).apply_symm_apply _

private theorem analyticSphereProductIncl_labels (s : SimplexCategoryᵒᵖ)
    (z : (anSphXG fixedSN J S).obj s) :
    ((analyticSphereProductIncl J S).app s z).2 = fun _ => 1 := by
  change (fun _ => (kiPt J).symm (1, 1)) = _
  funext j
  exact (kiPt J).symm_apply_eq.2 (kiPt_one J).symm

private theorem analyticSphereProductIncl_model (s : SimplexCategoryᵒᵖ)
    (z : (anSphXG fixedSN J S).obj s) :
    (Θ J S).ptDiagHom.app s ((analyticSphereProductIncl J S).app s z) =
      ((fun i => pX _ s (z i), 1), fun _ => 1) := by
  change ((pO J S s (((analyticSphereProductIncl J S).app s z).1)),
      fun j => pK J (((analyticSphereProductIncl J S).app s z).2 j)) = _
  unfold pO
  rw [analyticSphereProductIncl_obj, analyticSphereProductIncl_labels]
  exact Prod.ext (Prod.ext rfl (map_one _)) (funext fun _ => map_one _)

private theorem pX_powTopSK (q : ℕ) (r : ℕ) (hr : 0 < r) (s : SimplexCategoryᵒᵖ)
    (z : fixedSN.XP r s) :
    pX r s ((analyticSphereCoordinatePower q r).app s z) = mLabU (powMonoidHom q) r s (pX r s z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [pX_eq, pX_eq]
  change (powTopHomeo s.unop m).symm
      (powTopHomeo s.unop m (powLab (m + 1) (powMonoidHom q) ((powTopHomeo s.unop m).symm z))) = _
  rw [Homeomorph.symm_apply_apply]
  rfl

/-- The literal analytic Adams map acts on the identity-label fibre by the
coordinatewise powers whenever the indicated support ranks are positive. -/
theorem analyticSphereProductIncl_psi (q : ℕ) (hq : 0 < q)
    (hS : ∀ i : Fin S.card, 0 < J (sEnum S i)) :
    analyticSphereProductIncl J S ≫ psiAnTop q hq J S =
      analyticSphereProductPower J S q ≫ analyticSphereProductIncl J S := by
  apply NatTrans.ext
  funext s
  apply ConcreteCategory.hom_ext
  intro z
  let e := ΘIso J S
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app s)).injective
  have h := congrFun (congrArg (fun f => (f.app s : _ → _)) (psiAnTop_coord q hq J S))
    ((analyticSphereProductIncl J S).app s z)
  change (Θ J S).ptDiagHom.app s ((psiAnTop q hq J S).app s
    ((analyticSphereProductIncl J S).app s z)) =
      (uCoord (powMonoidHom q) J S).ptDiagHom.app s
        ((Θ J S).ptDiagHom.app s ((analyticSphereProductIncl J S).app s z)) at h
  change (Θ J S).ptDiagHom.app s ((psiAnTop q hq J S).app s
    ((analyticSphereProductIncl J S).app s z)) =
      (Θ J S).ptDiagHom.app s ((analyticSphereProductIncl J S).app s
        ((analyticSphereProductPower J S q).app s z))
  rw [h, analyticSphereProductIncl_model, analyticSphereProductIncl_model]
  change ((fun i => mLabU (powMonoidHom q) _ s (pX _ s (z i)),
      fun j => normalizerMap (powMonoidHom q) (1 : Normalizer _ ℂˣ)),
      fun _ => kLabU (F := ℂ) (powMonoidHom q) J 1) =
    ((fun i => pX _ s ((analyticSphereCoordinatePower q (J (sEnum S i))).app s (z i)), 1), fun _ => 1)
  exact Prod.ext (Prod.ext
    (funext fun i => (pX_powTopSK q _ (hS i) s (z i)).symm)
    (funext fun _ => map_one _)) (funext fun _ => map_one _)

/-- The identity-label fibre insertion into the actual uncollapsed rigid
section. -/
def analyticSphereProductInclE0an :
    diagSing (anSphXG fixedSN J S) ⟶ E0an.obj (rigC PZ CT hRT J S) :=
  diagSingMap (analyticSphereProductIncl J S) ≫ (anSecIso J S).inv

theorem analyticSphereProductInclE0an_psi (q : ℕ) (hq : 0 < q)
    (hS : ∀ i : Fin S.card, 0 < J (sEnum S i)) :
    analyticSphereProductInclE0an J S ≫ E0an.map (homRCC CT hRT hRT (psiSNHom q hq) J S) =
      diagSingMap (analyticSphereProductPower J S q) ≫ analyticSphereProductInclE0an J S := by
  let e := anSecIso J S
  have hs : E0an.map (homRCC CT hRT hRT (psiSNHom q hq) J S) ≫ e.hom =
      e.hom ≫ diagSingMap (psiAnTop q hq J S) := psiAnTop_sec q hq J S
  change (diagSingMap (analyticSphereProductIncl J S) ≫ e.inv) ≫ _ =
    diagSingMap (analyticSphereProductPower J S q) ≫
      diagSingMap (analyticSphereProductIncl J S) ≫ e.inv
  apply (cancel_mono e.hom).mp
  simp only [Category.assoc, hs, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← dsm_comp, ← dsm_comp, analyticSphereProductIncl_psi J S q hq hS]

end StableAdams.ArithmeticFractureSquare.PointNerve
