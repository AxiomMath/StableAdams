module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.SectionMapRigidLift
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `GL` May→row bridge is an equivalence

* `isIso_sdiag_frCastF`, `isIso_sdiag_frCast2`, **`isIso_glPsi`**: the May side `glPsi` of the
  bridge is an isomorphism (grade/support transports and `psiSec`, built from
  `isIso_realRigidK_nerve`);
* `subsingleton_YP`, `subsingleton_MP`, `subsingleton_level`, **`dsub_glNerve_zero`**: at the zero grade the
  realized rigid action category `|O_0|_{up S} ⋊ GL_0` has one object and one arrow (`fibSHomeo`,
  `subsingleton_X_zero`, `subsingleton_G_zero`, `subsingleton_unitsV_of_gradeSum_eq_zero`), so its singular nerve
  has one simplex in every degree;
* `glVtx`: the vertex of that nerve at the rigid basepoint `(pt, 1)`;
* **`weq_glSec`**: every section map `glSec eT n I S` is a weak equivalence — at a positive grade by
  `weq_glMayToTop`, `isWeakEquivalence_ulift` and `collπ_eq_inv`; at the zero grade because source and collapse are
  both levelwise one point with a vertex (`weq_of_dsub_dsub`, `dsub_collapse_true`);
* **`isEquiv_betaGL`**: `RigSObj.IsEquiv (betaGL eT)`.
-/

open CategoryTheory Simplicial StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset
  StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Casts

variable {Q : GradedTPC.{0}} (hC : Q.ConstantSymmetry) (hpt : PointedLabels Q) {n : ℕ}

theorem isIso_sdiag_frCastF {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0) :
    IsIso (sdiag.map (frCastF hC hpt e S).nerveMap) := by
  subst e
  rw [show (frCastF hC hpt (rfl : G = G) S).nerveMap = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  infer_instance

theorem isIso_sdiag_frCast2 {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S') :
    IsIso (sdiag.map (frCast2 hC hpt hJ hS).nerveMap) := by
  subst hJ hS
  rw [show (frCast2 hC hpt (rfl : J = J) (rfl : S = S)).nerveMap = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  infer_instance

end Casts

set_option maxHeartbeats 4000000 in
/-- **The May side of the `GL` bridge is an isomorphism.** -/
theorem isIso_glPsi (n : ℕ) (I : Vec n) (S : RS n) : IsIso (glPsi n I S) := by
  unfold glPsi psiSec
  refine IsIso.comp_isIso'
    (isIso_sdiag_frCastF realizedDGL_constSym realizedDGL_pointedLabels (toNG_eq_extGrade I) S)
    (IsIso.comp_isIso' (isIso_sdiag_frCast2 realizedDGL_constSym realizedDGL_pointedLabels
      (rfl : gradeOf (vecI I) = gradeOf (vecI I)) (up_nz S).symm)
    (IsIso.comp_isIso' (Iso.isIso_hom _) ?_))
  exact @IsIso.inv_isIso _ _ _ _ _ (isIso_realRigidK_nerve dglBlock dglGroupConds (vecI I)
    (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels (up (nz S.carrier)) (whY_realizedDGL n _)
    (whM_realizedDGL n _))

section Zero

variable (Q : GradedTPC.{0}) (n : ℕ) (J : JJ n → ℕ) (hJ : ∀ t, J t = 0)

include hJ in
theorem gradeSum_extGrade_zero (T : RigidSubset (Fin (n + 1)) 0) : gradeSum (extGrade J) T = 0 := by
  unfold gradeSum
  refine Finset.sum_eq_zero fun t _ => ?_
  show (if h : t = 0 then 0 else J ⟨t, h⟩) = 0
  split_ifs
  · rfl
  · exact hJ _

include hJ in
theorem subsingleton_GPlus : Subsingleton (GPlus Q.G (extGrade J)) := by
  haveI := Q.subsingleton_G_zero
  haveI : ∀ T : HigherSubsets n, Subsingleton (UnitsV (Q.G (gradeSum (extGrade J) T.1))) := fun T =>
    subsingleton_unitsV_of_gradeSum_eq_zero (G := Q.G) (extGrade J) (gradeSum_extGrade_zero n J hJ T.1)
  exact inferInstanceAs (Subsingleton (∀ T : HigherSubsets n, UnitsV (Q.G (gradeSum (extGrade J) T.1))))

include hJ in
theorem subsingleton_YP : Subsingleton (YP Q n J) := by
  haveI : ∀ t, Subsingleton (Q.X (J t)) := fun t => by rw [hJ t]; exact Q.subsingleton_X_zero
  haveI := subsingleton_GPlus Q n J hJ
  haveI : Subsingleton (KPi fun t : JJ n => Q.X (J t)) := inferInstanceAs (Subsingleton (∀ t, Q.X (J t)))
  exact inferInstanceAs (Subsingleton ((KPi fun t : JJ n => Q.X (J t)) × GPlus Q.G (extGrade J)))

include hJ in
theorem subsingleton_MP : Subsingleton (MP Q n J) := by
  haveI : ∀ t, Subsingleton (Q.G (J t)) := fun t => by rw [hJ t]; exact Q.subsingleton_G_zero
  haveI := subsingleton_GPlus Q n J hJ
  haveI : Subsingleton (KPi fun t : JJ n => Q.G (J t)) := inferInstanceAs (Subsingleton (∀ t, Q.G (J t)))
  exact inferInstanceAs (Subsingleton ((KPi fun t : JJ n => Q.G (J t)) × GPlus Q.G (extGrade J)))

include hJ in
theorem subsingleton_YS (S : RigidSubset (Fin (n + 1)) 0) : Subsingleton (YS Q n J S) := by
  haveI := subsingleton_YP Q n J hJ
  exact inferInstanceAs (Subsingleton {y : YP Q n J // RigidY Q n J S y})

end Zero

/-- A level of the internal nerve of an internal category with one object and one arrow is a point. -/
theorem subsingleton_level (A : ContArrowCat.{0}) (hO : Subsingleton A.Ob) (hM : Subsingleton A.Mor) (k : ℕ) :
    Subsingleton (A.Level k) :=
  ⟨fun F G => A.coords_injective k (Prod.ext (funext fun _ => Subsingleton.elim _ _)
    (funext fun _ => Subsingleton.elim _ _))⟩

/-- The singular diagonal of a simplicial space with one-point levels has one simplex in every degree. -/
theorem dsub_diag_singBis (Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}) (h : ∀ k, Subsingleton (Z.obj k)) :
    DSub (diag.obj (StableAdams.SimplicialSpaceRealization.singBis Z)) := fun k => by
  change Subsingleton ((TopCat.toSSet.obj (Z.obj k)).obj k)
  haveI := h k
  exact @Equiv.subsingleton _ _ (TopCat.toSSetObjEquiv (Z.obj k) k)
    ⟨fun f g => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

theorem gradeOf_vecI_zv (n : ℕ) (t : JJ n) : gradeOf (vecI (zv (FinPt.of n))) t = 0 := rfl

/-- **At the zero grade the realized rigid action nerve of `(𝒟, GL)` is levelwise a point.** -/
theorem dsub_glNerve_zero (n : ℕ) (S : RS n) :
    DSub (diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n (zv (FinPt.of n)) S))) := by
  refine dsub_diag_singBis _ fun k => ?_
  haveI := subsingleton_YS (dglBlock.RR dglGroupConds) (FinPt.of n).n _ (gradeOf_vecI_zv n) (up (nz S.carrier))
  have hO : Subsingleton (OIQS dglBlock dglGroupConds (vecI (zv (FinPt.of n))) (up (nz S.carrier))) :=
    (fibSHomeo dglBlock dglGroupConds (vecI (zv (FinPt.of n))) (up (nz S.carrier))).injective.subsingleton
  haveI := hO
  haveI : Subsingleton (MJ dglBlock dglGroupConds (vecI (zv (FinPt.of n)))) :=
    subsingleton_MP (dglBlock.RR dglGroupConds) (FinPt.of n).n _ (gradeOf_vecI_zv n)
  exact subsingleton_level _ hO
    (inferInstanceAs (Subsingleton (OIQS dglBlock dglGroupConds (vecI (zv (FinPt.of n))) (up (nz S.carrier)) ×
      MJ dglBlock dglGroupConds (vecI (zv (FinPt.of n)))))) _

/-- The rigid basepoint `(pt, 1)` of the `S`-rigid coordinate object space. -/
def ysBase (Q : GradedTPC.{0}) (n : ℕ) (J : JJ n → ℕ) (S : RigidSubset (Fin (n + 1)) 0) : YS Q n J S :=
  (⟨show YP Q n J from (show (∀ t : JJ n, Q.X (J t)) × (∀ T : HigherSubsets n, UnitsV (Q.G (gradeSum (extGrade J) T.1)))
      from (fun t => Q.pt (J t), fun _ => 1)), fun _ _ => rfl⟩ : {y : YP Q n J // RigidY Q n J S y})

/-- **The basepoint vertex** of the realized rigid action nerve of `(𝒟, GL)`. -/
def glVtx (n : ℕ) (I : Vec n) (S : RS n) : (diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n I S))) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv ((glNerve n I S).obj (op ⦋0⦌)) (op ⦋0⦌)).symm
    (ContinuousMap.const _ ((realActS dglBlock dglGroupConds (vecI I) (fun _ _ => realizedDGL_vui _)
      realizedDGL_pointedLabels (up (nz S.carrier)) (whY_realizedDGL n _) (whM_realizedDGL n _)).levelHomeomorph 0
      |>.symm (show OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) ×
          (Fin 0 → MJ dglBlock dglGroupConds (vecI I)) from
        ((fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).symm
          (ysBase (dglBlock.RR dglGroupConds) n (gradeOf (vecI I)) (up (nz S.carrier))), fun i => i.elim0))))

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

set_option maxHeartbeats 4000000 in
/-- **Every section map of the `GL` bridge is a weak equivalence.** -/
theorem weq_glSec (n : ℕ) (I : Vec n) (S : RS n) : SSetW.IsWeakEquivalence (glSec eT n I S) := by
  have hψ := isIso_glPsi n I S
  by_cases hc : I = zv (FinPt.of n)
  · subst hc
    have e : glSec eT n (zv (FinPt.of n)) S = SSet.uliftFunctor.{1, 0}.map (glPsi n _ S) ≫
        (SSet.uliftFunctor.{1, 0}.map (glMayToTop n _ S) ≫ collπ _ _) := by
      unfold glSec
      rw [CategoryTheory.Functor.map_comp]
      exact Category.assoc _ _ _
    rw [e]
    refine (@SSetW.isWeakEquivalence_of_isIso _ _ _ (Functor.map_isIso _ _)).comp ?_
    have hA := dsub_glNerve_zero n S
    have hU : DSub (SSet.uliftFunctor.{1, 0}.obj
        (diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n (zv (FinPt.of n)) S)))) := fun k => by
      haveI := hA k
      exact inferInstanceAs (Subsingleton (ULift _))
    exact weq_of_dsub_dsub hU (dsub_collapse_true rfl _) (ULift.up (glVtx n _ S))
      ((SSet.uliftFunctor.{1, 0}.map (glMayToTop n _ S) ≫ collπ _ _).app _ (ULift.up (glVtx n _ S))) _
  · unfold glSec
    rw [collπ_eq_inv hc]
    exact (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _
      ((@SSetW.isWeakEquivalence_of_isIso _ _ _ hψ).comp (weq_glMayToTop n I S))).comp
      (@SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv _))

/-- **The `GL` May→row bridge is an equivalence of Γ-spaces with rigid sections.** -/
theorem isEquiv_betaGL : RigSObj.IsEquiv (betaGL eT) := fun n I S => weq_glSec eT n I S

end StableAdams.ArithmeticFractureSquare.Coherent
