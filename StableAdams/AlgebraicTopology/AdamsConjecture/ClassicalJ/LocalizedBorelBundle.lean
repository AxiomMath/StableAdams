module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.FiberFraming.BaseEvaluation
public import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.BorelConstruction
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLQuotientComparison
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Gradewise
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.LocalizedGLNonzeroGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.SectionVertex
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.QuotientUnit
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.LevelOne
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.LocalizedBGL
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ReedyReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.CBar StableAdams.SectionedFibrationClassification.FracQ
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.RankOneFiberDegree
open StableAdams.PLocalStableAdamsConjecture.UnaryRigidBorel
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open StableAdams.ArithmeticFractureSquare.SingularCounitTriad StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS (LSub)
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

/-- Weak arrows compare bundle projections by commuting squares that are weak at both ends. -/
def UnaryArrowWeak (A B : Arrow TopCat.{1}) : Prop :=
  ∃ f : A ⟶ B, IsWeakHomotopyEquivalence f.left.hom ∧ IsWeakHomotopyEquivalence f.right.hom

abbrev UnaryArrowZigzag := Relation.EqvGen UnaryArrowWeak

private theorem unaryArrowWeak_mk {E B E' B' : TopCat.{1}}
    {p : E ⟶ B} {q : E' ⟶ B'} (a : E ⟶ E') (b : B ⟶ B') (h : a ≫ q = p ≫ b)
    (ha : IsWeakHomotopyEquivalence a.hom) (hb : IsWeakHomotopyEquivalence b.hom) :
    UnaryArrowWeak (Arrow.mk p) (Arrow.mk q) :=
  ⟨Arrow.homMk a b h, ha, hb⟩

/-- The realized map from a unary support to the zero support. -/
def unarySectionArrow (D : RS 1 ⥤ SSet.{1}) (S : RS 1) : Arrow TopCat.{1} :=
  Arrow.mk (SSet.toTop.map (D.map (retr (zeroRS_le 1 S))))

theorem unarySectionArrow_weak {D E : RS 1 ⥤ SSet.{1}} (f : D ⟶ E)
    (hf : ∀ S, SSetW.IsWeakEquivalence (f.app S)) (S : RS 1) :
    UnaryArrowWeak (unarySectionArrow D S) (unarySectionArrow E S) :=
  unaryArrowWeak_mk (SSet.toTop.map (f.app S)) (SSet.toTop.map (f.app (zeroRS 1)))
    (by rw [← SSet.toTop.map_comp, ← SSet.toTop.map_comp, f.naturality])
    (hf S) (hf (zeroRS 1))

variable (p : ℕ) [Fact p.Prime]

private theorem weq_FS_map {V W : SSet.{1}} (f : V ⟶ W) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence ((FS p).map f) :=
  weq_pU_map p _ (weq_SR_map f hf)

private def rfSectionUnit (A : RigSObj.{1}) (J : Vec 1) :
    A.X.sec 1 J ⟶ (RF.obj A).X.sec 1 J where
  app S := (show RigSHom A.X (RF.obj A).X from ηR.app A).φ 1 J S
  naturality _ _ g := (show RigSHom A.X (RF.obj A).X from ηR.app A).φ_natural 1 J g

private def fsSectionIso (A : RigSObj.{1}) (J : Vec 1) :
    A.X.sec 1 J ⋙ FS p ≅ (componentwisePLocalization p A).X.sec 1 J :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by rfl)

variable (J : Vec 1) (S : RS 1)

/-- Literal compactified Borel arrow after applying the paper's degreewise localization model. -/
def localizedUnaryBorelArrow : Arrow TopCat.{1} :=
  unarySectionArrow ((borelDiagram J ⋙ SSet.uliftFunctor.{1, 0}) ⋙ FS p) S

theorem localizedUnaryBorelArrow_rf (hpos : J ≠
    StableAdams.AlgebraicPermutativeCategories.GradedPermCat.zv (FinPt.of 1)) :
    UnaryArrowZigzag (localizedUnaryBorelArrow p J S)
      (unarySectionArrow ((RF.obj (componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex))).X.sec 1 J) S) := by
  let A := StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex
  obtain ⟨row, bundle, hspan⟩ := unary_row_borel_span J analyticBaseVertex hpos
  have left := unarySectionArrow_weak (Functor.whiskerRight bundle (FS p))
    (fun T => weq_FS_map p _ (hspan T).2) S
  have right := unarySectionArrow_weak (Functor.whiskerRight row (FS p) ≫ (fsSectionIso p A J).hom ≫
      rfSectionUnit (componentwisePLocalization p A) J)
    (fun T => (weq_FS_map p _ (hspan T).1).comp
      ((SSetW.isWeakEquivalence_of_isIso ((fsSectionIso p A J).hom.app T)).comp
        (isEquiv_ηR (componentwisePLocalization p A) 1 J T))) S
  exact .trans _ _ _ (.symm _ _ (.rel _ _ left)) (.rel _ _ right)

private def unaryPointArrow : Arrow TopCat.{1} :=
  Arrow.mk (𝟙 (TopCat.of PUnit.{2}))

private theorem localizedSectionArrow_point (D : RS 1 ⥤ SSet.{1})
    (hD : ∀ T, LSub (D.obj T)) (vertex : ∀ T, (D.obj T) _⦋0⦌) :
    UnaryArrowWeak (unarySectionArrow (D ⋙ FS p) S) unaryPointArrow := by
  have sub (T : RS 1) :
      Subsingleton (SSet.toTop.obj ((D ⋙ FS p).obj T)) := by
    have : Subsingleton (SSet.toTop.obj (D.obj T)) := AFS.real_sub _ (hD T) (vertex T)
    have hSR : LSub (SR.obj (D.obj T)) := AFS.sing_sub (SSet.toTop.obj (D.obj T))
    obtain ⟨hFS, -⟩ := pU_point p _ hSR ((sSetTopAdj.unit.app _).app _ (vertex T))
    exact AFS.real_sub _ hFS (((ηFS p).app (D.obj T)).app _ (vertex T))
  let pointMap (T : RS 1) : SSet.toTop.obj ((D ⋙ FS p).obj T) ⟶ TopCat.of PUnit.{2} :=
    TopCat.ofHom (ContinuousMap.const _ PUnit.unit)
  have weak (T : RS 1) : IsWeakHomotopyEquivalence (pointMap T).hom := by
    have := sub T
    apply isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
    exact StableAdams.ConnectiveComplexKTheory.Principalization.isCubicalWeakEquivalence_of_subsingleton _ (.inl
      ⟨StableAdams.ArithmeticFractureSquare.ModP.vPt _ (((ηFS p).app (D.obj T)).app _ (vertex T))⟩)
  exact unaryArrowWeak_mk (pointMap S) (pointMap (zeroRS 1))
    (TopCat.hom_ext (ContinuousMap.ext fun _ => rfl)) (weak S) (weak (zeroRS 1))

/-- Rank zero uses the point factor `X^0` of the paper's rigid fibration convention. -/
theorem localizedUnaryBorelArrow_rf_zero :
    UnaryArrowZigzag (localizedUnaryBorelArrow p (zv (FinPt.of 1)) S)
      (unarySectionArrow ((RF.obj (componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex))).X.sec 1
        (zv (FinPt.of 1))) S) := by
  let zeroGrade := zv (FinPt.of 1)
  let A := StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex
  let rigid : RS 1 ⥤ SSet.{1} := rigF (Iv zeroGrade) ⋙ SSet.uliftFunctor.{1, 0}
  have fromRigid := unarySectionArrow_weak
    (Functor.whiskerRight (Functor.whiskerRight (borelChart zeroGrade).hom
      SSet.uliftFunctor.{1, 0}) (FS p))
    (fun T => weq_FS_map p _ (SSetW.isWeakEquivalence_of_isIso
      (SSet.uliftFunctor.{1, 0}.map ((borelChart zeroGrade).app T).hom))) S
  have borelPoint := localizedSectionArrow_point p S rigid
    (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.lsub_rigidGL_zero (Iv zeroGrade) (fun _ => rfl) (svF T.carrier))
    (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.rigidGL_vtx (Iv zeroGrade) (svF T.carrier))
  have rowPoint := localizedSectionArrow_point p S (A.X.sec 1 zeroGrade)
    (fun T => lsub_glDiskRigidSections_zero analyticBaseVertex zeroGrade rfl T)
    (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.glDiskRigidSections_top_vtx analyticBaseVertex 1 zeroGrade T)
  have toRF := unarySectionArrow_weak
    ((fsSectionIso p A zeroGrade).hom ≫ rfSectionUnit (componentwisePLocalization p A) zeroGrade)
    (fun T => (SSetW.isWeakEquivalence_of_isIso ((fsSectionIso p A zeroGrade).hom.app T)).comp
      (isEquiv_ηR (componentwisePLocalization p A) 1 zeroGrade T)) S
  exact .trans _ _ _ (.symm _ _ (.rel _ _ fromRigid))
    (.trans _ _ _ (.rel _ _ borelPoint)
      (.trans _ _ _ (.symm _ _ (.rel _ _ rowPoint)) (.rel _ _ toRF)))

section Frame

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (grade : Vec 1) (support : RS 1)

local notation "MayProj" => ((mayRigSK (selfEqFixedSmash X)).sec 1 grade).map (retr (zeroRS_le 1 support))

/-- The actual corrected-bar projection used by the frame classifier. -/
def unaryFrameArrow : Arrow TopCat.{1} :=
  Arrow.mk (SSet.toTop.map (frameBaseProj A X grade support))

/-- The pullback of the universal May fibration along the actual forward classifying map. -/
def unaryClassifiedArrow : Arrow TopCat.{1} :=
  Arrow.mk (TopCat.ofHom (hPbFst (rz (frameBaseJ A X grade)) (rz MayProj)))

theorem unaryFrameArrow_classified :
    UnaryArrowWeak (unaryFrameArrow A X grade support) (unaryClassifiedArrow A X grade support) := by
  let compare := ordComparison (rz (frameBaseProj A X grade support)) (rz MayProj)
    (rz (frameJ A X grade support)) (rz (frameBaseJ A X grade))
    (rz_w _ _ _ _ (frameJ_square A X grade support))
  have hcompare : IsWeakHomotopyEquivalence compare :=
    (isHomotopyCartesian_iff_realized _ _ _ _ (frameJ_square A X grade support)).1
      (frameJ_square_hc A X grade support)
  exact unaryArrowWeak_mk (TopCat.ofHom compare) (𝟙 _) rfl hcompare IsWeakHomotopyEquivalence.id

theorem unaryFrameArrow_rf (hR : IsSectioned X (RF.obj A)) :
    UnaryArrowWeak (unaryFrameArrow A X grade support)
      (unarySectionArrow ((RF.obj A).X.sec 1 grade) support) := by
  have side (T : RS 1) : IsCubicalWeakEquivalence (frameEvalTop A X grade T).hom :=
    (isCubicalWeakEquivalence_counit _).comp (cubical_of_weq _ (rf_rigidEval_weak A X grade hR T))
  have : IsIso (framePole A X grade (zeroRS 1)) :=
    ⟨⟨frameBaseProj A X grade (zeroRS 1), framePole_proj A X grade _, frameZero_proj_pole A X grade⟩⟩
  have base : IsCubicalWeakEquivalence (frameBaseEvalTop A X grade).hom :=
    (side (zeroRS 1)).comp (cubical_of_weq _ (SSetW.isWeakEquivalence_of_isIso _))
  refine unaryArrowWeak_mk (frameEvalTop A X grade support) (frameBaseEvalTop A X grade)
    (TopCat.hom_ext (frameEvalTop_proj A X grade support))
    (isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence (side support))
    (isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence base)

omit support in
theorem frameBaseJ_eq_zeroMayClassifierGrade :
    frameBaseJ A X grade = framePole A X grade (zeroRS 1) ≫ zeroMayClassifierGrade (RF.obj A) X grade := by
  rw [zeroMayClassifierGrade_eq_frameJ]
  have hr : (retr (zeroRS_le 1 (zeroRS 1)) : zeroRS 1 ⟶ zeroRS 1) = 𝟙 _ :=
    RigidSubset.hom_ext rfl
  have hs := frameBase_zero A X grade
  rw [hr, ((mayRigSK (selfEqFixedSmash X)).sec 1 grade).map_id, Category.comp_id] at hs
  rw [← hs, ← Category.assoc, framePole_proj, Category.id_comp]

end Frame

section Classical

local notation "ClassicalRow" => componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex)
local notation "Sphere" => singularLocalTwoSphere p

/-- Positive-rank level-one comparison: the actual unary classifying map pulls back the
universal May bundle to the localized compactified Borel bundle, up to weak maps of arrows. -/
def ClassicalUnaryJPositive : Prop :=
  ∀ (grade : Vec 1), grade ≠ StableAdams.AlgebraicPermutativeCategories.GradedPermCat.zv (FinPt.of 1) →
    ∀ (support : RS 1),
      UnaryArrowZigzag (localizedUnaryBorelArrow p grade support)
        (unaryClassifiedArrow ClassicalRow Sphere grade support) ∧
      frameBaseJ ClassicalRow Sphere grade =
        framePole ClassicalRow Sphere grade (zeroRS 1) ≫
          zeroMayClassifierGrade (RF.obj ClassicalRow) Sphere grade

theorem classicalUnaryJPositive (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) :
    ClassicalUnaryJPositive p := by
  intro grade hpos support
  have hR := isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
  refine ⟨.trans _ _ _ (localizedUnaryBorelArrow_rf p grade support hpos) ?_,
    frameBaseJ_eq_zeroMayClassifierGrade ClassicalRow Sphere grade⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ (unaryFrameArrow_rf ClassicalRow Sphere grade support hR)))
    (.rel _ _ (unaryFrameArrow_classified ClassicalRow Sphere grade support))

/-- The literal unary May classifier of the localized compactified Borel bundle in every grade,
including the paper's point convention at rank zero. -/
def UnaryJIsBorelClassifier : Prop :=
  ∀ (grade : Vec 1) (support : RS 1),
    UnaryArrowZigzag (localizedUnaryBorelArrow p grade support)
      (unaryClassifiedArrow ClassicalRow Sphere grade support) ∧
    frameBaseJ ClassicalRow Sphere grade =
      framePole ClassicalRow Sphere grade (zeroRS 1) ≫
        zeroMayClassifierGrade (RF.obj ClassicalRow) Sphere grade

theorem classicalUnaryJ (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) : UnaryJIsBorelClassifier p := by
  intro grade support
  by_cases hzero : grade = zv (FinPt.of 1)
  · subst grade
    have hR := isSectioned_reedyFibrant_localizedBGL p q hpq (isSectioned_reedyFibrant_arithmeticFractureBGL p q hpq)
    refine ⟨.trans _ _ _ (localizedUnaryBorelArrow_rf_zero p support) ?_,
      frameBaseJ_eq_zeroMayClassifierGrade ClassicalRow Sphere _⟩
    exact .trans _ _ _
      (.symm _ _ (.rel _ _ (unaryFrameArrow_rf ClassicalRow Sphere _ support hR)))
      (.rel _ _ (unaryFrameArrow_classified ClassicalRow Sphere _ support))
  · exact classicalUnaryJPositive p q hpq grade hzero support

end Classical

end StableAdams.PLocalStableAdamsConjecture
