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
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.LocalizedZigzagSpan
import StableAdams.AlgebraicTopology.AdamsConjecture.ClassicalJ.CompactifiedGL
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


/-! ## Sectioned diagrams

The rigid subsets of the one-element pointed set are `{0}` and `{0, 1}`, with the inclusion and the
retraction between them. A diagram `D : RS 1 ⥤ SSet` is therefore a map `D {0, 1} ⟶ D {0}` with a
section: a sectioned fibration when the map is one. -/

section Diagram

/-- A map of sectioned unary diagrams that is a weak equivalence on the total space and on the base. -/
def SectionedDiagramWeak (D E : RS 1 ⥤ SSet.{1}) : Prop :=
  ∃ f : D ⟶ E, ∀ support, SSetW.IsWeakEquivalence (f.app support)

/-- Zigzags of weak equivalences of sectioned unary diagrams. -/
abbrev SectionedDiagramZigzag := Relation.EqvGen SectionedDiagramWeak

variable (J : Vec 1)

/-- The `p`-localized compactified Borel bundle of rank `J` with its section at infinity, as a
sectioned diagram: `(EGL_n(ℂ) ×_{GL_n(ℂ)} (ℂⁿ)⁺)_(p) ⇄ (BGL_n(ℂ))_(p)`. -/
def localizedBorelDiagram : RS 1 ⥤ SSet.{1} :=
  (borelDiagram J ⋙ SSet.uliftFunctor.{1, 0}) ⋙ FS p

local notation "ClassicalRow" => componentwisePLocalization p (StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex)

theorem localizedBorelDiagram_rf_pos (hpos : J ≠
    StableAdams.AlgebraicPermutativeCategories.GradedPermCat.zv (FinPt.of 1)) :
    SectionedDiagramZigzag (localizedBorelDiagram p J) ((RF.obj ClassicalRow).X.sec 1 J) := by
  let A := StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex
  obtain ⟨row, bundle, hspan⟩ := unary_row_borel_span J analyticBaseVertex hpos
  have left : SectionedDiagramWeak (glMayF J ⋙ FS p) (localizedBorelDiagram p J) :=
    ⟨Functor.whiskerRight bundle (FS p), fun T => weq_FS_map p _ (hspan T).2⟩
  have right : SectionedDiagramWeak (glMayF J ⋙ FS p) ((RF.obj ClassicalRow).X.sec 1 J) :=
    ⟨Functor.whiskerRight row (FS p) ≫ (fsSectionIso p A J).hom ≫
        rfSectionUnit (componentwisePLocalization p A) J,
      fun T => (weq_FS_map p _ (hspan T).1).comp
        ((SSetW.isWeakEquivalence_of_isIso ((fsSectionIso p A J).hom.app T)).comp
          (isEquiv_ηR (componentwisePLocalization p A) 1 J T))⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ left)) (.rel _ _ right)

/-- The unique map into a diagram of one-point simplicial sets. -/
private def toPointDiagram (D E : RS 1 ⥤ SSet.{1}) (hE : ∀ T, LSub (E.obj T))
    (vE : ∀ T, (E.obj T) _⦋0⦌) : D ⟶ E where
  app T :=
    haveI := AFS.isIso_toPt _ (hE T) (vE T)
    SSet.stdSimplex.isTerminalObj₀.from (D.obj T) ≫ inv (SSet.stdSimplex.isTerminalObj₀.from (E.obj T))
  naturality S T g := by
    have := AFS.isIso_toPt _ (hE T) (vE T)
    apply (cancel_mono (SSet.stdSimplex.isTerminalObj₀.from (E.obj T))).1
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem toPointDiagram_weak (D E : RS 1 ⥤ SSet.{1}) (hD : ∀ T, LSub (D.obj T))
    (vD : ∀ T, (D.obj T) _⦋0⦌) (hE : ∀ T, LSub (E.obj T)) (vE : ∀ T, (E.obj T) _⦋0⦌) (T : RS 1) :
    SSetW.IsWeakEquivalence ((toPointDiagram D E hE vE).app T) := by
  have := AFS.isIso_toPt _ (hE T) (vE T)
  have := AFS.isIso_toPt _ (hD T) (vD T)
  exact SSetW.isWeakEquivalence_of_isIso
    (SSet.stdSimplex.isTerminalObj₀.from (D.obj T) ≫ inv (SSet.stdSimplex.isTerminalObj₀.from (E.obj T)))

/-- Rank zero uses the point factor `X^0` of the paper's rigid fibration convention. -/
theorem localizedBorelDiagram_rf_zero :
    SectionedDiagramZigzag (localizedBorelDiagram p (zv (FinPt.of 1)))
      ((RF.obj ClassicalRow).X.sec 1 (zv (FinPt.of 1))) := by
  let zeroGrade := zv (FinPt.of 1)
  let A := StableAdams.ArithmeticFractureSquare.SerreLocal.AGL analyticBaseVertex
  let rigid : RS 1 ⥤ SSet.{1} := rigF (Iv zeroGrade) ⋙ SSet.uliftFunctor.{1, 0}
  have fromRigid : SectionedDiagramWeak (rigid ⋙ FS p) (localizedBorelDiagram p zeroGrade) :=
    ⟨Functor.whiskerRight (Functor.whiskerRight (borelChart zeroGrade).hom
        SSet.uliftFunctor.{1, 0}) (FS p),
      fun T => weq_FS_map p _ (SSetW.isWeakEquivalence_of_isIso
        (SSet.uliftFunctor.{1, 0}.map ((borelChart zeroGrade).app T).hom))⟩
  have middle : SectionedDiagramWeak (rigid ⋙ FS p) (A.X.sec 1 zeroGrade ⋙ FS p) :=
    ⟨Functor.whiskerRight (toPointDiagram rigid (A.X.sec 1 zeroGrade)
        (fun T => lsub_glDiskRigidSections_zero analyticBaseVertex zeroGrade rfl T)
        (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.glDiskRigidSections_top_vtx analyticBaseVertex 1 zeroGrade T)) (FS p),
      fun T => weq_FS_map p _ (toPointDiagram_weak rigid (A.X.sec 1 zeroGrade)
        (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.lsub_rigidGL_zero (Iv zeroGrade) (fun _ => rfl) (svF T.carrier))
        (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.rigidGL_vtx (Iv zeroGrade) (svF T.carrier))
        (fun T => lsub_glDiskRigidSections_zero analyticBaseVertex zeroGrade rfl T)
        (fun T => StableAdams.ArithmeticFractureSquare.FdCoord.glDiskRigidSections_top_vtx analyticBaseVertex 1 zeroGrade T) T)⟩
  have toRF : SectionedDiagramWeak (A.X.sec 1 zeroGrade ⋙ FS p)
      ((RF.obj ClassicalRow).X.sec 1 zeroGrade) :=
    ⟨(fsSectionIso p A zeroGrade).hom ≫ rfSectionUnit (componentwisePLocalization p A) zeroGrade,
      fun T => (SSetW.isWeakEquivalence_of_isIso ((fsSectionIso p A zeroGrade).hom.app T)).comp
        (isEquiv_ηR (componentwisePLocalization p A) 1 zeroGrade T)⟩
  exact .trans _ _ _ (.symm _ _ (.rel _ _ fromRigid)) (.trans _ _ _ (.rel _ _ middle) (.rel _ _ toRF))

/-- The rank-`J` sectioned fibration of the `p`-localized analytic `(𝒟, GL)` row is the
`p`-localized compactified Borel bundle, section included. -/
theorem localizedBorelDiagram_rf :
    SectionedDiagramZigzag (localizedBorelDiagram p J) ((RF.obj ClassicalRow).X.sec 1 J) := by
  by_cases hzero : J = zv (FinPt.of 1)
  · subst J
    exact localizedBorelDiagram_rf_zero p
  · exact localizedBorelDiagram_rf_pos p J hzero

/-- The map of rank-`J` sectioned diagrams induced by a map of `Γ`-spaces with rigid sections. -/
private def sectionMap {A B : RigSObj.{1}} (f : A ⟶ B) (J : Vec 1) : A.X.sec 1 J ⟶ B.X.sec 1 J where
  app S := (show RigSHom A.X B.X from f).φ 1 J S
  naturality _ _ g := (show RigSHom A.X B.X from f).φ_natural 1 J g

local notation "CompactifiedGL" => componentwisePLocalization p StableAdams.ArithmeticFractureSquare.Coherent.compactifiedGLRigidSections

/-- **The rank-`J` sectioned fibration of the `p`-localization of Example 3.14 is the `p`-localized
compactified Borel bundle**, section included. -/
theorem localizedBorelDiagram_compactifiedGL :
    SectionedDiagramZigzag (localizedBorelDiagram p J) ((RF.obj CompactifiedGL).X.sec 1 J) :=
  .trans _ _ _ (localizedBorelDiagram_rf p J)
    (.trans _ _ _
      (.symm _ _ (.rel _ _ ⟨sectionMap (RF.map (plObjMapExact p
          (StableAdams.ArithmeticFractureSquare.Coherent.ztWeakRowLeg analyticBaseVertex))) J,
        fun S => isEquiv_RF_map (plObjMapExact_isEquiv p _
          (StableAdams.ArithmeticFractureSquare.Coherent.ztWeakRowLeg_isEquiv analyticBaseVertex)) 1 J S⟩))
      (.rel _ _ ⟨sectionMap (RF.map (plObjMapExact p
          StableAdams.ArithmeticFractureSquare.Coherent.ztWeakSphereLeg)) J,
        fun S => isEquiv_RF_map (plObjMapExact_isEquiv p _
          StableAdams.ArithmeticFractureSquare.Coherent.ztWeakSphereLeg_isEquiv) 1 J S⟩))

end Diagram

/-! ## The classifier on the bar model -/

section BarClassifier

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (A : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (J : Vec 1) (S : RS 1)

/-- The classifier of the bar model commutes with the projections to the base. -/
theorem rigidDiagram_frameJ_square :
    (rigidDiagram (RF.obj A) X J).map (retr (zeroRS_le 1 S)) ≫ frameJ A X J (zeroRS 1) =
      frameJ A X J S ≫ ((mayRigSK (selfEqFixedSmash X)).sec 1 J).map (retr (zeroRS_le 1 S)) := by
  have hr : (retr (zeroRS_le 1 (zeroRS 1)) : zeroRS 1 ⟶ zeroRS 1) = 𝟙 _ := RigidSubset.hom_ext rfl
  have hz := frameBase_zero A X J
  rw [hr, ((mayRigSK (selfEqFixedSmash X)).sec 1 J).map_id, Category.comp_id] at hz
  rw [← hz, ← Category.assoc, frameBaseProj_rigidRetr]
  exact frameJ_square A X J S

/-- **The classifier of the bar model pulls the universal fibration back to the bar model.** -/
theorem rigidDiagram_frameJ_hc :
    IsHomotopyCartesian sSetFact (frameJ A X J (zeroRS 1))
      (((mayRigSK (selfEqFixedSmash X)).sec 1 J).map (retr (zeroRS_le 1 S)))
      ((rigidDiagram (RF.obj A) X J).map (retr (zeroRS_le 1 S))) (frameJ A X J S)
      (rigidDiagram_frameJ_square A X J S) := by
  have hr : (retr (zeroRS_le 1 (zeroRS 1)) : zeroRS 1 ⟶ zeroRS 1) = 𝟙 _ := RigidSubset.hom_ext rfl
  have hz := frameBase_zero A X J
  rw [hr, ((mayRigSK (selfEqFixedSmash X)).sec 1 J).map_id, Category.comp_id] at hz
  have : IsIso (frameBaseProj A X J (zeroRS 1)) :=
    ⟨⟨framePole A X J (zeroRS 1), frameZero_proj_pole A X J, framePole_proj A X J _⟩⟩
  let b := ((mayRigSK (selfEqFixedSmash X)).sec 1 J).map (retr (zeroRS_le 1 S))
  let m : hPullback sSetFact (frameJ A X J (zeroRS 1)) b ⟶ hPullback sSetFact (frameBaseJ A X J) b :=
    Limits.pullback.map _ _ _ _ (frameBaseProj A X J (zeroRS 1)) (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id, hz]) (by rw [Category.comp_id, Category.id_comp])
  have hm : comparison sSetFact (frameJ A X J (zeroRS 1)) b
      ((rigidDiagram (RF.obj A) X J).map (retr (zeroRS_le 1 S))) (frameJ A X J S)
      (rigidDiagram_frameJ_square A X J S) ≫ m =
      comparison sSetFact (frameBaseJ A X J) b (frameBaseProj A X J S) (frameJ A X J S)
        (frameJ_square A X J S) := by
    apply Limits.pullback.hom_ext
    · simp only [m, Category.assoc, Limits.pullback.lift_fst, comparison_fst_assoc, comparison_fst]
      exact frameBaseProj_rigidRetr A X J S
    · simp only [m, Category.assoc, Limits.pullback.lift_snd, comparison_snd,
        Category.comp_id]
  have hc := frameJ_square_hc A X J S
  rw [sSetIsHomotopyCartesian_iff] at hc ⊢
  have e : sSetComparison (frameJ A X J (zeroRS 1)) b
      ((rigidDiagram (RF.obj A) X J).map (retr (zeroRS_le 1 S))) (frameJ A X J S)
      (rigidDiagram_frameJ_square A X J S) =
      sSetComparison (frameBaseJ A X J) b (frameBaseProj A X J S) (frameJ A X J S)
        (frameJ_square A X J S) ≫ inv m := by
    rw [IsIso.eq_comp_inv]
    exact hm
  rw [e]
  exact hc.comp (SSetW.isWeakEquivalence_of_isIso (inv m))

end BarClassifier

/-! ## The unstable `J`, rank by rank -/

section Classical

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

local notation "CompactifiedGL" => componentwisePLocalization p StableAdams.ArithmeticFractureSquare.Coherent.compactifiedGLRigidSections
local notation "Sphere" => singularLocalTwoSphere p

/-- **The classifier of the `p`-localization of Example 3.14 classifies the `p`-localized compactified
Borel bundle, section included**, in every rank `grade`.

Write `E ⇄ B` for the rank-`grade` sectioned fibration of the `p`-localization of `BGL^top(ℂ, S)` of
Example 3.14, the diagram `(RF.obj CompactifiedGL).X.sec 1 grade`, and `Bar` for its two-sided bar
model `rigidDiagram (RF.obj CompactifiedGL) Sphere grade`, the diagram
`support ↦ B(X^support, G, P)` of Theorem A.3.

1. `E ⇄ B` is connected to the `p`-localized compactified Borel bundle
   `(EGL_n(ℂ) ×_{GL_n(ℂ)} (ℂⁿ)⁺)_(p) ⇄ (BGL_n(ℂ))_(p)` by a zigzag of maps of sectioned diagrams that
   are weak equivalences on the total space and on the base.
2. The bar evaluation `Bar ⟶ Sing |E ⇄ B|`, a map of sectioned diagrams, is a weak equivalence on the
   total space and on the base.
3. The classifier `frameJ`, which forgets the principal coefficient `P`, maps `Bar` to the universal
   sectioned fibration over the classifying space of self-equivalences of the `grade`-fold smash
   power of the `p`-local 2-sphere, and the square formed with the two projections to the base is
   homotopy cartesian. -/
def UnaryJClassifiesBorelBundle : Prop :=
  ∀ grade : Vec 1,
    SectionedDiagramZigzag (localizedBorelDiagram p grade) ((RF.obj CompactifiedGL).X.sec 1 grade) ∧
    (∀ support : RS 1,
      SSetW.IsWeakEquivalence ((rigidEvalNat (RF.obj CompactifiedGL) Sphere grade).app support)) ∧
    ∀ support : RS 1,
      ∃ w : (rigidDiagram (RF.obj CompactifiedGL) Sphere grade).map (retr (zeroRS_le 1 support)) ≫
            frameJ CompactifiedGL Sphere grade (zeroRS 1) =
          frameJ CompactifiedGL Sphere grade support ≫
            ((mayRigSK (selfEqFixedSmash Sphere)).sec 1 grade).map (retr (zeroRS_le 1 support)),
        IsHomotopyCartesian sSetFact (frameJ CompactifiedGL Sphere grade (zeroRS 1))
          (((mayRigSK (selfEqFixedSmash Sphere)).sec 1 grade).map (retr (zeroRS_le 1 support)))
          ((rigidDiagram (RF.obj CompactifiedGL) Sphere grade).map (retr (zeroRS_le 1 support)))
          (frameJ CompactifiedGL Sphere grade support) w

theorem unaryJClassifiesBorelBundle (q : ℕ) [Fact q.Prime] (hpq : p ≠ q) :
    UnaryJClassifiesBorelBundle p := fun grade =>
  ⟨localizedBorelDiagram_compactifiedGL p grade,
    fun support => rf_rigidEval_weak CompactifiedGL Sphere grade
      (isSectioned_reedyFibrant_compactifiedGL p q hpq) support,
    fun support => ⟨rigidDiagram_frameJ_square CompactifiedGL Sphere grade support,
      rigidDiagram_frameJ_hc CompactifiedGL Sphere grade support⟩⟩

end Classical

end StableAdams.PLocalStableAdamsConjecture
