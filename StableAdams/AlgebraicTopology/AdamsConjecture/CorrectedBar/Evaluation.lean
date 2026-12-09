module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.MonoidBarContraction
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.Naturality
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionRestriction
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Map
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.TwoSidedBar
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual evaluation of the corrected coefficient bar

For a rigid section `S`:

* `evalFun`: `((v, h), p) ↦ p_S(v|_S)`, the actual evaluation of the unchanged moving point `p` at the rigid point
  `v|_S` (`restrictPoint`); `evalFun_act`: it is invariant along every arrow of the auxiliary two-sided bar
  (`restrictPoint_actV`, the original monoid action `g · p = p ∘ g`);
* **`evalFunctor I S`**: the evaluation as a continuous internal functor `B(V_I × H_I^±, M^I × H_I^±, P_I) → E_I(S)`
  (the discrete category), jointly continuous through `evalOb`; **`evalAug`**: the evaluation augmentation
  `diag Sing B → Sing E_I(S)`;
* **`evalFun_corr`**, **`evalFunctor_corr`**: Γ-naturality, `ev_{dI,S} ∘ B(d) = d^E ∘ ev_{I, d^*S}`:
  `Q_d(h, p)(A_{d,h}(y)) = d^E(p(y))` at the terminal vertex, from `actualMayA_restrict` and
  `correctedPE_actualMayA`;
* `discMap`; **`evalFun_post`**: naturality in the input sectioned fibration;
  `evalAug_corr`: the Γ-naturality square on singular nerves.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.PrincipalizationPushforward
open StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})

/-- The actual evaluation `((v, h), p) ↦ p_S(v|_S)`. -/
def evalFun {m : ℕ} (I : Vec m) (S : RS m) (c : ObCoordT (selfEqFixedSmash X) (mayGrade I))
    (p : PE (factors X I) (sections A.X m I)) : (sections A.X m I).obj S :=
  (nat (PtoNE _ _ p)).val S (restrictPoint X I S c.1)

/-- **The evaluation is invariant along every arrow of the two-sided bar.** -/
theorem evalFun_act {m : ℕ} (I : Vec m) (S : RS m) (c : ObCoordT (selfEqFixedSmash X) (mayGrade I))
    (l : LabCoordT (selfEqFixedSmash X) (mayGrade I)) (p : PE (factors X I) (sections A.X m I)) :
    evalFun A X I S c ((coefAct X I A).act l p) = evalFun A X I S (actSp c l) p := by
  change (nat (PtoNE _ _ p)).val S (actF (restrictPoint X I S c.1) (labGK X I l)) =
    (nat (PtoNE _ _ p)).val S (restrictPoint X I S (actV (P := selfEqFixedSmash X) c.1 l.1))
  have h := restrictPoint_actV X (gradedObject I) S c.1 l.1
  exact congrArg ((nat (PtoNE _ _ p)).val S) h.symm

theorem continuous_evalFun {m : ℕ} (I : Vec m) (S : RS m) :
    Continuous fun o : (coefTwoSidedBar X I A).Ob =>
      evalFun A X I S (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I)
        from o).1 (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from o).2 := by
  have : UCompactlyGeneratedSpace.{u} (coefTwoSidedBar X I A).Ob := (coefTwoSidedBar X I A).cgOb
  have h0 : Continuous fun o : (coefTwoSidedBar X I A).Ob =>
      (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from o) :=
    continuous_kspace_val
  have hp : Continuous fun o : (coefTwoSidedBar X I A).Ob =>
      (show ∀ j : Crd S, (factors X I).Y j.1 from restrictPoint X I S
        (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from o).1.1) :=
    continuous_pi fun s => (continuous_apply (⟨s.val.succ, Fin.succ_ne_zero s.val⟩ :
      {t : Fin (m + 1) // t ≠ 0})).comp (continuous_fst.comp (continuous_fst.comp h0))
  have hr := StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := ∀ j : Crd S, (factors X I).Y j.1) _ hp
  have hk := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (coefTwoSidedBar X I A).Ob
    (Fobj (factors X I) S × PE (factors X I) (sections A.X m I)) _).1 (hr.prodMk (continuous_snd.comp h0))
  have he := (evalOb (Yf := factors X I) (E := sections A.X m I) S).continuous
  have h2 := he.comp hk
  exact h2

/-- **The evaluation functor** `B(V_I × H_I^±, M^I × H_I^±, P_I) → E_I(S)`. -/
def evalFunctor {m : ℕ} (I : Vec m) (S : RS m) :
    KArrowFunctor (coefTwoSidedBar X I A) (discCat ((sections A.X m I).obj S) inferInstance) where
  obMap o := evalFun A X I S (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I)
    from o).1 (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from o).2
  morMap f := evalFun A X I S (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I)
    from (coefTwoSidedBar X I A).tgt f).1
    (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I)
      from (coefTwoSidedBar X I A).tgt f).2
  continuous_obMap := continuous_evalFun A X I S
  continuous_morMap := (continuous_evalFun A X I S).comp (coefTwoSidedBar X I A).continuous_tgt
  src_morMap f := (evalFun_act A X I S _ _ _).symm
  tgt_morMap _ := rfl
  morMap_ident o := by
    change evalFun A X I S _ _ = _
    rw [(coefTwoSidedBar X I A).tgt_ident]
    rfl
  morMap_comp f g h := by
    change evalFun A X I S (show ObCoordT _ _ × _ from (coefTwoSidedBar X I A).tgt ((coefTwoSidedBar X I A).comp f g h)).1
      (show ObCoordT _ _ × _ from (coefTwoSidedBar X I A).tgt ((coefTwoSidedBar X I A).comp f g h)).2 =
      evalFun A X I S (show ObCoordT _ _ × _ from (coefTwoSidedBar X I A).tgt f).1
        (show ObCoordT _ _ × _ from (coefTwoSidedBar X I A).tgt f).2
    rw [(coefTwoSidedBar X I A).tgt_comp, h]
    exact evalFun_act A X I S _ _ _ |>.symm

/-- **The evaluation augmentation** `diag Sing B(V_I × H_I^±, M^I × H_I^±, P_I) → Sing E_I(S)`. -/
def evalAug {m : ℕ} (I : Vec m) (S : RS m) :
    (coefTwoSidedBar X I A).singNerve ⟶ TopCat.toSSet.obj (TopCat.of ((sections A.X m I).obj S)) :=
  (evalFunctor A X I S).singNerveMap ≫ (discCat.singIso inferInstance).hom

/-- The discrete functor of a continuous map. -/
def discMap {T T' : Type u} [TopologicalSpace T] [TopologicalSpace T'] [UCompactlyGeneratedSpace.{u} T]
    [UCompactlyGeneratedSpace.{u} T'] (f : C(T, T')) :
    KArrowFunctor (discCat T inferInstance) (discCat T' inferInstance) where
  obMap := f
  morMap := f
  continuous_obMap := f.continuous
  continuous_morMap := f.continuous
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)

/-- **Γ-naturality of the evaluation at the terminal vertex**:
`Q_d(h, p)(A_{d,h}(y)) = d^E(p(y))` with `y = v|_{d^* S}`. -/
theorem evalFun_corr {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (S : RS n)
    (c : ObCoordT (selfEqFixedSmash X) (mayGrade I)) (p : PE (factors X I) (sections A.X m I)) :
    evalFun A X (MonoidGamma.push d I) S ((coefTwoSidedBarMap A X hA d I).φ c) ((coefTwoSidedBarMap A X hA d I).Q c p) =
      structural A.X d I (sourceSupport d S) S (image_sourceSupport_le d I S)
        (evalFun A X I (sourceSupport d S) c p) := by
  have h1 := actualMayA_restrict X d I c.2 S c.1
  have h2 := correctedPE_actualMayA A X hA d I c.2 p S (restrictPoint X I (sourceSupport d S) c.1)
  change (nat (PtoNE _ _ (correctedPE A X hA d I c.2 p))).val S
      (restrictPoint X (MonoidGamma.push d I) S (pointA (selfEqFixedSmash X) (gradedMap d I) c.1 c.2)) = _
  rw [← h1]
  exact h2

/-- **Γ-naturality of the evaluation functors.** -/
theorem evalFunctor_corr {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (S : RS n) :
    (coefTwoSidedBarMap A X hA d I).functor.comp (evalFunctor A X (MonoidGamma.push d I) S) =
      (evalFunctor A X I (sourceSupport d S)).comp
        (discMap (structural A.X d I (sourceSupport d S) S (image_sourceSupport_le d I S))) := by
  refine KCK.KCorrK.functor_ext (funext fun o => ?_) (funext fun f => ?_)
  · exact evalFun_corr A X hA d I S _ _
  · change evalFun A X (MonoidGamma.push d I) S
      (show ObCoordT _ _ × _ from (coefTwoSidedBar X (MonoidGamma.push d I) A).tgt
        ((coefTwoSidedBarMap A X hA d I).functor.morMap f)).1
      (show ObCoordT _ _ × _ from (coefTwoSidedBar X (MonoidGamma.push d I) A).tgt
        ((coefTwoSidedBarMap A X hA d I).functor.morMap f)).2 = _
    rw [(coefTwoSidedBarMap A X hA d I).functor.tgt_morMap]
    exact evalFun_corr A X hA d I S _ _

theorem evalAug_corr {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (S : RS n) :
    (coefTwoSidedBarMap A X hA d I).functor.singNerveMap ≫ (evalFunctor A X (MonoidGamma.push d I) S).singNerveMap =
      (evalFunctor A X I (sourceSupport d S)).singNerveMap ≫
        (discMap (structural A.X d I (sourceSupport d S) S (image_sourceSupport_le d I S))).singNerveMap := by
  rw [← KArrowFunctor.singNerveMap_comp, ← KArrowFunctor.singNerveMap_comp, evalFunctor_corr]

section Input

variable {X : SmashPow.PtSSet.{u}} {B C : Sectioned X} (f : B ⟶ C)

/-- **Naturality of the evaluation in the input sectioned fibration.** -/
theorem evalFun_post {m : ℕ} (I : Vec m) (S : RS m) (c : ObCoordT (selfEqFixedSmash X) (mayGrade I))
    (p : PE (factors X I) (sections B.underlying.X m I)) :
    evalFun C.underlying X I S c (postPE f m I p) =
      ((targetSections f.val m I).app S).hom (evalFun B.underlying X I S c p) := rfl

end Input

end StableAdams.SectionedFibrationClassification.CBar
