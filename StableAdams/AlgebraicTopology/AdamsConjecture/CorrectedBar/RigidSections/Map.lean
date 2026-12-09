module

public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.RigidSections.ForgettingHomotopyCartesian
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Map
import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual corrected bar maps on rigid sections

* `reindexObTo_resetFwd`, **`coordinateObject_resetSp`**: the actual coordinate reindexing commutes with the rigid
  resets, `D_d(r_U c) = r_{d_I U}(D_d c)` (from `reindexOb_resetFwd`, for any transported target grade);
* `restrC`, `insC_restrC`, `coord_insC_fixed`: the image of a `U`-rigid coordinate is `d_I(U)`-rigid;
* **`coefTwoSidedBarMapRig d I U`**: the actual corrected bar map on rigid sections
  `B(V_I(U) × H_I^±, M^I × H_I^±, P_I) → B(V_{dI}(d_I U) × H^±, M^{dI} × H^±, P_{dI})` (same higher and label
  coordinates, same corrected coefficients `Q_d`);
* `insBar`, `projBar`: the rigid insertion and projection between rigid and full two-sided bars (corrected maps with
  identity labels and coefficients);
* **`coefTwoSidedBarMap_ins`**: the corrected bar maps respect rigid insertions strictly
  (`B(d) ∘ ι_U = ι_{d_I U} ∘ B^U(d)`), also on singular nerves (`coefTwoSidedBarMap_ins_singNerve`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.ForwardMay
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

section Generic

variable {P : FixedSmashData.{u}} {A B : Type} [DecidableEq A] [LinearOrder A] [Fintype A] [DecidableEq B]
  [LinearOrder B] [Fintype B] {a₀ : A} {b₀ : B} {I : NatGrade A a₀} {J : NatGrade B b₀}

omit [LinearOrder A] [LinearOrder B] [Fintype B] in
theorem reindexObTo_resetFwd (d : A → B) (h : NatGrade.push d b₀ I = J) (S : RigidSubset A a₀) (a : FwdOb P I) :
    reindexOb' d b₀ h (resetFwd S a) = resetFwd (RigidSubset.image d b₀ I S) (reindexOb' d b₀ h a) := by
  subst h
  exact Subtype.ext (congrArg Subtype.val (reindexOb_resetFwd d b₀ S a))

omit [Fintype A] [LinearOrder B] [Fintype B] in
theorem fromSp_resetSp (S : RigidSubset A a₀) (c : ObCoordT P I) :
    fromSp (show ObSp P I from resetSp S c) = resetEnr S (fromSp (show ObSp P I from c)) := by
  have h1 := toSp_resetEnr (P := P) (I := I) S (fromSp (show ObSp P I from c))
  have h2 := toSp_fromSp (P := P) (I := I) (show ObSp P I from c)
  have h3 : (show ObSp P I from resetSp S c) = toSp (resetEnr S (fromSp (show ObSp P I from c))) := by
    change (show ObSp P I from resetSp S c) = (show ObSp P I from (show ObCoordT P I from
      toSp (resetEnr S (fromSp (show ObSp P I from c)))))
    rw [h1, h2]
  rw [h3, fromSp_toSp]

omit [Fintype B] in
/-- **The actual coordinate reindexing commutes with the rigid resets.** -/
theorem coordinateObject_resetSp (d : A → B) (e : NatGrade.push d b₀ I = J) (S : RigidSubset A a₀)
    (c : ObCoordT P I) :
    coordinateObject P I J d e (resetSp S c) =
      resetSp (RigidSubset.image d b₀ I S) (coordinateObject P I J d e c) := by
  rw [coordinateObject_actual, coordinateObject_actual, fromSp_resetSp]
  have h := reindexObTo_resetFwd (P := P) d e S (show FwdOb P I from fromSp (show ObSp P I from c))
  have h2 := toSp_resetEnr (P := P) (I := J) (RigidSubset.image d b₀ I S)
    ((reindexEnrK (P := P) d b₀ e).obMap (fromSp (show ObSp P I from c)))
  change (show ObCoordT P J from toSp (show EnrOb P J from
    reindexOb' d b₀ e (resetFwd S (show FwdOb P I from fromSp (show ObSp P I from c))))) = _
  rw [h]
  exact h2

end Generic

section Actual

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)

/-- Restriction of full coordinates to the rigid coordinates of `T`. -/
def restrC {m : ℕ} {I : NatGrade (Fin (m + 1)) 0} (T : RS m) (c : ObCoordT (selfEqFixedSmash X) I) :
    RigidObCoord (selfEqFixedSmash X) I T :=
  (restrictS T c.1, c.2)

theorem insC_restrC {m : ℕ} {I : NatGrade (Fin (m + 1)) 0} (T : RS m) {c : ObCoordT (selfEqFixedSmash X) I}
    (hc : resetSp T c = c) : insC (selfEqFixedSmash X) I T (restrC X T c) = c :=
  Prod.ext (insertPt_restrictS T hc) rfl

theorem continuous_restrC {m : ℕ} {I : NatGrade (Fin (m + 1)) 0} (T : RS m) :
    Continuous (restrC (I := I) X T) :=
  ((continuous_restrictS (selfEqFixedSmash X) I T).comp continuous_fst).prodMk continuous_snd

theorem continuous_insC {m : ℕ} {I : NatGrade (Fin (m + 1)) 0} (T : RS m) :
    Continuous (insC (selfEqFixedSmash X) I T) :=
  ((continuous_insertPt T).comp continuous_fst).prodMk continuous_snd

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

/-- The rigid image support `d_I(U)`. -/
abbrev imU (U : RS m) : RS n := RigidSubset.image d.toFun 0 (mayGrade I) U

/-- **The image of a `U`-rigid coordinate is `d_I(U)`-rigid.** -/
theorem coord_insC_fixed (U : RS m) (p : RigidObCoord (selfEqFixedSmash X) (mayGrade I) U) :
    resetSp (imU d I U) (coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I))
        d.toFun (mayGrade_push d I) (insC (selfEqFixedSmash X) (mayGrade I) U p)) =
      coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
        (mayGrade_push d I) (insC (selfEqFixedSmash X) (mayGrade I) U p) :=
  (coordinateObject_resetSp d.toFun (mayGrade_push d I) U _).symm.trans
    (congrArg (coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I)) (resetSp_insert U p))

abbrev PB := selfEqFixedSmash X

theorem continuous_rigPhi (U : RS m) :
    Continuous fun z : KSpace (RigidObCoord (PB X) (mayGrade I) U) =>
      (show KSpace (RigidObCoord (PB X) (mayGrade (MonoidGamma.push d I)) (imU d I U)) from
        restrC X (imU d I U) (coordinateObject (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) (insC (PB X) (mayGrade I) U (show RigidObCoord (PB X) (mayGrade I) U from z)))) := by
  have h1 := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord (PB X) (mayGrade I) U))
    (ObCoordT (PB X) (mayGrade I)) _).1 ((continuous_insC X U).comp continuous_kspace_val)
  have h2 := (reindexCoordinates (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
    (mayGrade_push d I)).continuous_obMap
  have h3 := ((continuous_restrC X (imU d I U)).comp continuous_kspace_val).comp (h2.comp h1)
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord (PB X) (mayGrade I) U))
    (RigidObCoord (PB X) (mayGrade (MonoidGamma.push d I)) (imU d I U)) _).1 h3

theorem continuous_insPair {Z : Type u} [TopologicalSpace Z] (U : RS m) :
    Continuous fun z : KSpace (RigidObCoord (PB X) (mayGrade I) U × Z) =>
      (show KSpace (ObCoordT (PB X) (mayGrade I) × Z) from
        (insC (PB X) (mayGrade I) U (show RigidObCoord (PB X) (mayGrade I) U × Z from z).1,
          (show RigidObCoord (PB X) (mayGrade I) U × Z from z).2)) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord (PB X) (mayGrade I) U × Z))
    (ObCoordT (PB X) (mayGrade I) × Z) _).1
    ((((continuous_insC X U).comp continuous_fst).prodMk continuous_snd).comp continuous_kspace_val)

/-- **The actual corrected bar map on rigid sections.** -/
def coefTwoSidedBarMapRig (U : RS m) :
    KCorrK (rigidAction (PB X) (mayGrade I) U) (coefAct X I A)
      (rigidAction (PB X) (mayGrade (MonoidGamma.push d I)) (imU d I U)) (coefAct X (MonoidGamma.push d I) A) where
  φ p := restrC X (imU d I U) (coordinateObject (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
    (mayGrade_push d I) (insC (PB X) (mayGrade I) U p))
  ψ p l := coordinateLabel (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun (mayGrade_push d I)
    (insC (PB X) (mayGrade I) U p) l
  Q p y := correctedPE A X hA d I p.2 y
  continuous_φ := continuous_rigPhi X d I U
  continuous_ψ := by
    have h1 := (coefTwoSidedBarMap A X hA d I).continuous_ψ
    have h2 := continuous_insPair X I (Z := LabCoordT (PB X) (mayGrade I)) U
    have h3 := h1.comp h2
    exact h3
  continuous_Q := by
    have h1 := (coefTwoSidedBarMap A X hA d I).continuous_Q
    have h2 := continuous_insPair X I (Z := PE (factors X I) (sections A.X m I)) U
    have h3 := h1.comp h2
    exact h3
  endpoint p l := by
    apply insC_injective (PB X) (mayGrade (MonoidGamma.push d I)) (imU d I U)
    have e1 := insC_restrC X _ (coord_insC_fixed X d I U ((rigidAction (PB X) (mayGrade I) U).act p l))
    have e2 := congrArg (coordinateObject (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I)) (insC_act (PB X) (mayGrade I) U p l)
    have e3 := coordinate_endpoint (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I) (insC (PB X) (mayGrade I) U p) l
    have e4 := congrArg (fun z => actSp z (coordinateLabel (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I))
      d.toFun (mayGrade_push d I) (insC (PB X) (mayGrade I) U p) l))
      (insC_restrC X _ (coord_insC_fixed X d I U p)).symm
    have e5 := (insC_act (PB X) (mayGrade (MonoidGamma.push d I)) (imU d I U)
      (restrC X (imU d I U) (coordinateObject (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun
        (mayGrade_push d I) (insC (PB X) (mayGrade I) U p)))
      (coordinateLabel (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun (mayGrade_push d I)
        (insC (PB X) (mayGrade I) U p) l)).symm
    exact e1.trans (e2.trans (e3.trans (e4.trans e5)))
  label_one p := coordinate_one _ _ _ _ _ _
  cocycle p l k := by
    have h := (coefTwoSidedBarMap A X hA d I).cocycle (insC (PB X) (mayGrade I) U p) l k
    have e := congrArg (fun z => (coefTwoSidedBarMap A X hA d I).ψ (insC (PB X) (mayGrade I) U p) l *
      coordinateLabel (PB X) (mayGrade I) (mayGrade (MonoidGamma.push d I)) d.toFun (mayGrade_push d I) z k)
      (insC_act (PB X) (mayGrade I) U p l).symm
    exact h.trans e
  lastFace p l y := (coefTwoSidedBarMap A X hA d I).lastFace (insC (PB X) (mayGrade I) U p) l y

/-- **The rigid insertion** `B(V_I(U) × H, …) → B(V_I × H, …)`. -/
def insBar {k : ℕ} (J : Vec k) (U : RS k) :
    KCorrK (rigidAction (PB X) (mayGrade J) U) (coefAct X J A)
      (coordinateAction (PB X) (mayGrade J)) (coefAct X J A) where
  φ p := insC (PB X) (mayGrade J) U p
  ψ _ l := l
  Q _ y := y
  continuous_φ := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (RigidObCoord (PB X) (mayGrade J) U))
    (ObCoordT (PB X) (mayGrade J)) _).1 ((continuous_insC X U).comp continuous_kspace_val)
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint p l := insC_act (PB X) (mayGrade J) U p l
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

/-- **The rigid projection** `B(V_I × H, …) → B(V_I(U) × H, …)`. -/
def projBar {k : ℕ} (J : Vec k) (U : RS k) :
    KCorrK (coordinateAction (PB X) (mayGrade J)) (coefAct X J A)
      (rigidAction (PB X) (mayGrade J) U) (coefAct X J A) where
  φ c := restrC X U c
  ψ _ l := l
  Q _ y := y
  continuous_φ := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (ObCoordT (PB X) (mayGrade J)))
    (RigidObCoord (PB X) (mayGrade J) U) _).1 ((continuous_restrC X U).comp continuous_kspace_val)
  continuous_ψ := continuous_snd.comp continuous_kspace_val
  continuous_Q := continuous_snd.comp continuous_kspace_val
  endpoint _ _ := rfl
  label_one _ := rfl
  cocycle _ _ _ := rfl
  lastFace _ _ _ := rfl

/-- **The corrected bar maps respect rigid insertions.** -/
theorem coefTwoSidedBarMap_ins (U : RS m) :
    KCorrK.comp (coefTwoSidedBarMap A X hA d I) (insBar A X I U) =
      KCorrK.comp (insBar A X (MonoidGamma.push d I) (imU d I U)) (coefTwoSidedBarMapRig A X hA d I U) :=
  kcorrK_ext (funext fun p => (insC_restrC X _ (coord_insC_fixed X d I U p)).symm) rfl rfl

theorem coefTwoSidedBarMap_ins_singNerve (U : RS m) :
    (insBar A X I U).functor.singNerveMap ≫ (coefTwoSidedBarMap A X hA d I).functor.singNerveMap =
      (coefTwoSidedBarMapRig A X hA d I U).functor.singNerveMap ≫
        (insBar A X (MonoidGamma.push d I) (imU d I U)).functor.singNerveMap := by
  rw [← KCorrK.singNerveMap_comp_corr, ← KCorrK.singNerveMap_comp_corr, coefTwoSidedBarMap_ins]

end Actual

end StableAdams.SectionedFibrationClassification.CBar
