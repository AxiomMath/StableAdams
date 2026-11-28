module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CorrectedMap.KContinuous
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.SectionPoint
public import StableAdams.AlgebraicTopology.AdamsConjecture.CorrectedBar.CoefficientForgetting
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.Naturality
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.MayCocycle.SectionAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal corrected bar map of the actual auxiliary two-sided bars

For an original sectioned fibration (`A`, `X`, `hA : IsSectioned X A`), a pointed map `d : 𝐦 → 𝐧` and a grade `I`:

* `actualMayA_surjective`: the actual `A_{d,h} = q_d · C_d(h)` is surjective on every rigid section;
* `pe_ext`: points of the `P`-space are determined by their values on every rigid section;
* **`actual_lastFace`**: the last-face identity
  `Q_d(h, l·p) = d_h(l) · Q_d(hk, p)` (`l = (g, k)`), derived from the integrated `correctedPE_actualMayA` (`Q_d(h,p) ∘
  A_{d,h} = d^E p`) at `h` and at `hk`, the native endpoint law `sectionA_action`
  (`A_{d,hk}(v g) = A_{d,h}(v) · d_h(g, k)^J`) and surjectivity of `A_{d,h}`; no label is inverted and nothing is
  assumed;
* **`coefTwoSidedBarMap d I`**: the actual corrected bar map
  `B(V_I × H_I^±, M^I × H_I^±, P_I) → B(V_{dI} × H_{dI}^±, M^{dI} × H_{dI}^±, P_{dI})`, with the integrated actual reindex
  coordinates (`coordinateObject`, `coordinateLabel`: endpoint, unit and cocycle) and the coefficient
  `Q c p = correctedPE A X hA d I c.2 p` at the terminal vertex; its functor preserves every face and degeneracy.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection
open StableAdams.PrincipalizationPushforward StableAdams.MaySectionCocycle StableAdams.SectionedFibrationClassification.CBar.KCK

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

variable (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u}) (hA : StableAdams.SectionedSmashFibration.SectionedGammaSpace.IsSectioned X A)
  {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)

/-- **`A_{d,h}` is surjective on every rigid section.** -/
theorem actualMayA_surjective (h : HigherUnits (selfEqFixedSmash X) 0 (mayGrade I)) (S : RS n) :
    Function.Surjective (actualMayA X d I h S) := by
  intro y
  obtain ⟨x, hx⟩ := (isQuotientMap_blockMap X d I S).surjective (actF y (correctionInv X d I h))
  refine ⟨x, ?_⟩
  rw [actualMayA_eq_quotient_correction]
  change actF (blockMap X d I S x) (correction X d I h) = y
  rw [hx, correctionInv_cancel]

/-- Points of the `P`-space agree when their values agree on every section. -/
theorem pe_ext {k : ℕ} {I' : Vec k} {q q' : PE (factors X I') (sections A.X k I')}
    (h : ∀ S y, (nat (PtoNE _ _ q)).val S y = (nat (PtoNE _ _ q')).val S y) : q = q' := by
  apply PtoNE_injective
  apply Topology.WithGeneratedByTopology.equiv.injective
  apply Subtype.ext
  funext S
  apply DFunLike.ext
  intro y
  exact h S y

/-- **The last-face identity of the actual corrected coefficients.** -/
theorem actual_lastFace (c : ObCoordT (selfEqFixedSmash X) (mayGrade I))
    (l : LabCoordT (selfEqFixedSmash X) (mayGrade I)) (p : PE (factors X I) (sections A.X m I)) :
    correctedPE A X hA d I c.2 (actP (labGK X I l) p) =
      actP (labGK X (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)
        (coordinateLabel (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c l))
        (correctedPE A X hA d I (fun T => c.2 T * l.2 T) p) := by
  apply pe_ext A X
  intro S y
  obtain ⟨w, rfl⟩ := actualMayA_surjective X d I c.2 S y
  have h1 := correctedPE_actualMayA A X hA d I c.2 (actP (labGK X I l) p) S w
  have h2 := correctedPE_actualMayA A X hA d I (fun T => c.2 T * l.2 T) p S (actF w (labGK X I l))
  have h3 := sectionA_action X (gradedMap d I) c.2 l S w
  have h3' : actualMayA X d I (fun T => c.2 T * l.2 T) S (actF w (labGK X I l)) =
      actF (actualMayA X d I c.2 S w)
        (sectionLabels X (gradedObject (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I))
          (labelReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
            (mayGrade_push d I) c.2 l).1) :=
    (sectionA_actualMayA X d I _ S _).symm.trans
      (h3.trans (congrArg (fun z => actF z _) (sectionA_actualMayA X d I c.2 S w)))
  rw [h1, labelReindex_actual]
  change _ = (nat (PtoNE _ _ (correctedPE A X hA d I (fun T => c.2 T * l.2 T) p))).val S
    (actF (actualMayA X d I c.2 S w)
      (sectionLabels X (gradedObject (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I))
        (labelReindex (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
          (mayGrade_push d I) c.2 l).1))
  rw [← h3', h2]
  rfl

/-- Continuity of the actual corrected coefficients on the `k`-ified product. -/
theorem continuous_actualQ :
    Continuous fun z : KSpace (ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I)) =>
      correctedPE A X hA d I
        (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from z).1.2
        (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from z).2 := by
  have h1 : Continuous fun z : KSpace (ObCoordT (selfEqFixedSmash X) (mayGrade I) ×
      PE (factors X I) (sections A.X m I)) =>
      (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from z).1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_kspace_val)
  have h2 : Continuous fun z : KSpace (ObCoordT (selfEqFixedSmash X) (mayGrade I) ×
      PE (factors X I) (sections A.X m I)) =>
      (show ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I) from z).2 :=
    continuous_snd.comp continuous_kspace_val
  have h3 := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff
    (KSpace (ObCoordT (selfEqFixedSmash X) (mayGrade I) × PE (factors X I) (sections A.X m I)))
    (HigherUnits (selfEqFixedSmash X) 0 (mayGrade I) × PE (factors X I) (sections A.X m I)) _).1 (h1.prodMk h2)
  have h4 := continuous_correctedPE A X hA d I
  have h5 := h4.comp h3
  exact h5

/-- **The actual corrected bar map.** -/
def coefTwoSidedBarMap :
    KCorrK (coordinateAction (selfEqFixedSmash X) (mayGrade I)) (coefAct X I A)
      (coordinateAction (selfEqFixedSmash X) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I))) (coefAct X (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I) A) where
  φ c := coordinateObject (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
    (mayGrade_push d I) c
  ψ c l := coordinateLabel (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
    (mayGrade_push d I) c l
  Q c p := correctedPE A X hA d I c.2 p
  continuous_φ := (reindexCoordinates (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
    (mayGrade_push d I)).continuous_obMap
  continuous_ψ := continuous_snd.comp (continuous_kspace_val.comp
    (reindexCoordinates (selfEqFixedSmash X) (mayGrade I) (mayGrade (StableAdams.GammaSpaceHomotopyTheory.MonoidGamma.push d I)) d.toFun
      (mayGrade_push d I)).continuous_morMap)
  continuous_Q := continuous_actualQ A X hA d I
  endpoint c l := coordinate_endpoint _ _ _ _ _ c l
  label_one c := coordinate_one _ _ _ _ _ c
  cocycle c l k := coordinate_cocycle _ _ _ _ _ c l k
  lastFace c l p := actual_lastFace A X hA d I c l p

end StableAdams.SectionedFibrationClassification.CBar
