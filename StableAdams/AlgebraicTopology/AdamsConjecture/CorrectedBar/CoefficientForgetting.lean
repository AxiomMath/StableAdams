module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.CoordinateAction
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.Pushforward.SourceSupport
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BlockProduct.BlockQuotientWord
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.SelfEquivalenceTuple
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.SingularNerve
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CompactlyGenerated.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.UnitCorrection.ActionContinuity
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual auxiliary two-sided bar and its literal coefficient-forgetting functor

For an original sectioned fibration (the rigid object `A`, smash data `X`) and a grade `I`, with the
actual-coordinate convention (`StableAdams.PrincipalizationUnitCorrection`, `coordinateAction P I` on the inverse-pair coordinates of
`P = selfEqFixedSmash X` at `mayGrade I`):

* `labGK`: the auxiliary labels `M^I × H_I^±` act on the unchanged `P`-space through their singleton labels
  (`tupleGK`), the higher factor `H_I^±` acting trivially; `labGK_one`, `labGK_mul`, `continuous_labGK`;
* **`coefAct`**: the actual coefficient action `l · p = actP (labGK l) p` of the labels on the unchanged moving-point
  space `PE (factors X I) (sections A.X m I)` (the original monoid action `g · p = p ∘ g`), as a `KLeftAction`;
* **`coefTwoSidedBar`**: the actual auxiliary two-sided bar `B(V_I × H_I^±, M^I × H_I^±, P_I)`
  (`(coordinateAction P I).twoSidedCat coefAct`);
* **`coordForget β`**: for any coefficient action, forgetting `p` is a continuous internal functor from the two-sided
  bar of the actual coordinate action into the coordinate category `coordK P I` (`(c, l, y) ↦ (c, l)`);
* **`actualForgetEnr`**: the literal continuous coefficient-forgetting functor `coefTwoSidedBar → 𝓜_I^±(A)` (`enrK`, through
  `coordInvFunctor`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.BlockQuotientDescent StableAdams.PrincipalizationUnitCorrection

noncomputable section

universe u

namespace StableAdams.SectionedFibrationClassification.CBar

section Generic

variable (P : FixedSmashData.{u}) {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A} (I : NatGrade A a₀)
  {Y : Type u} [TopologicalSpace Y]

/-- **Forgetting the coefficient of the actual coordinate two-sided bar** into `coordK`. -/
def coordForget (β : KLeftAction (LabCoordT P I) Y) :
    KArrowFunctor ((coordinateAction P I).twoSidedCat β) (coordK P I) where
  obMap o := show ObSp P I from (show ObCoordT P I × Y from o).1
  morMap m := show MorSp P I from ((show ObCoordT P I × (LabCoordT P I × Y) from m).1,
    (show ObCoordT P I × (LabCoordT P I × Y) from m).2.1)
  continuous_obMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (ObCoordT P I × Y)) (ObCoordT P I) _).1
    (continuous_fst.comp continuous_kspace_val)
  continuous_morMap := (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (ObCoordT P I × (LabCoordT P I × Y)))
    (ObCoordT P I × LabCoordT P I) _).1
    ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).comp continuous_kspace_val)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

end Generic

variable (X : SmashPow.PtSSet.{u}) {m : ℕ} (I : Vec m)

/-- The singleton labels as an element of the actual monoid `G^I = ∏ hAut_*`. -/
def labGK (l : LabCoordT (selfEqFixedSmash X) (mayGrade I)) : GK (factors X I) :=
  tupleGK (factors X I) (fun i => l.1 ⟨i.succ, Fin.succ_ne_zero i⟩)

theorem labGK_one : labGK X I 1 = 1 := tupleGK_one _

theorem labGK_mul (l l' : LabCoordT (selfEqFixedSmash X) (mayGrade I)) :
    labGK X I (l * l') = labGK X I l * labGK X I l' :=
  tupleGK_mul _ _ _

theorem continuous_labGK {Z : Type u} [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z]
    {f : Z → LabCoordT (selfEqFixedSmash X) (mayGrade I)} (hf : Continuous f) :
    Continuous fun z => labGK X I (f z) := by
  have h : Continuous fun z : Z => (show KSpace (∀ i, SEq ((factors X I).y₀ i)) from
      fun i => (f z).1 ⟨i.succ, Fin.succ_ne_zero i⟩) :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Z (∀ i, SEq ((factors X I).y₀ i)) _).1
      (continuous_pi fun i => (continuous_apply _).comp (continuous_fst.comp hf))
  exact (continuous_tupleGK (factors X I)).comp h

variable (A : RigSObj.{u})

/-- **The actual coefficient action of the auxiliary labels on the unchanged `P`-space.** -/
def coefAct : KLeftAction (LabCoordT (selfEqFixedSmash X) (mayGrade I)) (PE (factors X I) (sections A.X m I)) where
  act l p := actP (labGK X I l) p
  one_act p := by
    change actP (labGK X I 1) p = p
    rw [labGK_one]; exact actP_one p
  mul_act l l' p := by
    change actP (labGK X I (l * l')) p = actP (labGK X I l) (actP (labGK X I l') p)
    rw [labGK_mul]; exact actP_mul _ _ p
  continuous_act := continuous_actP_family _ _
    (continuous_labGK X I (continuous_fst.comp continuous_kspace_val)) (continuous_snd.comp continuous_kspace_val)

theorem coefAct_act (l : LabCoordT (selfEqFixedSmash X) (mayGrade I)) (p : PE (factors X I) (sections A.X m I)) :
    (coefAct X I A).act l p = actP (labGK X I l) p := rfl

/-- **The actual auxiliary two-sided bar** `B(V_I × H_I^±, M^I × H_I^±, P_I)`. -/
abbrev coefTwoSidedBar : KArrowCat.{u} :=
  (coordinateAction (selfEqFixedSmash X) (mayGrade I)).twoSidedCat (coefAct X I A)

/-- **The literal coefficient-forgetting functor into the auxiliary one-sided May category.** -/
def actualForgetEnr : KArrowFunctor (coefTwoSidedBar X I A) (enrK (selfEqFixedSmash X) (mayGrade I)) :=
  (coordForget _ _ (coefAct X I A)).comp (coordInvFunctor _ _)

end StableAdams.SectionedFibrationClassification.CBar
