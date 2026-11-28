module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.DerivedUnit
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.CoherentSourceMap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SourceCategoricalEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.DerivedUnitEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.CounitEquivalence
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Adjuncts of coherent-nerve equivalences are Dwyer–Kan; the free resolution vs `𝔖 N C`

For a quasicategory `K`, a simplicial category `B` (not necessarily locally Kan) and a map
`f : K ⟶ N_hc B`, let `extS f : 𝔖 K ⥤ B` be the adjunct (`RigidificationAdjunction.ext`, read on `RigS K`).

* `uE_hcF_qext`: `uE K ≫ N_hc(Q (extS f)) = f ≫ N_hc(q_B)` (exact);
* **`extS_weak_of_t2`**: if `f ≫ N_hc(q_B)` is a categorical equivalence, `extS f` is weak on every
  hom (the counit theorem `counit_weak` is the case `f = 𝟙`, `B` locally Kan);
* **`sigmaAdj_weak`**: for an ordinary category `C` (`X : Cat.{u, u}`), the adjunct
  `𝔖(N C) ⥤ R_• C` of the coherent source map `σ_C` (`FreeResolutionCoherentNerve.CohSrc.sigma`) is weak on every hom,
  since `t_C = σ_C ≫ N_hc(η)` is a categorical equivalence (`FreeResolutionClassBijection.tC_t2`). So the
  rigidified nerve `𝔖 N C` and the normalized free resolution `R_• C` are Dwyer–Kan
  equivalent through the actual adjunct of `σ_C`.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

section Adjunct

variable {K : SSet.{u}} {B : Type u} [Category.{u} B] [SimplicialCategory B]

/-- The adjunct `𝔖 K ⥤ B` of `f : K ⟶ N_hc B`, read on the Mathlib simplicial category
`RigS K`. -/
def extS (f : K ⟶ SimplicialNerve B) : EnrichedFunctor SSet.{u} (RigS K) B where
  obj X := (ext f).obj (ForgetEnrichment.to _ X)
  map X Y := (ext f).map (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y)
  map_id _ := (ext f).map_id _
  map_comp _ _ _ := (ext f).map_comp _ _ _

lemma eta_hcF_extS (f : K ⟶ SimplicialNerve B) : eta K ≫ CoherentNerveDwyerKanRecognition.hcF (extS f) = f :=
  eta_comp_hcMap_ext f

/-- **`uE K ≫ N_hc(Q (extS f)) = f ≫ N_hc(q_B)`.** -/
lemma uE_hcF_qext (f : K ⟶ SimplicialNerve B) :
    uE K ≫ CoherentNerveDwyerKanRecognition.hcF (qMap (extS f)) = f ≫ CoherentNerveDwyerKanRecognition.hcF (unit B) := by
  have h : (extS f).comp SSet.{u} (unit B) = (unit _).comp SSet.{u} (qMap (extS f)) :=
    unit_naturality (extS f)
  calc uE K ≫ CoherentNerveDwyerKanRecognition.hcF (qMap (extS f))
      = eta K ≫ CoherentNerveDwyerKanRecognition.hcF ((unit (RigS K)).comp SSet.{u} (qMap (extS f))) := Category.assoc _ _ _
    _ = eta K ≫ CoherentNerveDwyerKanRecognition.hcF ((extS f).comp SSet.{u} (unit B)) := by rw [h]
    _ = (eta K ≫ CoherentNerveDwyerKanRecognition.hcF (extS f)) ≫ CoherentNerveDwyerKanRecognition.hcF (unit B) := rfl
    _ = f ≫ CoherentNerveDwyerKanRecognition.hcF (unit B) := by rw [eta_hcF_extS]

/-- **The adjunct of a coherent-nerve equivalence is homwise weak.** -/
theorem extS_weak_of_t2 [K.Quasicategory] (f : K ⟶ SimplicialNerve B)
    (hf : CET.T2 (f ≫ CoherentNerveDwyerKanRecognition.hcF (unit B))) (X Y : RigS K) :
    SSetW.IsWeakEquivalence ((extS f).map X Y) := by
  have h1 : CET.T2 (uE K ≫ CoherentNerveDwyerKanRecognition.hcF (qMap (extS f))) := by rw [uE_hcF_qext]; exact hf
  have h2 := HammockUniversalProperty.t2_of_comp_left (HomwiseAnodyneRigidification.uE_t2 K) h1
  exact weak_of_qMap_weak (extS f) X Y (weak_of_hcF_t2 (qMap (extS f)) h2 _ _)

/-- Conversely, `f ≫ N_hc(q_B)` is a categorical equivalence as soon as `extS f` is homwise weak
and surjective on objects. -/
theorem t2_of_extS_weak [K.Quasicategory] (f : K ⟶ SimplicialNerve B)
    (hw : ∀ X Y : RigS K, SSetW.IsWeakEquivalence ((extS f).map X Y))
    (hs : Function.Surjective (extS f).obj) : CET.T2 (f ≫ CoherentNerveDwyerKanRecognition.hcF (unit B)) := by
  rw [← uE_hcF_qext]
  refine HammockUniversalProperty.t2_comp (HomwiseAnodyneRigidification.uE_t2 K) ?_
  exact (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence _
    (HammockEnrichmentDwyerKan.DK.isDKEquivalence_of_weak (fun a b => LocalizedFunctorJHomotopy.qo_weak' _ (hw _ _))
      fun (y : QCat B) => by
        obtain ⟨x, hx⟩ := hs (ofQ (C := B) y)
        exact ⟨toQ x, congrArg (toQ (C := B)) hx⟩)).2

end Adjunct

section Sigma

variable (X : Cat.{u, u})

open StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc in
/-- **The adjunct of the coherent source map**, `𝔖(N C) ⥤ R_• C`. -/
abbrev sigmaAdj : EnrichedFunctor SSet.{u} (RigS (nerve X)) (RC X) := extS (sigma X)

open StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc in
/-- **`𝔖(N C) ⥤ R_• C` is a weak equivalence on every hom.** -/
theorem sigmaAdj_weak (a b : RigS (nerve X)) :
    SSetW.IsWeakEquivalence ((sigmaAdj X).map a b) :=
  extS_weak_of_t2 (sigma X) (FreeResolutionClassBijection.tC_t2 X) a b

end Sigma

end StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence
