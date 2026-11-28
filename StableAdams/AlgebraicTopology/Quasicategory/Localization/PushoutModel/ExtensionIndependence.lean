module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Comparison
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Localization.ClassBijectionTransfer
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.InnerAnodyneMappingSpace
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.Filtration
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Independence of the extension over `J`

The strict statement (c) concerns the chosen extension `κ_W` of `u_S` over the
`J`'s. Here the reduction R6 and its converse are proved for **every** map
`κ : K_W ⟶ N_hc Q S(C, W)` with `kIn ≫ κ = u_S`:

* `kL κ`, `kL_fac`: the extension of `κ` along the inner anodyne `ℓ : K_W ⟶ L K_W`;
* `kL_t2_of_weak`: if the adjunct `𝔖K_W ⥤ Q S` of `κ` is homwise weak then `κ_L` is a
  categorical equivalence;
* **`classBij_of_ext_weak`**, **`ext_weak_of_classBij`**: homwise weakness of the adjunct of `κ`
  is equivalent to the all-target class bijection for `u_S`;
* **`ext_weak_iff_kappaW_weak`**: so (c) holds for one extension iff it holds for every
  extension.

Nothing here uses the hammock or full-localization universal property.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MorphismProperty SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

variable {X : Cat.{u, u}} {W : MorphismProperty X} [W.IsMultiplicative]
  (κ : KW X W ⟶ SimplicialNerve (QCat (SC X W)))

lemma k_sq : CommSq κ (ellW X W) (terminal.from (SimplicialNerve (QCat (SC X W))))
    (terminal.from _) :=
  ⟨terminal.hom_ext _ _⟩

instance k_hasLift : (k_sq κ).HasLift := by
  have : HasLiftingProperty (ellW X W) (terminal.from (SimplicialNerve (QCat (SC X W)))) :=
    ℓq_innerAnodyne _ _ ((quasicategory_iff_innerFibration _).1 inferInstance).mem
  infer_instance

/-- The extension `κ_L : L K_W ⟶ N_hc Q S` of `κ` along `ℓ`. -/
def kL : Lq.obj (KW X W) ⟶ SimplicialNerve (QCat (SC X W)) := (k_sq κ).lift

lemma kL_fac : ellW X W ≫ kL κ = κ := (k_sq κ).fac_left

lemma rig_ell_kL :
    (rigS (ellW X W)).comp SSet.{u} (AdjunctDwyerKanEquivalence.extS (kL κ)) = AdjunctDwyerKanEquivalence.extS κ := by
  apply eqS_of_eta
  rw [eta_hcF_rigS, AdjunctDwyerKanEquivalence.eta_hcF_extS, AdjunctDwyerKanEquivalence.eta_hcF_extS, kL_fac]

variable {κ}

/-- **If the adjunct of an extension `κ` of `u_S` is homwise weak, `κ_L` is a categorical
equivalence.** -/
theorem kL_t2_of_weak (hκ : kIn X W ≫ κ = uS X W)
    (hc : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS κ).map a b)) :
    CET.T2 (kL κ) := by
  have hia := ℓq_innerAnodyne (KW X W)
  have hw : ∀ v v' : (KW X W) _⦋0⦌, SSetW.IsWeakEquivalence
      ((AdjunctDwyerKanEquivalence.extS (kL κ)).map (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v)))
        (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v')))) := by
    intro v v'
    have h1 := hc (ForgetEnrichment.of _ (Rig.mk v)) (ForgetEnrichment.of _ (Rig.mk v'))
    rw [← rig_ell_kL] at h1
    have h2 := HomwiseAnodyneRigidification.rig_hom_weak_of_innerAnodyne (ellW X W) hia v v'
    have h1' : SSetW.IsWeakEquivalence ((rigS (ellW X W)).map (ForgetEnrichment.of _ (Rig.mk v))
        (ForgetEnrichment.of _ (Rig.mk v')) ≫ (AdjunctDwyerKanEquivalence.extS (kL κ)).map
          (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v)))
          (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v')))) := h1
    exact SSetW.IsWeakEquivalence.of_comp_right h2 h1'
  have hw' : ∀ A B : RigS (Lq.obj (KW X W)),
      SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kL κ)).map A B) := by
    intro A B
    obtain ⟨a, ha⟩ := ia_vertex_surj hia (ForgetEnrichment.to _ A).as
    obtain ⟨b, hb⟩ := ia_vertex_surj hia (ForgetEnrichment.to _ B).as
    have eA : A = ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ a)) := by
      rw [ha]; rfl
    have eB : B = ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ b)) := by
      rw [hb]; rfl
    rw [eA, eB]
    exact hw a b
  have hfac : kIn X W ≫ ellW X W ≫ kL κ = uS X W := by rw [kL_fac, hκ]
  have hs : Function.Surjective (AdjunctDwyerKanEquivalence.extS (kL κ)).obj := by
    intro y
    refine ⟨ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ ((kIn X W).app _
      (ComposableArrows.mk₀ (ofQ (C := SC X W) y))))), ?_⟩
    have e := congrArg (fun g => (g.app (op ⦋0⦌) (ComposableArrows.mk₀ (ofQ (C := SC X W) y))).obj
      (SimplicialThickening.mk (ULift.up 0))) hfac
    exact e
  have h1 := AdjunctDwyerKanEquivalence.t2_of_extS_weak (kL κ) hw' hs
  have : (SimplicialNerve (QCat (QCat (SC X W)))).Quasicategory := CoherentNerveDwyerKanRecognition.nerve_quasicategory
  have hu : CET.T2 (CoherentNerveDwyerKanRecognition.hcF (unit (QCat (SC X W)))) :=
    (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence (unit (QCat (SC X W)))
      (HammockEnrichmentDwyerKan.DK.isDKEquivalence_of_weak unit_weak unit_obj_bijective.2)).2
  exact HammockUniversalProperty.t2_of_comp_right hu h1

lemma classRestrW_uS_eq (hκ : kIn X W ≫ κ = uS X W) (D : SSet.{u}) [D.Quasicategory] :
    classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
      (FreeResolutionClassBijection.uS_marked' X W) D =
        fun c => classRestrKW X W D (classRestr (ellW X W) D (classRestr (kL κ) D c)) := by
  funext c
  apply Subtype.ext
  change classRestr (uS X W) D c = classRestr (kIn X W) D _
  have e : uS X W = kIn X W ≫ ellW X W ≫ kL κ := by rw [kL_fac, hκ]
  rw [e, FreeResolutionClassBijection.classRestr_comp, FreeResolutionClassBijection.classRestr_comp]

/-- **R6 for an arbitrary extension `κ` of `u_S`.** -/
theorem classBij_of_ext_weak (hκ : kIn X W ≫ κ = uS X W)
    (hc : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS κ).map a b))
    (D : SSet.{u}) [D.Quasicategory] :
    Function.Bijective (classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
      (FreeResolutionClassBijection.uS_marked' X W) D) := by
  have h1 := FreeResolutionClassBijection.classRestr_bijective_of_t2 D (kL κ) (kL_t2_of_weak hκ hc)
  have h2 := classRestr_bijective_of_ia D (ellW X W) (ℓq_innerAnodyne _)
  have h3 := classRestrKW_bijective (X := X) (W := W) (D := D)
  rw [classRestrW_uS_eq hκ D]
  exact h3.comp (h2.comp h1)

/-- **Converse of R6 for an arbitrary extension `κ` of `u_S`.** -/
theorem ext_weak_of_classBij (hκ : kIn X W ≫ κ = uS X W)
    (hbij : ∀ (D : SSet.{u}) [D.Quasicategory],
      Function.Bijective (classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
        (FreeResolutionClassBijection.uS_marked' X W) D))
    (a b : RigS (KW X W)) : SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS κ).map a b) := by
  have hL : ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (classRestr (kL κ) D) := by
    intro D _
    have h2 := classRestr_bijective_of_ia D (ellW X W) (ℓq_innerAnodyne _)
    have h3 := classRestrKW_bijective (X := X) (W := W) (D := D)
    have hb := hbij D
    rw [classRestrW_uS_eq hκ D] at hb
    have hb2 : Function.Bijective (classRestr (ellW X W) D ∘ classRestr (kL κ) D) :=
      (Function.Bijective.of_comp_iff' h3 _).1 hb
    exact (Function.Bijective.of_comp_iff' h2 _).1 hb2
  have ht := t2_of_classRestr_bijective (kL κ) hL
  have : (SimplicialNerve (QCat (QCat (SC X W)))).Quasicategory := CoherentNerveDwyerKanRecognition.nerve_quasicategory
  have hu : CET.T2 (CoherentNerveDwyerKanRecognition.hcF (unit (QCat (SC X W)))) :=
    (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence (unit (QCat (SC X W)))
      (HammockEnrichmentDwyerKan.DK.isDKEquivalence_of_weak unit_weak unit_obj_bijective.2)).2
  have hw := AdjunctDwyerKanEquivalence.extS_weak_of_t2 (kL κ) (HammockUniversalProperty.t2_comp ht hu)
  rw [← rig_ell_kL]
  exact (HomwiseAnodyneRigidification.rig_hom_weak_of_innerAnodyne (ellW X W) (ℓq_innerAnodyne _) _ _).comp (hw _ _)

/-- **(c) does not depend on the extension**: for any `κ` with `kIn ≫ κ = u_S`, homwise
weakness of its adjunct is equivalent to (c) for the chosen `κ_W`. -/
theorem ext_weak_iff_kappaW_weak (hκ : kIn X W ≫ κ = uS X W) :
    (∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS κ).map a b)) ↔
      ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaW X W)).map a b) :=
  ⟨fun hc => kappaW_weak_of_classBij X W fun D _ => classBij_of_ext_weak hκ hc D,
    fun hc => ext_weak_of_classBij hκ fun D _ => classBij_uS_of_kappaW_weak X W hc D⟩

end StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
