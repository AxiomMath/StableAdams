module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Basic
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.UniversalProperty
public import StableAdams.AlgebraicTopology.SimplicialCategory.FreeResolution.SourceCategoricalEquivalence
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.AdjunctOfEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JInverseTwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.Localization.ClassBijectionReduction
import StableAdams.AlgebraicTopology.Quasicategory.Localization.ClassBijectionTransfer
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.InnerAnodyneMappingSpace
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Replacement.Span
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.Filtration
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
import StableAdams.AlgebraicTopology.SimplicialNerve.DwyerKanEquivalence
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comparison `κ_W : K_W ⟶ N_hc Q S` and the reduction of (C*) to one strict statement

* `classRestr_bijective_of_crWeak` (generic): if core restriction along `t` is a weak
  equivalence, `t^*` is bijective on `J`-classes; in particular along every inner anodyne map
  (`classRestr_bijective_of_ia`).
* **`kappaW`**, **`kappaW_kIn`**: `κ_W : K_W ⟶ N_hc Q S(C, W)` with `kIn ≫ κ_W = u_S`
  (extensions of the marked edges `u_S(w)` over `J`).
* `kappaL`, `kappaL_fac`: the extension of `κ_W` along the inner anodyne replacement
  `ℓ : K_W ⟶ L K_W`.
* **`kappaL_t2_of_weak`**: if the adjunct `𝔖 K_W ⥤ Q S` of `κ_W` is a weak equivalence on every
  hom, then `κ_L : L K_W ⟶ N_hc Q S` is a categorical equivalence.
* **`classBij_uS_of_kappaW_weak`**, **`stdLocUniversality_of_kappaW_weak`** (R6, conditional on
  the displayed strict hypothesis (c)): the all-target class bijection for `u_S`, hence
  `HammockUniversalProperty.StdLocUniversality X W`.
* **`kappaW_weak_of_classBij`** (converse of R6): the all-target class bijection for `u_S` gives the
  strict hypothesis (c), since a map of quasicategories which is bijective on classes into every
  quasicategory is a categorical equivalence (`t2_of_classRestr_bijective`).

Nothing here uses the hammock or full-localization universal property.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MorphismProperty SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement

section Generic

variable {A A' : SSet.{u}} (D : SSet.{u}) [D.Quasicategory]

/-- **Bijectivity on classes from a weak core restriction.** -/
theorem classRestr_bijective_of_crWeak (t : A ⟶ A')
    (h : SSetW.IsWeakEquivalence (CoreRes.cr D t)) : Function.Bijective (classRestr t D) := by
  have h4 := h.bijective_mapπ₀
  constructor
  · intro c₁ c₂ hc
    obtain ⟨x, rfl⟩ := FreeResolutionClassBijection.jClass_surjective D A' c₁
    obtain ⟨y, rfl⟩ := FreeResolutionClassBijection.jClass_surjective D A' c₂
    rw [classRestr_jClass, classRestr_jClass, jClass_eq_iff] at hc
    rw [jClass_eq_iff]
    apply h4.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, FreeResolutionClassBijection.cr_cv', FreeResolutionClassBijection.cr_cv', hc]
  · intro c
    obtain ⟨y, rfl⟩ := FreeResolutionClassBijection.jClass_surjective D A c
    obtain ⟨p, hp⟩ := h4.2 (SSet.π₀.mk (cv y))
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective p
    have hv : v = cv v.1 := rfl
    refine ⟨jClass A' D v.1, ?_⟩
    rw [classRestr_jClass, jClass_eq_iff, ← FreeResolutionClassBijection.cr_cv', ← hv, ← SSet.mapπ₀_mk, hp]

/-- Restriction along an inner anodyne map is bijective on classes. -/
theorem classRestr_bijective_of_ia (t : A ⟶ A') (ht : innerAnodyneExtensions t) :
    Function.Bijective (classRestr t D) :=
  classRestr_bijective_of_crWeak D t (cr_weak_of_ia D t ht)

end Generic

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

section Kappa

lemma uS_wE_equiv (w : WIdx X W) :
    IsEquivEdge (SSet.Edge.mk' (SSet.yonedaEquiv (wE w ≫ uS X W))) := by
  rw [SSet.yonedaEquiv_comp]
  simp only [wE]
  exact FreeResolutionClassBijection.uS_marked' X W w.1 w.2

/-- **`κ_W : K_W ⟶ N_hc Q S(C, W)`**, extending `u_S` over the `J`'s. -/
def kappaW : KW X W ⟶ SimplicialNerve (QCat (SC X W)) :=
  descKW (uS X W) (fun w => (extend_to_J (wE w ≫ uS X W) (uS_wE_equiv X W w)).choose)
    (fun w => (extend_to_J (wE w ≫ uS X W) (uS_wE_equiv X W w)).choose_spec.symm)

/-- **The triangle `kIn ≫ κ_W = u_S`.** -/
theorem kappaW_kIn : kIn X W ≫ kappaW X W = uS X W := kIn_descKW _ _ _

/-- The inner anodyne replacement `ℓ : K_W ⟶ L K_W`. -/
abbrev ellW : KW X W ⟶ Lq.obj (KW X W) := ℓq.app (KW X W)

lemma kappa_sq : CommSq (kappaW X W) (ellW X W)
    (terminal.from (SimplicialNerve (QCat (SC X W)))) (terminal.from _) :=
  ⟨terminal.hom_ext _ _⟩

instance kappa_hasLift : (kappa_sq X W).HasLift := by
  have : HasLiftingProperty (ellW X W) (terminal.from (SimplicialNerve (QCat (SC X W)))) :=
    ℓq_innerAnodyne _ _ ((quasicategory_iff_innerFibration _).1 inferInstance).mem
  infer_instance

/-- **`κ_L : L K_W ⟶ N_hc Q S`**, extending `κ_W` along `ℓ`. -/
def kappaL : Lq.obj (KW X W) ⟶ SimplicialNerve (QCat (SC X W)) :=
  (kappa_sq X W).lift

lemma kappaL_fac : ellW X W ≫ kappaL X W = kappaW X W :=
  (kappa_sq X W).fac_left

lemma uS_fac : kIn X W ≫ ellW X W ≫ kappaL X W = uS X W := by
  rw [kappaL_fac, kappaW_kIn]

end Kappa

section Reduction

lemma rig_ell_kappaL :
    (rigS (ellW X W)).comp SSet.{u} (AdjunctDwyerKanEquivalence.extS (kappaL X W)) = AdjunctDwyerKanEquivalence.extS (kappaW X W) := by
  apply eqS_of_eta
  rw [eta_hcF_rigS, AdjunctDwyerKanEquivalence.eta_hcF_extS, AdjunctDwyerKanEquivalence.eta_hcF_extS, kappaL_fac]

/-- **If the adjunct of `κ_W` is homwise weak, then `κ_L` is a categorical equivalence.** -/
theorem kappaL_t2_of_weak
    (hc : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaW X W)).map a b)) :
    CET.T2 (kappaL X W) := by
  have hia := ℓq_innerAnodyne (KW X W)
  have hw : ∀ v v' : (KW X W) _⦋0⦌, SSetW.IsWeakEquivalence
      ((AdjunctDwyerKanEquivalence.extS (kappaL X W)).map (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v)))
        (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v')))) := by
    intro v v'
    have h1 := hc (ForgetEnrichment.of _ (Rig.mk v)) (ForgetEnrichment.of _ (Rig.mk v'))
    rw [← rig_ell_kappaL] at h1
    have h2 := HomwiseAnodyneRigidification.rig_hom_weak_of_innerAnodyne (ellW X W) hia v v'
    have h1' : SSetW.IsWeakEquivalence ((rigS (ellW X W)).map (ForgetEnrichment.of _ (Rig.mk v))
        (ForgetEnrichment.of _ (Rig.mk v')) ≫ (AdjunctDwyerKanEquivalence.extS (kappaL X W)).map
          (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v)))
          (ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ v')))) := h1
    exact SSetW.IsWeakEquivalence.of_comp_right h2 h1'
  have hw' : ∀ A B : RigS (Lq.obj (KW X W)),
      SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaL X W)).map A B) := by
    intro A B
    obtain ⟨a, ha⟩ := ia_vertex_surj hia (ForgetEnrichment.to _ A).as
    obtain ⟨b, hb⟩ := ia_vertex_surj hia (ForgetEnrichment.to _ B).as
    have eA : A = ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ a)) := by
      rw [ha]; rfl
    have eB : B = ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ b)) := by
      rw [hb]; rfl
    rw [eA, eB]
    exact hw a b
  have hs : Function.Surjective (AdjunctDwyerKanEquivalence.extS (kappaL X W)).obj := by
    intro y
    refine ⟨ForgetEnrichment.of _ (Rig.mk ((ellW X W).app _ ((kIn X W).app _
      (ComposableArrows.mk₀ (ofQ (C := SC X W) y))))), ?_⟩
    have e := congrArg (fun g => (g.app (op ⦋0⦌) (ComposableArrows.mk₀ (ofQ (C := SC X W) y))).obj
      (SimplicialThickening.mk (ULift.up 0))) (uS_fac X W)
    exact e
  have h1 := AdjunctDwyerKanEquivalence.t2_of_extS_weak (kappaL X W) hw' hs
  have : (SimplicialNerve (QCat (QCat (SC X W)))).Quasicategory := CoherentNerveDwyerKanRecognition.nerve_quasicategory
  have hu : CET.T2 (CoherentNerveDwyerKanRecognition.hcF (unit (QCat (SC X W)))) :=
    (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence (unit (QCat (SC X W)))
      (HammockEnrichmentDwyerKan.DK.isDKEquivalence_of_weak unit_weak unit_obj_bijective.2)).2
  exact HammockUniversalProperty.t2_of_comp_right hu h1

/-- **R6 (conditional on the strict statement (c)): the all-target class bijection for `u_S`.** -/
theorem classBij_uS_of_kappaW_weak
    (hc : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaW X W)).map a b))
    (D : SSet.{u}) [D.Quasicategory] :
    Function.Bijective (classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
      (FreeResolutionClassBijection.uS_marked' X W) D) := by
  have h1 := FreeResolutionClassBijection.classRestr_bijective_of_t2 D (kappaL X W) (kappaL_t2_of_weak X W hc)
  have h2 := classRestr_bijective_of_ia D (ellW X W) (ℓq_innerAnodyne _)
  have h3 := classRestrKW_bijective (X := X) (W := W) (D := D)
  have e : ∀ c, classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
      (FreeResolutionClassBijection.uS_marked' X W) D c =
        classRestrKW X W D (classRestr (ellW X W) D (classRestr (kappaL X W) D c)) := by
    intro c
    apply Subtype.ext
    change classRestr (uS X W) D c = classRestr (kIn X W) D _
    rw [← uS_fac, FreeResolutionClassBijection.classRestr_comp, FreeResolutionClassBijection.classRestr_comp]
  have hcomp : Function.Bijective (fun c => classRestrKW X W D (classRestr (ellW X W) D
      (classRestr (kappaL X W) D c))) := h3.comp (h2.comp h1)
  rw [show classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
      (FreeResolutionClassBijection.uS_marked' X W) D = _ from funext e]
  exact hcomp

/-- **R6 (conditional on (c)): `StdLocUniversality X W`.** -/
theorem stdLocUniversality_of_kappaW_weak
    (hc : ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaW X W)).map a b)) :
    HammockUniversalProperty.StdLocUniversality X W :=
  FreeResolutionClassBijection.stdLocUniversality_of_classBij X W fun D _ => classBij_uS_of_kappaW_weak X W hc D

end Reduction

section Converse

/-- **A map of quasicategories bijective on classes into every quasicategory is a categorical
equivalence** (through the core-components test `CET.T4`). -/
theorem t2_of_classRestr_bijective {A A' : SSet.{u}} [A.Quasicategory] [A'.Quasicategory]
    (t : A ⟶ A') (h : ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (classRestr t D)) :
    CET.T2 t := by
  refine CET.t4_t2 t fun D _ => ?_
  have hb := h D
  constructor
  · intro p q hpq
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective q
    have hx : x = cv x.1 := rfl
    have hy : y = cv y.1 := rfl
    rw [hx, hy, SSet.mapπ₀_mk, SSet.mapπ₀_mk, FreeResolutionClassBijection.cr_cv', FreeResolutionClassBijection.cr_cv',
      ← jClass_eq_iff, ← classRestr_jClass, ← classRestr_jClass] at hpq
    rw [hx, hy, ← jClass_eq_iff]
    exact hb.1 hpq
  · intro p
    obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective p
    obtain ⟨c, hc⟩ := hb.2 (jClass A D y.1)
    obtain ⟨x, rfl⟩ := FreeResolutionClassBijection.jClass_surjective D A' c
    refine ⟨SSet.π₀.mk (cv x), ?_⟩
    rw [classRestr_jClass, jClass_eq_iff] at hc
    rw [SSet.mapπ₀_mk, FreeResolutionClassBijection.cr_cv', hc]
    rfl

/-- **Converse of R6**: the all-target class bijection for `u_S` forces the strict statement (c).
So (c) is exactly the remaining content of (C*). -/
theorem kappaW_weak_of_classBij
    (hbij : ∀ (D : SSet.{u}) [D.Quasicategory],
      Function.Bijective (classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
        (FreeResolutionClassBijection.uS_marked' X W) D))
    (a b : RigS (KW X W)) : SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaW X W)).map a b) := by
  have hL : ∀ (D : SSet.{u}) [D.Quasicategory], Function.Bijective (classRestr (kappaL X W) D) := by
    intro D _
    have h2 := classRestr_bijective_of_ia D (ellW X W) (ℓq_innerAnodyne _)
    have h3 := classRestrKW_bijective (X := X) (W := W) (D := D)
    have e : ∀ c, classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
        (FreeResolutionClassBijection.uS_marked' X W) D c =
          classRestrKW X W D (classRestr (ellW X W) D (classRestr (kappaL X W) D c)) := by
      intro c
      apply Subtype.ext
      change classRestr (uS X W) D c = classRestr (kIn X W) D _
      rw [← uS_fac, FreeResolutionClassBijection.classRestr_comp, FreeResolutionClassBijection.classRestr_comp]
    have hb := hbij D
    rw [show classRestrW (uS X W) (MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W)
        (FreeResolutionClassBijection.uS_marked' X W) D = _ from funext e] at hb
    have hb2 : Function.Bijective (classRestr (ellW X W) D ∘ classRestr (kappaL X W) D) :=
      (Function.Bijective.of_comp_iff' h3 _).1 hb
    exact (Function.Bijective.of_comp_iff' h2 _).1 hb2
  have ht := t2_of_classRestr_bijective (kappaL X W) hL
  have : (SimplicialNerve (QCat (QCat (SC X W)))).Quasicategory := CoherentNerveDwyerKanRecognition.nerve_quasicategory
  have hu : CET.T2 (CoherentNerveDwyerKanRecognition.hcF (unit (QCat (SC X W)))) :=
    (CoherentNerveDwyerKanRecognition.isCatEquivJ_hcMap_of_isDKEquivalence (unit (QCat (SC X W)))
      (HammockEnrichmentDwyerKan.DK.isDKEquivalence_of_weak unit_weak unit_obj_bijective.2)).2
  have hw := AdjunctDwyerKanEquivalence.extS_weak_of_t2 (kappaL X W) (HammockUniversalProperty.t2_comp ht hu)
  rw [← rig_ell_kappaL]
  exact (HomwiseAnodyneRigidification.rig_hom_weak_of_innerAnodyne (ellW X W) (ℓq_innerAnodyne _) _ _).comp (hw _ _)

end Converse

end StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
