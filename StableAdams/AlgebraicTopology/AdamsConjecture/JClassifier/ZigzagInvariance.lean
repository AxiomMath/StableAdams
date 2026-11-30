module

public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.StableJHomomorphism.Defs
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.UnitEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FibrantReplacement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The RF-to-May classifier on the literal zero-section spectrum, and its zigzag invariance

Kitchloo, proof of Theorem 5.12, using the naturality of
`𝔍` from Section 5.

For a source `Bpre` with `hR : IsSectioned X (RF.obj Bpre)` the corrected zero bar
`rfZeroRigidBarGamma Bpre X hR` is a resolution of the literal zero-section Γ-space
`(RF.obj Bpre).X.zeroGamma`: the unit `uB` and `rfZeroRigidBarGammaEval` are level weak
equivalences into the same singular replacement. `zeroSectionToZeroRigidBarIso` is the resulting
isomorphism in the stable homotopy category and `stableMayClassifier` is the strict May classifier
read on the literal zero-section spectrum.

* `zeroNat_level_weak_of_isEquiv`: the zero-section map of an equivalence is a level weak
  equivalence (no extra hypothesis);
* `zeroSectionToZeroRigidBarIso_natural`, `stableMayClassifier_natural`: for `g : Bpre ⟶ Bpre'` with
  `RF.map g` an equivalence, `Ho(∇ zeroNat (RF.map g)) ≫ stableMayClassifier Bpre' = stableMayClassifier Bpre`;
* `IsZeroSectionZigzag`, `stableMayClassifier_zigzag`: along any `RigSObj.WeaklyEquivalent` zigzag there
  is a composite of these zero-section isomorphisms and their inverses carrying one classifier
  to the other.

No ladder rung and no comparison with the one-point-compactification map is asserted here.
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ConnectiveComplexKTheory.MayGamma StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.GammaSpaceConnectedCover StableAdams.SectionedFibrationClassification.CBar

noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace StableAdams.SectionedFibrationClassification.CBar

/-- The zero-section map is the section map at zero support under `zSecIso`. -/
theorem zSecIso_zeroNat {A B : RigSObj.{1}} (h : A ⟶ B) (n : ℕ) (I : Vec n) :
    (zSecIso A n I).hom ≫
        (RigSHom.zeroNatGraded (show RigSHom A.X B.X from h)).fiberMap n I =
      (show RigSHom A.X B.X from h).φ n I (zeroRS n) ≫ (zSecIso B n I).hom := by
  refine NatTrans.ext (funext fun K ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  let hh : RigSHom A.X B.X := h
  have hA : A.X.zeroProjVal n K ((A.X.emb n I (zeroRS n)).app K x).1 = _ :=
    A.X.zeroProjVal_of_inZero n K ⟨I, x, rfl⟩
  have hB : B.X.zeroProjVal n K
      ((B.X.emb n I (zeroRS n)).app K ((hh.φ n I (zeroRS n)).app K x)).1 = _ :=
    B.X.zeroProjVal_of_inZero n K ⟨I, (hh.φ n I (zeroRS n)).app K x, rfl⟩
  have he := congrArg Subtype.val (RigS.appEq (hh.φ_emb n I (zeroRS n)) K x)
  change ((hh.base.f.hom.app (FinPt.of n)).app K).toFun
      (A.X.zeroProjVal n K ((A.X.emb n I (zeroRS n)).app K x).1) =
    B.X.zeroProjVal n K ((B.X.emb n I (zeroRS n)).app K ((hh.φ n I (zeroRS n)).app K x)).1
  rw [hA, hB]
  exact he.symm

/-- The zero-section map of an equivalence of rigid-section objects is a level weak equivalence. -/
theorem zeroNat_level_weak_of_isEquiv {A B : RigSObj.{1}} (h : A ⟶ B) (hh : RigSObj.IsEquiv h) :
    GammaSpace.IsLevelWeakEquivalence (RigSHom.zeroNat (show RigSHom A.X B.X from h)).hom := by
  refine GradedHom.level_weak (RigSHom.zeroNatGraded (show RigSHom A.X B.X from h)) fun n I ↦ ?_
  have e : (RigSHom.zeroNatGraded (show RigSHom A.X B.X from h)).fiberMap n I =
      (zSecIso A n I).inv ≫ (show RigSHom A.X B.X from h).φ n I (zeroRS n) ≫
        (zSecIso B n I).hom := by
    rw [← zSecIso_zeroNat h n I, Iso.inv_hom_id_assoc]
  rw [e]
  exact (SSetW.isWeakEquivalence_of_isIso _).comp
    ((hh n I (zeroRS n)).comp (SSetW.isWeakEquivalence_of_isIso _))

end StableAdams.SectionedFibrationClassification.CBar

namespace StableAdams.PLocalStableAdamsConjecture

private theorem ho_nabla_comp {A B C : GammaSpace.{1}} (f : A ⟶ B) (g : B ⟶ C) :
    Ho.map (GammaSpace.nablaMap (f ≫ g)) =
      Ho.map (GammaSpace.nablaMap f) ≫ Ho.map (GammaSpace.nablaMap g) := by
  change Ho.map (nablaFunctor.map (f ≫ g)) =
    Ho.map (nablaFunctor.map f) ≫ Ho.map (nablaFunctor.map g)
  rw [Functor.map_comp, Functor.map_comp]

section Source

variable (Bpre : RigSObj.{1}) (X : SmashPow.PtSSet.{1}) (hR : IsSectioned X (RF.obj Bpre))

/-- The literal zero-section Γ-space of the RF source. -/
abbrev reedyZeroSection : GammaSpace.{1} := (RF.obj Bpre).X.zeroGamma

/-- The target of the strict May classifier. -/
abbrev mayZero : GammaSpace.{1} := (mayRigSObjK (selfEqFixedSmash X)).X.zeroGamma

/-- The singular unit of the literal zero-section Γ-space, inverted stably. -/
def rfUnitIso :
    Ho.obj ((reedyZeroSection Bpre).nabla : Spectrum.{1}) ≅ Ho.obj ((SgB (reedyZeroSection Bpre)).nabla : Spectrum.{1}) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (GammaSpace.nablaMap (uB (reedyZeroSection Bpre)))
    (RelativeCategoryHammocks.levelWeak_le_stableWeak
      (nabla_isLevelWeakEquivalence (uB (reedyZeroSection Bpre)) (uB_weak (reedyZeroSection Bpre))))

/-- The corrected-bar evaluation, inverted stably. -/
def rfEvalIso :
    Ho.obj ((rfZeroRigidBarGamma Bpre X hR).nabla : Spectrum.{1}) ≅
      Ho.obj ((SgB (reedyZeroSection Bpre)).nabla : Spectrum.{1}) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences
    (GammaSpace.nablaMap (rfZeroRigidBarGammaEval Bpre X hR))
    (RelativeCategoryHammocks.levelWeak_le_stableWeak
      (nabla_isLevelWeakEquivalence (rfZeroRigidBarGammaEval Bpre X hR)
        (original_rf_zero_gamma_eval_level_weak Bpre X hR)))

/-- The corrected zero bar as a resolution of the literal zero-section spectrum. -/
def zeroSectionToZeroRigidBarIso :
    Ho.obj ((reedyZeroSection Bpre).nabla : Spectrum.{1}) ≅
      Ho.obj ((rfZeroRigidBarGamma Bpre X hR).nabla : Spectrum.{1}) :=
  rfUnitIso Bpre ≪≫ (rfEvalIso Bpre X hR).symm

/-- The strict May classifier read on the literal zero-section spectrum. -/
def stableMayClassifier :
    Ho.obj ((reedyZeroSection Bpre).nabla : Spectrum.{1}) ⟶ Ho.obj ((mayZero X).nabla : Spectrum.{1}) :=
  (zeroSectionToZeroRigidBarIso Bpre X hR).hom ≫
    Ho.map (GammaSpace.nablaMap (rfZeroRigidBarMayClassifier Bpre X hR))

theorem zeroSectionToZeroRigidBarIso_hom_classifier :
    (zeroSectionToZeroRigidBarIso Bpre X hR).hom ≫
        Ho.map (GammaSpace.nablaMap (rfZeroRigidBarMayClassifier Bpre X hR)) =
      stableMayClassifier Bpre X hR := rfl

end Source

section Natural

variable {Bpre Bpre' : RigSObj.{1}} (g : Bpre ⟶ Bpre') (X : SmashPow.PtSSet.{1})
  (hR : IsSectioned X (RF.obj Bpre)) (hR' : IsSectioned X (RF.obj Bpre'))
  (hg : RigSObj.IsEquiv (RF.map g))

/-- The literal zero-section map of the RF image of `g`. -/
abbrev rfZeroMap : reedyZeroSection Bpre ⟶ reedyZeroSection Bpre' :=
  RigSHom.zeroNat (show RigSHom (RF.obj Bpre).X (RF.obj Bpre').X from RF.map g)

theorem rfUnit_natural :
    Ho.map (GammaSpace.nablaMap (rfZeroMap g)) ≫ (rfUnitIso Bpre').hom =
      (rfUnitIso Bpre).hom ≫ Ho.map (GammaSpace.nablaMap (originalRFSingularZeroPost g)) := by
  have hu : rfZeroMap g ≫ uB (reedyZeroSection Bpre') = uB (reedyZeroSection Bpre) ≫ originalRFSingularZeroPost g := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext fun Y ↦ uF.naturality ((rfZeroMap g).hom.app Y))
  change Ho.map (GammaSpace.nablaMap (rfZeroMap g)) ≫
      Ho.map (GammaSpace.nablaMap (uB (reedyZeroSection Bpre'))) =
    Ho.map (GammaSpace.nablaMap (uB (reedyZeroSection Bpre))) ≫
      Ho.map (GammaSpace.nablaMap (originalRFSingularZeroPost g))
  rw [← ho_nabla_comp, ← ho_nabla_comp, hu]

theorem rfEval_natural :
    Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaPost g X hR hR' hg)) ≫
        (rfEvalIso Bpre' X hR').hom =
      (rfEvalIso Bpre X hR).hom ≫
        Ho.map (GammaSpace.nablaMap (originalRFSingularZeroPost g)) := by
  change Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaPost g X hR hR' hg)) ≫
      Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaEval Bpre' X hR')) =
    Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaEval Bpre X hR)) ≫
      Ho.map (GammaSpace.nablaMap (originalRFSingularZeroPost g))
  rw [← ho_nabla_comp, ← ho_nabla_comp, original_rf_zero_gamma_eval_post g X hR hR' hg]

/-- The resolution by the corrected zero bar is natural in the source. -/
theorem zeroSectionToZeroRigidBarIso_natural :
    Ho.map (GammaSpace.nablaMap (rfZeroMap g)) ≫ (zeroSectionToZeroRigidBarIso Bpre' X hR').hom =
      (zeroSectionToZeroRigidBarIso Bpre X hR).hom ≫
        Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaPost g X hR hR' hg)) := by
  let u := rfUnitIso Bpre
  let u' := rfUnitIso Bpre'
  let v := rfEvalIso Bpre X hR
  let v' := rfEvalIso Bpre' X hR'
  let z := Ho.map (GammaSpace.nablaMap (rfZeroMap g))
  let s := Ho.map (GammaSpace.nablaMap (originalRFSingularZeroPost g))
  let t := Ho.map (GammaSpace.nablaMap (rfZeroRigidBarGammaPost g X hR hR' hg))
  have h1 : z ≫ u'.hom = u.hom ≫ s := rfUnit_natural g
  have h2 : t ≫ v'.hom = v.hom ≫ s := rfEval_natural g X hR hR' hg
  have h3 : s ≫ v'.inv = v.inv ≫ t := by
    rw [Iso.comp_inv_eq, Category.assoc, h2, Iso.inv_hom_id_assoc]
  change z ≫ (u'.hom ≫ v'.inv) = (u.hom ≫ v.inv) ≫ t
  rw [← Category.assoc, h1, Category.assoc, h3, Category.assoc]

include hg in
/-- The strict May classifier, read on the literal zero-section spectrum, is natural in the
source. -/
theorem stableMayClassifier_natural :
    Ho.map (GammaSpace.nablaMap (rfZeroMap g)) ≫ stableMayClassifier Bpre' X hR' =
      stableMayClassifier Bpre X hR := by
  unfold stableMayClassifier
  rw [← Category.assoc, zeroSectionToZeroRigidBarIso_natural g X hR hR' hg, Category.assoc,
    ← ho_nabla_comp, original_rf_may_classifier_post g X hR hR' hg]

/-- The stable isomorphism of literal zero-section spectra given by an equivalence. -/
def rfZeroMapIso :
    Ho.obj ((reedyZeroSection Bpre).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection Bpre').nabla : Spectrum.{1}) :=
  Localization.isoOfHom Ho RelativeCategoryHammocks.stableWeakEquivalences (GammaSpace.nablaMap (rfZeroMap g))
    (RelativeCategoryHammocks.levelWeak_le_stableWeak
      (nabla_isLevelWeakEquivalence (rfZeroMap g) (zeroNat_level_weak_of_isEquiv (RF.map g) hg)))

end Natural

/-- Composites of the zero-section isomorphisms of equivalences and their inverses. -/
inductive IsZeroSectionZigzag : (A B : RigSObj.{1}) →
    (Ho.obj ((reedyZeroSection A).nabla : Spectrum.{1}) ≅ Ho.obj ((reedyZeroSection B).nabla : Spectrum.{1})) → Prop
  | rel {A B : RigSObj.{1}} (g : A ⟶ B) (hg : RigSObj.IsEquiv g) :
      IsZeroSectionZigzag A B (rfZeroMapIso g (isEquiv_RF_map hg))
  | refl (A : RigSObj.{1}) : IsZeroSectionZigzag A A (Iso.refl _)
  | symm {A B : RigSObj.{1}} {e} : IsZeroSectionZigzag A B e → IsZeroSectionZigzag B A e.symm
  | trans {A B C : RigSObj.{1}} {e e'} :
      IsZeroSectionZigzag A B e → IsZeroSectionZigzag B C e' → IsZeroSectionZigzag A C (e ≪≫ e')

/-- Along a zigzag of equivalences of sources, the classifiers on the literal zero-section
spectra correspond under a composite of the zero-section isomorphisms. -/
theorem stableMayClassifier_zigzag {Bpre Bpre' : RigSObj.{1}}
    (h : RigSObj.WeaklyEquivalent Bpre Bpre') (X : SmashPow.PtSSet.{1}) :
    ∀ (hR : IsSectioned X (RF.obj Bpre)) (hR' : IsSectioned X (RF.obj Bpre')),
      ∃ e : Ho.obj ((reedyZeroSection Bpre).nabla : Spectrum.{1}) ≅
          Ho.obj ((reedyZeroSection Bpre').nabla : Spectrum.{1}),
        IsZeroSectionZigzag Bpre Bpre' e ∧
          e.hom ≫ stableMayClassifier Bpre' X hR' = stableMayClassifier Bpre X hR := by
  induction h with
  | rel A B h =>
    obtain ⟨g, hg⟩ := h
    intro hR hR'
    exact ⟨rfZeroMapIso g (isEquiv_RF_map hg), IsZeroSectionZigzag.rel g hg,
      stableMayClassifier_natural g X hR hR' (isEquiv_RF_map hg)⟩
  | refl A =>
    intro hR hR'
    exact ⟨Iso.refl _, IsZeroSectionZigzag.refl A, Category.id_comp _⟩
  | symm A B _ ih =>
    intro hR hR'
    obtain ⟨e, he, hc⟩ := ih hR' hR
    refine ⟨e.symm, he.symm, ?_⟩
    change e.inv ≫ _ = _
    rw [← hc, Iso.inv_hom_id_assoc]
  | trans A B C hab _ ih jk =>
    intro hR hR'
    have hB : IsSectioned X (RF.obj B) := (replaced_isSectioned_zigzag hab X).1 hR
    obtain ⟨e, he, hc⟩ := ih hR hB
    obtain ⟨e', he', hc'⟩ := jk hB hR'
    refine ⟨e ≪≫ e', he.trans he', ?_⟩
    change (e.hom ≫ e'.hom) ≫ _ = _
    rw [Category.assoc, hc', hc]

/-! ## Naturality of the classifier along every zigzag -/

/-- Every zigzag of zero-section isomorphisms transports sectioning. -/
theorem IsZeroSectionZigzag.isSectioned_iff {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e)
    (X : SmashPow.PtSSet.{1}) : IsSectioned X (RF.obj A) ↔ IsSectioned X (RF.obj B) := by
  induction h with
  | rel g hg => exact replaced_isSectioned_iff g hg X
  | refl A => exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jk => exact ih.trans jk

/-- The classifier on literal zero-section spectra is natural along **every** zigzag, not only
along one chosen composite. -/
theorem stableMayClassifier_zigzag_all {A B : RigSObj.{1}} {e} (h : IsZeroSectionZigzag A B e)
    (X : SmashPow.PtSSet.{1}) :
    ∀ (hA : IsSectioned X (RF.obj A)) (hB : IsSectioned X (RF.obj B)),
      e.hom ≫ stableMayClassifier B X hB = stableMayClassifier A X hA := by
  induction h with
  | rel g hg =>
    intro hA hB
    exact stableMayClassifier_natural g X hA hB (isEquiv_RF_map hg)
  | refl A =>
    intro hA hB
    exact Category.id_comp _
  | symm _ ih =>
    intro hA hB
    rw [← ih hB hA, Iso.symm_hom, Iso.inv_hom_id_assoc]
  | trans hab _ ih jk =>
    intro hA hC
    have hB := (hab.isSectioned_iff X).1 hA
    change (_ ≫ _) ≫ _ = _
    rw [Category.assoc, jk hB hC, ih hA hB]

end StableAdams.PLocalStableAdamsConjecture
