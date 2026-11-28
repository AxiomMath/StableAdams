module

public import StableAdams.AlgebraicTopology.GammaSpace.GroupCompletion.SegalComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.JClassifier.ZigzagInvariance
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag.BasePoint
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.HomotopyCategory
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.DetectsStableEquivalence
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.UnderlyingSpace.ToZeroSpace
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
open StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.CBar
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.SpectrumUniverseLift StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.PointNerve StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.PLocalStableAdamsConjecture

theorem placHomotopyGroupMap_surjective_of_path {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (n : ℕ) {a b : X}
    (δ : Path a b) (h : Function.Surjective (homotopyGroupMap (Fin n) f a)) :
    Function.Surjective (homotopyGroupMap (Fin n) f b) := by
  let e := basepointChange (δ.map f.continuous) n
  intro z
  obtain ⟨y, hy⟩ := h (e.symm z)
  refine ⟨basepointChange δ n y, ?_⟩
  have hnat : e (homotopyGroupMap (Fin n) f a y) =
      homotopyGroupMap (Fin n) f b (basepointChange δ n y) :=
    basepointChange_map f δ n y
  rw [← hnat, hy, Equiv.apply_symm_apply]

theorem placSurjOnPi_iff_of_weak_square {A B C D : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    (u : ContinuousMap A B) (v : ContinuousMap C D) (α : ContinuousMap A C) (β : ContinuousMap B D)
    (hα : IsWeakHomotopyEquivalence α) (hβ : IsWeakHomotopyEquivalence β)
    (hsq : β.comp u = v.comp α) (k : ℕ) :
    (∀ a, Function.Surjective (homotopyGroupMap (Fin (k + 1)) u a)) ↔
      ∀ c, Function.Surjective (homotopyGroupMap (Fin (k + 1)) v c) := by
  have htransport (a : A) := congrArg
    (fun t : C(A, D) => Function.Surjective (homotopyGroupMap (Fin (k + 1)) t a)) hsq
  constructor
  · intro hu c
    obtain ⟨z, hz⟩ := hα.1.surjective (ZerothHomotopy.mk c)
    obtain ⟨a, rfl⟩ := Quotient.exists_rep z
    have hpath : Joined (α a) c := Quotient.exact hz
    apply placHomotopyGroupMap_surjective_of_path v (k + 1) hpath.somePath
    have h := (hβ.2 k (u a)).surjective.comp (hu a)
    rw [← StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at h
    have ht := (htransport a).mp h
    rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at ht
    exact Function.Surjective.of_comp ht
  · intro hv a
    have h := (hv (α a)).comp (hα.2 k a).surjective
    rw [← StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at h
    have ht := (htransport a).mpr h
    rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp] at ht
    intro b
    obtain ⟨x, hx⟩ := ht (homotopyGroupMap (Fin (k + 1)) β (u a) b)
    exact ⟨x, (hβ.2 k (u a)).injective hx⟩

/-- The actual rigid grade inclusion followed by the unit of spectrification. -/
def placRigidUnaryEntrance (A : RigSObj.{1}) (grade : Vec 1) :=
  zeroCoefficientTargetInclusion A 1 grade ≫
    PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp A.X.zeroGamma)

/-- The group detection property of an actual unary zero-section entrance. -/
def placUnaryEntranceSurjective (A : RigSObj.{1}) (grade : Vec 1) (k : ℕ) : Prop :=
  ∀ a, Function.Surjective (homotopyGroupMap (Fin (k + 1))
    (SSet.toTop.map (placRigidUnaryEntrance A grade)).hom a)

theorem placRigidUnaryEntrance_natural {A B : RigSObj.{1}} (f : A ⟶ B) (grade : Vec 1) :
    (show RigSHom A.X B.X from f).φ 1 grade (zeroRS 1) ≫ placRigidUnaryEntrance B grade =
      placRigidUnaryEntrance A grade ≫ PtSSet.toSSet.map
        ((Spectrum.qFunctor.map (GammaSpace.nablaMap
          (RigSHom.zeroNat (show RigSHom A.X B.X from f)))).f 0) := by
  let h := RigSHom.zeroNat (show RigSHom A.X B.X from f)
  unfold placRigidUnaryEntrance
  rw [← Category.assoc, zeroCoefficientTargetInclusion_rigHom, Category.assoc, ← Functor.map_comp]
  change _ ≫ PtSSet.toSSet.map (h.hom.app (FinPt.of 1) ≫ _) = _
  rw [SegalGroupCompletionComparison.srcCmp_natural h, Functor.map_comp, ← Category.assoc]
  rfl

/-- A rigid equivalence preserves higher homotopy detection by the actual unary entrance. -/
theorem placUnaryEntranceSurjective_iff_of_equiv {A B : RigSObj.{1}} (f : A ⟶ B)
    (hf : RigSObj.IsEquiv f) (grade : Vec 1) (k : ℕ) :
    placUnaryEntranceSurjective A grade k ↔ placUnaryEntranceSurjective B grade k := by
  let h := RigSHom.zeroNat (show RigSHom A.X B.X from f)
  let α := (show RigSHom A.X B.X from f).φ 1 grade (zeroRS 1)
  let β := PtSSet.toSSet.map ((Spectrum.qFunctor.map (GammaSpace.nablaMap h)).f 0)
  have hα : SSetW.IsWeakEquivalence α := hf 1 grade (zeroRS 1)
  have hw := RelativeCategoryHammocks.levelWeak_le_stableWeak
    (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence h (zeroNat_level_weak_of_isEquiv f hf))
  have hβ : SSetW.IsWeakEquivalence β :=
    ((TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap (GammaSpace.nablaMap h)).1 hw) 0
  have hs := congrArg SSet.toTop.map (placRigidUnaryEntrance_natural f grade)
  rw [Functor.map_comp, Functor.map_comp] at hs
  exact placSurjOnPi_iff_of_weak_square _ _ _ _ hα hβ (congrArg (fun t => t.hom) hs.symm) k

/-- Detection at a unary grade can be transported through the actual fracture ladder. -/
theorem placUnaryEntranceSurjective_iff_of_IsZeroSectionZigzag {A B : RigSObj.{1}} {e}
    (he : IsZeroSectionZigzag A B e) (grade : Vec 1) (k : ℕ) :
    placUnaryEntranceSurjective (RF.obj A) grade k ↔
      placUnaryEntranceSurjective (RF.obj B) grade k := by
  induction he with
  | rel f hf => exact placUnaryEntranceSurjective_iff_of_equiv (RF.map f) (isEquiv_RF_map hf) grade k
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂


/-- The entrance of a grading fibre of any graded Γ-space. -/
def placGradedUnaryEntrance (G : GradedGamma.{1}) (grade : Vec 1) :=
  fv G 1 grade ≫ PtSSet.toSSet.map (SegalGroupCompletionComparison.srcCmp G.E)

def placGradedUnaryEntranceSurjective (G : GradedGamma.{1}) (grade : Vec 1) (k : ℕ) : Prop :=
  ∀ a, Function.Surjective (homotopyGroupMap (Fin (k + 1))
    (SSet.toTop.map (placGradedUnaryEntrance G grade)).hom a)

theorem placGradedUnaryEntranceSurjective_iff_of_weak {G H : GradedGamma.{1}} (f : GradedHom G H)
    (hf : GammaSpace.IsLevelWeakEquivalence f.f.hom) (grade : Vec 1) (k : ℕ) :
    placGradedUnaryEntranceSurjective G grade k ↔ placGradedUnaryEntranceSurjective H grade k := by
  let α := f.fiberMap 1 grade
  let β := PtSSet.toSSet.map ((Spectrum.qFunctor.map (GammaSpace.nablaMap f.f)).f 0)
  have hα : SSetW.IsWeakEquivalence α := fiberMap_weq f 1 grade (hf (FinPt.of 1))
  have hw := RelativeCategoryHammocks.levelWeak_le_stableWeak (StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.nabla_isLevelWeakEquivalence f.f hf)
  have hβ : SSetW.IsWeakEquivalence β :=
    ((TwoSidedGrothendieckInvariance.isStableWeak_iff_isLevelWeak_qMap (GammaSpace.nablaMap f.f)).1 hw) 0
  have hs : α ≫ placGradedUnaryEntrance H grade = placGradedUnaryEntrance G grade ≫ β := by
    unfold placGradedUnaryEntrance
    change f.fiberMap 1 grade ≫ _ ≫ _ = _
    rw [← Category.assoc, fiberMap_fv, Category.assoc, ← Functor.map_comp,
      SegalGroupCompletionComparison.srcCmp_natural, Functor.map_comp, ← Category.assoc]
    rfl
  have h := congrArg SSet.toTop.map hs
  rw [Functor.map_comp, Functor.map_comp] at h
  exact placSurjOnPi_iff_of_weak_square _ _ _ _ hα hβ (congrArg (fun t => t.hom) h.symm) k

/-- The rigid section and its corresponding zero grading fibre give the same test. -/
theorem placUnaryEntranceSurjective_iff_gradingFibre (A : RigSObj.{1}) (grade : Vec 1) (k : ℕ) :
    placUnaryEntranceSurjective A grade k ↔ placGradedUnaryEntranceSurjective A.X.zeroGraded grade k := by
  let α := (zSecIso A 1 grade).hom
  have hs : α ≫ placGradedUnaryEntrance A.X.zeroGraded grade = placRigidUnaryEntrance A grade := by
    unfold placGradedUnaryEntrance placRigidUnaryEntrance zeroCoefficientTargetInclusion
    rw [Category.assoc]
    rfl
  have h := congrArg SSet.toTop.map hs
  rw [Functor.map_comp] at h
  have hα : SSetW.IsWeakEquivalence α := SSetW.isWeakEquivalence_of_isIso _
  refine placSurjOnPi_iff_of_weak_square _ _ _ (ContinuousMap.id _) hα IsWeakHomotopyEquivalence.id ?_ k
  rw [ContinuousMap.id_comp]
  exact congrArg (fun t => t.hom) h.symm

/-- The classical RF row can be tested on the actual lifted localized BGL
through the literal grade-wise weak equivalences of the comparison. -/
theorem placClassicalUnaryEntranceSurjective_iff_liftedBLoc (p : ℕ) [Fact p.Prime]
    (grade : Vec 1) (k : ℕ) :
    placUnaryEntranceSurjective (RF.obj (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex))) grade k ↔
      placGradedUnaryEntranceSurjective (liftedBLocGraded p) grade k := by
  let row := componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet)) analyticBaseVertex)
  rw [← placUnaryEntranceSurjective_iff_of_equiv (ηR.app row) (isEquiv_ηR row),
    placUnaryEntranceSurjective_iff_gradingFibre]
  exact (placGradedUnaryEntranceSurjective_iff_of_weak
    (localizedZTWeakRowZero p analyticBaseVertex) (localizedZTWeakRowZero_levelWeak p analyticBaseVertex) grade k).symm.trans
      ((placGradedUnaryEntranceSurjective_iff_of_weak
        (localizedZTWeakBGLNatZero p) (localizedZTWeakBGLNatZero_levelWeak p) grade k).trans
        (placGradedUnaryEntranceSurjective_iff_of_weak
          (liftedBLocToZero p) (liftedBLocToZero_levelWeak p) grade k).symm)

end StableAdams.PLocalStableAdamsConjecture
