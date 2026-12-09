module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.UniverseLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.CollapseSquare.RowComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleCollapse
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.CylinderHomotopy
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The target comparisons of the glMay → rigid clause-(3) transfer at `T_s`, and the reduction of glDiskRigidSections clause (3)

For a pointed `d`, a grade `I`, `s ≠ 0` and the block `T_s = blockRS d s` with nonempty preimage:

* `Sv_image_blockRS`: the actual graded image `d_I(T_s)` has singleton support `{s - 1}`; `Sv_image_zero`;
* `gamI_eq`: the pushed grade of the rigid model is `Iv (d_* I)` (`gamI_ptD`);
* `tgtCmp`, `baseCmp`: D-side comparison `mayCmpU` at the target sections followed by the grading/support
  identifications into the lifted rigid data `(rigData d I hs).ulift`; weak (`weq_tgtCmp`, `weq_baseCmp`);
* **`tgtCmp_σ`**, **`tgtCmp_ρ`**: they commute strictly with the target zero section and retraction;
* **`clause3HC_glDiskRigidSections_of_secCyl`**: for positive `I` and `d_* I`, positive-grade clause (3) of
  `glDiskRigidSections (singularAnalyticRealization 𝟭 SSet.{0})` at `T_s` follows from section homotopies `HU` on `glMayU(T_s)` (from `glLiftU ≫ tgtCmp`
  to `mayRigNat ≫ ulift (rigData).L`) and `HB` on the base (from `glLiftU ≫ baseCmp` to `mayRigNat ≫ ulift L0`),
  compatible with the target retraction and agreeing on the collapse union. Chain: `clause3HC_glDiskRigidSections_iff_glMay`,
  `C3HC_iff_of_secCyl` (α = `mayRigNat`), `C3HC_ulift_iff`, `rigid_C3HC`.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
  StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma
  StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open scoped MonoidalCategory Simplicial

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

theorem gamI_eq : gamI (ptD d.toFun) (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv I) =
    StableAdams.ConnectiveComplexKTheory.GammaBar.Iv (MonoidGamma.push d I) :=
  funext (gamI_ptD d I)

include hs in
theorem Sv_image_blockRS (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s) :
    StableAdams.ConnectiveComplexKTheory.GammaBar.Sv (imageRS d I (blockRS d s)) = {s.pred hs} := by
  ext u
  simp only [StableAdams.ConnectiveComplexKTheory.GammaBar.Sv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  change u.succ ∈ rigidImage d.toFun 0 I.1 (blockRS d s).carrier ↔ _
  rw [mem_rigidImage]
  constructor
  · rintro (h | ⟨-, ⟨a, ha, hda⟩, -⟩)
    · exact absurd h (Fin.succ_ne_zero u)
    · rcases mem_blockRS.1 ha with rfl | h
      · exact absurd (hda.symm.trans d.map_zero) (Fin.succ_ne_zero u)
      · rw [← Fin.succ_inj, Fin.succ_pred, ← hda, h]
  · rintro rfl
    rw [Fin.succ_pred]
    obtain ⟨t, -, ht⟩ := hne
    exact Or.inr ⟨hs, ⟨t, mem_blockRS.2 (Or.inr ht), ht⟩, fun a ha => Or.inl (mem_blockRS.2 (Or.inr ha))⟩

theorem Sv_image_zero : StableAdams.ConnectiveComplexKTheory.GammaBar.Sv (imageRS d I (zeroRS m)) = ∅ := by
  ext u
  simp only [StableAdams.ConnectiveComplexKTheory.GammaBar.Sv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false]
  rw [imageRS_zero]
  simp [zeroRS, Fin.succ_ne_zero]

theorem ulift_cast {J J' : Fin n → ℕ} {A A' : Finset (Fin n)} (hJ : J = J') (hA : A = A') :
    SSet.uliftFunctor.{1, 0}.obj (rigidGL n J A).actionCat.singNerve =
      SSet.uliftFunctor.{1, 0}.obj (rigidGL n J' A').actionCat.singNerve := by
  subst hJ hA; rfl

/-- Inclusions commute with the grading/support identifications. -/
theorem cast_incl {J J' : Fin n → ℕ} {A A' B B' : Finset (Fin n)} (hJ : J = J') (hA : A = A') (hB : B = B')
    (h : A ⊆ B) (h' : A' ⊆ B') :
    SSet.uliftFunctor.{1, 0}.map (rigidInclGL (I := J) h) ≫ eqToHom (ulift_cast hJ hB) =
      eqToHom (ulift_cast hJ hA) ≫ SSet.uliftFunctor.{1, 0}.map (rigidInclGL (I := J') h') := by
  subst hJ hA hB; simp

/-- Retractions commute with the grading/support identifications. -/
theorem cast_retr {J J' : Fin n → ℕ} {A A' B B' : Finset (Fin n)} (hJ : J = J') (hA : A = A') (hB : B = B') :
    SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := J) B A) ≫ eqToHom (ulift_cast hJ hA) =
      eqToHom (ulift_cast hJ hB) ≫ SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := J') B' A') := by
  subst hJ hA hB; simp

variable (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

/-- The target comparison `glMayU(d_* I, d_I T_s) ⟶ ulift E^{s}_{d(I)}`. -/
def tgtCmp : glMayU (I := MonoidGamma.push d I) (imageRS d I (blockRS d s)) ⟶ (rigData d I hs).ulift.E :=
  mayCmpU (MonoidGamma.push d I) (imageRS d I (blockRS d s)) ≫
    eqToHom (ulift_cast (gamI_eq d I).symm (Sv_image_blockRS d I hs hne))

/-- The base comparison `glMayU(d_* I, 0) ⟶ ulift B_{d(I)}`. -/
def baseCmp : glMayU (I := MonoidGamma.push d I) (imageRS d I (zeroRS m)) ⟶ (rigData d I hs).ulift.B' :=
  mayCmpU (MonoidGamma.push d I) (imageRS d I (zeroRS m)) ≫
    eqToHom (ulift_cast (gamI_eq d I).symm (Sv_image_zero d I))

theorem weq_tgtCmp : SSetW.IsWeakEquivalence (tgtCmp d I hs hne) :=
  (weq_glMayU_rigidGL _ _).comp (SSetW.isWeakEquivalence_of_isIso
    (f := eqToHom (ulift_cast (gamI_eq d I).symm (Sv_image_blockRS d I hs hne))))

theorem weq_baseCmp : SSetW.IsWeakEquivalence (baseCmp d I hs) :=
  (weq_glMayU_rigidGL _ _).comp (SSetW.isWeakEquivalence_of_isIso
    (f := eqToHom (ulift_cast (gamI_eq d I).symm (Sv_image_zero d I))))

set_option maxHeartbeats 4000000 in
/-- **The target comparisons commute with the target zero sections.** -/
theorem tgtCmp_σ : (glMayData d I (blockRS d s)).σ ≫ tgtCmp d I hs hne =
    baseCmp d I hs ≫ (rigData d I hs).ulift.σ := by
  have h1 := cmp_incl (MonoidGamma.push d I) (S := imageRS d I (zeroRS m)) (T := imageRS d I (blockRS d s))
    (rigidImage_mono (zeroRS_le m (blockRS d s)))
  replace h1 := h1.trans (congrArg (mayCmpU _ _ ≫ ·) (congrArg SSet.uliftFunctor.{1, 0}.map
    (rigF_map_incl (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv (MonoidGamma.push d I))
      (S := imageRS d I (zeroRS m)) (T := imageRS d I (blockRS d s)) (rigidImage_mono (zeroRS_le m (blockRS d s))))))
  have h2 := cast_incl (gamI_eq d I).symm (Sv_image_zero d I) (Sv_image_blockRS d I hs hne)
    (svF_mono (rigidImage_mono (zeroRS_le m (blockRS d s)))) (Finset.empty_subset {s.pred hs})
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- **The target comparisons commute with the target retractions.** -/
theorem tgtCmp_ρ : (glMayData d I (blockRS d s)).ρ ≫ baseCmp d I hs =
    tgtCmp d I hs hne ≫ (rigData d I hs).ulift.ρ := by
  have h1 := cmp_retr (MonoidGamma.push d I) (S := imageRS d I (blockRS d s)) (T := imageRS d I (zeroRS m))
    (rigidImage_mono (zeroRS_le m (blockRS d s)))
  replace h1 := h1.trans (congrArg (mayCmpU _ _ ≫ ·) (congrArg SSet.uliftFunctor.{1, 0}.map
    (rigF_map_retr (StableAdams.ConnectiveComplexKTheory.GammaBar.Iv (MonoidGamma.push d I))
      (S := imageRS d I (blockRS d s)) (T := imageRS d I (zeroRS m)) (rigidImage_mono (zeroRS_le m (blockRS d s))))))
  have h2 := cast_retr (gamI_eq d I).symm (Sv_image_zero d I) (Sv_image_blockRS d I hs hne)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)))

set_option maxHeartbeats 4000000 in
/-- **Reduction of positive-grade clause (3) of `glDiskRigidSections (singularAnalyticRealization 𝟭)` at `T_s` to two section homotopies** against the
actual rigid clause-(3) data (all other faces strict, all comparisons weak). -/
theorem clause3HC_glDiskRigidSections_of_secCyl (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m)) (hc' : ¬ MonoidGamma.push d I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    (HU : (glMayF I).obj (blockRS d s) ⊗ Δ[1] ⟶ (rigData d I hs).ulift.E)
    (HB : (glMayF I).obj (zeroRS m) ⊗ Δ[1] ⟶ (rigData d I hs).ulift.B')
    (hU₀ : SSet.ι₀ ≫ HU = (glMayData d I (blockRS d s)).L ≫ tgtCmp d I hs hne)
    (hU₁ : SSet.ι₁ ≫ HU = (mayRigNat I).app (blockRS d s) ≫ (rigData d I hs).ulift.L)
    (hB₀ : SSet.ι₀ ≫ HB = (glMayData d I (blockRS d s)).L0 ≫ baseCmp d I hs)
    (hB₁ : SSet.ι₁ ≫ HB = (mayRigNat I).app (zeroRS m) ≫ (rigData d I hs).ulift.L0)
    (hUρ : HU ≫ (rigData d I hs).ulift.ρ = (fretr (blockRS d s) (glMayF I) ▷ Δ[1]) ≫ HB)
    (hUL : ((fUnion d I (blockRS d s) (glMayF I)).ι ▷ Δ[1]) ≫ HU =
      (fUnionRetr d I (blockRS d s) (glMayF I) ▷ Δ[1]) ≫ (HB ≫ (rigData d I hs).ulift.σ)) :
    StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.Clause3HC (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X d I (blockRS d s) :=
  (clause3HC_glDiskRigidSections_iff_glMay eT d I (blockRS d s) hc hc').2 <|
    (C3HC_iff_of_secCyl (glMayData d I (blockRS d s)) (rigData d I hs).ulift (mayRigNat I)
      (tgtCmp d I hs hne) (baseCmp d I hs) (tgtCmp_σ d I hs hne) (tgtCmp_ρ d I hs hne) HU HB hU₀ hU₁ hB₀ hB₁
      hUρ hUL (fun V _ => weq_mayRigNat I V) (weq_tgtCmp d I hs hne) (weq_baseCmp d I hs)).2
      ((C3HC_ulift_iff (rigData d I hs)).2 (rigid_C3HC d I hs))

end StableAdams.SectionedFibrationClassification.FracQ
