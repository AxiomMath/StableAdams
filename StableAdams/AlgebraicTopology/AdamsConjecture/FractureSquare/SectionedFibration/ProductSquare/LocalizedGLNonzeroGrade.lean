module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.FracturePullback.SingularRealization
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.LocalizedGLMayModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLLevelHomotopyEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.ProductSquare.LocalizedMayModelRigidBundle
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesianInvariance
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianDropFactor
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.PolarDeformationRetraction
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ModP

/-!
# Clause (2) of `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at every nonzero grade

At a nonzero grade `I`, some pushed singleton grades `I_t` (`t ∈ Sv U`) may vanish. There the target sections of
`glDiskRigidSections` are collapsed (points) and so are the rank-zero rigid sections of the actual bundle; the literal `𝒫_p`
of a point is a point. The corresponding factors are dropped from both product squares
(`isOrdHomotopyCartesian_pair_iff_sub`) and the positive subfamily runs through `isOrdHC_PU_glDiskRigidSections_iff_may`, `isOrdHC_PU_may_iff_rigid_sub` and `isOrdHC_PU_rigid`.

* `sub_SphT`, `sub_MU`, `subComposable`, **`lsub_rigidGL_zero`**, `rigidGL_vtx`: the rigid sections of rank zero
  are levelwise points with a vertex (`𝕊^0 = *`, `GL_0 = 1`, `μ_I(T) = 0`);
* `pUp_point`, `pUp_SR_point`: `𝒫_p` and `𝒫_p ∘ Sing |·|` of a pointed levelwise point is a point;
* `Iv_zero_of_push`: a vanishing pushed singleton grade is a vanishing coordinate;
* `isOrdHC_PU_may_iff_rigid_sub`: for any family in `Sv U` (not only an enumeration), the literal
  `𝒫_p` clause (2) square of the realized May model is homotopy cartesian iff that of the actual
  rigid bundle is;
* **`clause2HC_componentwisePLocalization_glDiskRigidSections_ne`**: for a nonzero grade `I`, an enumeration `s` of `Sv U` and a vertex of the source
  section, `SecU.Clause2HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭) eT)).X I U (fun r => FinPt.proj n (s r))`, with no hypothesis on
  the pushed grades.
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

universe u

open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS (LSub)

theorem sub_SphT : ∀ i, i = 0 → Subsingleton (SphT i) := by
  rintro _ rfl; exact inferInstanceAs (Subsingleton PUnit)

theorem sub_MU : ∀ i, i = 0 → Subsingleton (MatrixUnits i) := by
  rintro _ rfl; infer_instance

theorem subComposable (A : ArrowCat.{u}) [Subsingleton A.Ob] [Subsingleton A.Mor] (n : ℕ) :
    Subsingleton (ComposableArrows A.Obj n) := by
  have : ∀ a b : A.Obj, Subsingleton (a ⟶ b) := fun a b =>
    ⟨fun f g => ArrowCat.Hom.ext (Subsingleton.elim _ _)⟩
  exact ⟨fun F G => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)⟩

/-- **The rank-zero rigid sections are levelwise points.** -/
theorem lsub_rigidGL_zero {m : ℕ} (J : Fin m → ℕ) (hJ : ∀ t, J t = 0) (R : Finset (Fin m)) :
    LSub (SSet.uliftFunctor.{1, 0}.obj (rigidGL m J R).actionCat.singNerve) := by
  intro Δ
  have h1 : ∀ t, Subsingleton (SphT (J t)) := fun t => sub_SphT _ (hJ t)
  have h2 : ∀ t, Subsingleton (MatrixUnits (J t)) := fun t => sub_MU _ (hJ t)
  have h3 : ∀ T : HIdx m, Subsingleton (MatrixUnits (StableAdams.ConnectiveComplexKTheory.muI J T)) := fun T =>
    sub_MU _ (Finset.sum_eq_zero fun t _ => hJ t)
  have : Subsingleton (rigidGL m J R).actionCat.Ob :=
    inferInstanceAs (Subsingleton ((∀ t, ↥(sphSet (J t) _)) × GLPlus m J))
  have : Subsingleton (rigidGL m J R).actionCat.Mor :=
    inferInstanceAs (Subsingleton (((∀ t, ↥(sphSet (J t) _)) × GLPlus m J) × ((∀ t, MatrixUnits (J t)) × GLPlus m J)))
  have := subComposable (rigidGL m J R).actionCat.toArrowCat Δ.unop.len
  have : Subsingleton ((rigidGL m J R).actionCat.internalNerve.obj Δ) :=
    inferInstanceAs (Subsingleton (ComposableArrows (rigidGL m J R).actionCat.Obj _))
  have h5 : Subsingleton ((rigidGL m J R).actionCat.singNerve.obj Δ) :=
    StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.sing_sub ((rigidGL m J R).actionCat.internalNerve.obj Δ) Δ
  exact ⟨fun a b => ULift.ext (h5.elim _ _)⟩

/-- The base vertex of a rigid section. -/
def rigidGL_vtx {m : ℕ} (J : Fin m → ℕ) (R : Finset (Fin m)) :
    (SSet.uliftFunctor.{1, 0}.obj (rigidGL m J R).actionCat.singNerve) _⦋0⦌ :=
  ⟨(rigidGL m J R).actionCat.singBase
    (show (rigidGL m J R).actionCat.Ob from (fun _ => ⟨sphBase _, sphBase_mem _ _⟩, 1)) _⟩

variable (p : ℕ) [Fact p.Prime]

/-- `𝒫_p` of a pointed levelwise point is a point. -/
theorem pUp_point (K : SSet.{u}) (h : LSub K) (v : K _⦋0⦌) : Subsingleton (PUp p K) ∧ Nonempty (PUp p K) := by
  obtain ⟨h1, h2⟩ := pU_point p K h v
  have : Subsingleton ((TopCat.toSSet.obj (PUp p K)) _⦋0⦌) := h1 _
  exact ⟨(TopCat.toSSetObj₀Equiv (X := PUp p K)).symm.subsingleton,
    ⟨TopCat.toSSetObj₀Equiv (h2 _).some⟩⟩

/-- `𝒫_p ∘ Sing |·|` of a pointed levelwise point is a point. -/
theorem pUp_SR_point (K : SSet.{u}) (h : LSub K) (v : K _⦋0⦌) :
    Subsingleton (PUp p (SR.obj K)) ∧ Nonempty (PUp p (SR.obj K)) := by
  have : Subsingleton (SSet.toTop.obj K) := StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.real_sub _ h v
  exact pUp_point p (SR.obj K) (StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.sing_sub (SSet.toTop.obj K))
    ((sSetTopAdj.unit.app K).app _ v)

variable {n : ℕ} (I : Vec n) (U : RS n)

theorem Iv_zero_of_push (t : Fin n) (h : MonoidGamma.push (FinPt.proj n t) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1)) :
    ∀ j, singI (I := Iv I) t j = 0 := fun j => by
  rw [← Iv_push_proj I t, h]; rfl

set_option maxHeartbeats 0 in
/-- For an arbitrary family in the support, the literal `𝒫_p` clause (2) square of the realized May
model is homotopy cartesian iff that of the actual rigid bundle is. -/
theorem isOrdHC_PU_may_iff_rigid_sub {k : ℕ} (s : Fin k → {t // t ∈ Sv U}) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian
        (PUMap p (SR.map (mayLowerU I U (zeroRS n)))).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (SR.map (mayLowerU (MonoidGamma.push (FinPt.proj n (s r).1) I)
          (imageRS (FinPt.proj n (s r).1) I U) (imageRS (FinPt.proj n (s r).1) I (zeroRS n))))).hom)
        (ContinuousMap.pi fun r => (PUMap p (SR.map (mayProjU I U (s r).1))).hom)
        (ContinuousMap.pi fun r => (PUMap p (SR.map (mayProjU I (zeroRS n) (s r).1))).hom)
        (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.pair_square _ _
          (PUMap_hsq p _ _ _ _ (mayProj_lower_SR I U fun r => (s r).1))) ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian
        (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := Iv I) (Sv U) ∅)))).hom
        (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r => (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map
          (rigidRetrGL (I := singI (I := Iv I) (s r).1) Finset.univ ∅)))).hom)
        (ContinuousMap.pi fun r =>
          (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := Iv I) (Sv U) (s r).1)))).hom)
        (ContinuousMap.pi fun r => (PUMap p (SR.map (SSet.uliftFunctor.{1, 0}.map (dBase (I := Iv I) (s r).1)))).hom)
        (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.pair_square _ _ (PUMap_hsq p _ _ _ _ fun r => rigid_e (Sv U) (s r).1)) := by
  have key := isOrdHC_PU_iff_of_weq p
    (SR.map (mayLowerU I U (zeroRS n)))
    (fun r => SR.map (mayLowerU (MonoidGamma.push (FinPt.proj n (s r).1) I)
      (imageRS (FinPt.proj n (s r).1) I U) (imageRS (FinPt.proj n (s r).1) I (zeroRS n))))
    (fun r => SR.map (mayProjU I U (s r).1)) (fun r => SR.map (mayProjU I (zeroRS n) (s r).1))
    (mayProj_lower_SR I U fun r => (s r).1)
    (SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := Iv I) (Sv U) ∅)))
    (fun r => SR.map (SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := singI (I := Iv I) (s r).1) Finset.univ ∅)))
    (fun r => SR.map (SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := Iv I) (Sv U) (s r).1)))
    (fun r => SR.map (SSet.uliftFunctor.{1, 0}.map (dBase (I := Iv I) (s r).1)))
    (fun r => rigid_e (Sv U) (s r).1)
    (SR.map (mayCmpU I U)) (SR.map (phiB I)) (fun r => SR.map (phiE' I U (s r).1 (s r).2))
    (fun r => SR.map (phiB' I (s r).1))
    (sr_face (mayRig_q I U)) (fun r => sr_face (mayRig_q' I U (s r).1 (s r).2))
    (fun r => sr_face (mayRig_d I U (s r).1 (s r).2)) (fun r => sr_face (mayRig_c I (s r).1))
    (weq_SR_map _ (weq_glMayU_rigidGL I U))
    (weq_SR_map _ ((weq_glMayU_rigidGL I (zeroRS n)).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)))
    (fun r => weq_SR_map _ ((weq_glMayU_rigidGL _ _).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)))
    (fun r => weq_SR_map _ ((weq_glMayU_rigidGL _ _).comp (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _)))
  exact key

/-- An enumeration of the positive indices of a finite family. -/
theorem exists_pos_enum {k : ℕ} (P : Fin k → Prop) :
    ∃ (k' : ℕ) (ρ : Fin k' → Fin k), Function.Injective ρ ∧ (∀ r', P (ρ r')) ∧ ∀ r, r ∉ Set.range ρ → ¬ P r := by
  classical
  let e := Fintype.equivFin {r : Fin k // P r}
  refine ⟨Fintype.card {r : Fin k // P r}, fun i => (e.symm i).1,
    Subtype.val_injective.comp e.symm.injective, fun i => (e.symm i).2, fun r hr hP => hr ⟨e ⟨r, hP⟩, ?_⟩⟩
  simp

set_option maxHeartbeats 0 in
/-- **Clause (2) for `componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization 𝟭))` at every nonzero grade**, for an enumeration of the support. -/
theorem clause2HC_componentwisePLocalization_glDiskRigidSections_ne (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hc : ¬ I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n))
    {k : ℕ} (s : Fin k ≃ {t // t ∈ Sv U})
    (y : (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec n I).obj U) _⦋0⦌) :
    Clause2HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X I U (fun r => FinPt.proj n (s r).1) := by
  obtain ⟨k', ρ, hρ, hpos, hzero⟩ := exists_pos_enum
    (fun r => ¬ MonoidGamma.push (FinPt.proj n (s r).1) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1))
  have hz : ∀ r, r ∉ Set.range ρ → MonoidGamma.push (FinPt.proj n (s r).1) I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 1) :=
    fun r hr => not_not.1 (hzero r hr)
  have hrig := (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isOrdHomotopyCartesian_pair_iff_sub _ _
      (PUMap_hsq p _ _ _ _ fun r => rigid_e (Sv U) (s r).1) ρ hρ (fun r hr => by
      have hJ := Iv_zero_of_push I (s r).1 (hz r hr)
      obtain ⟨h1, h2⟩ := pUp_SR_point p _ (lsub_rigidGL_zero _ hJ Finset.univ) (rigidGL_vtx _ _)
      exact ⟨h1, (pUp_SR_point p _ (lsub_rigidGL_zero _ hJ ∅) (rigidGL_vtx _ _)).1, h2⟩)).1
    (isOrdHC_PU_rigid p (Sv U) s)
  have hmay := (isOrdHC_PU_may_iff_rigid_sub p I U (fun r' => s (ρ r'))).2 hrig
  have hrow := (isOrdHC_PU_glDiskRigidSections_iff_may p I U (fun r' => (s (ρ r')).1) eT hc hpos).1 hmay
  refine (clause2HC_componentwisePLocalization_iff p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) I U _).2 ?_
  refine (StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.isOrdHomotopyCartesian_pair_iff_sub _ _
    (PUMap_hsq p _ _ _ _ (lift_tgtRetr_SR (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT) I U fun r => FinPt.proj n (s r).1)) ρ hρ
    (fun r hr => ?_)).2 hrow
  have hE := lsub_glDiskRigidSections_zero eT _ (hz r hr) (imageRS (FinPt.proj n (s r).1) I U)
  have hB := lsub_glDiskRigidSections_zero eT _ (hz r hr) (imageRS (FinPt.proj n (s r).1) I (zeroRS n))
  obtain ⟨h1, h2⟩ := pUp_SR_point p _ hE (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n (s r).1) I U).app _ y)
  exact ⟨h1, (pUp_SR_point p _ hB ((tgtRetr (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X (FinPt.proj n (s r).1) I U).app _
    (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift (FinPt.proj n (s r).1) I U).app _ y))).1, h2⟩

end StableAdams.ArithmeticFractureSquare.FdCoord

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open MonoidalCategory
