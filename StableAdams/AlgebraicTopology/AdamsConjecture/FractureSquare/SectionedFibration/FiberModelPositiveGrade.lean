module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.FiniteCW
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.Localization.ProductFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.TargetBundleFiber
import StableAdams.Topology.Homotopy.HomotopyGroup.BasepointChange
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.UniversalProperty
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Zigzag
import StableAdams.AlgebraicTopology.Postnikov.StageFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGL
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradeZero
import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.GradedPermutativeCategory
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.PointedFiber
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.PointedFiberTransport
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Topology
open MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.ContData StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
open StableAdams.ArithmeticFractureSquare.TransportedSphereUnitHomology
open StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
open StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.SectionedSmashFibration.SectionedGammaSpace StableAdams.SectionedFibrationInvariance

set_option backward.isDefEq.respectTransparency false

noncomputable section
set_option quotPrecheck false

namespace StableAdams.SectionedFibrationClassification.CBar

variable {n : ℕ} (I : Vec n) (S : RS n)

local notation "K" => TopCat.toSSet.obj (glFib I S)
local notation "V" => Vpt n (Iv I) (Sv S)
local notation "F" => Fpt n (Iv I) (Sv S)

private abbrev glVertex : K _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm (V).base

/-- The marked archived fibre and the marked strict localization of the archived realized fibre. -/
theorem original_glPU_marked_lsFpt (p : ℕ) [Fact p.Prime] :
    PointedWeaklyEquivalent
      ⟨PUp p K, (thetaPU p K).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (glVertex I S))⟩
      ⟨LS (SP p) F, lsBase (SP p) F⟩ := by
  let x := glVertex I S
  let A := XZ K x
  let Y : PSpace.{1} := ⟨SSet.toTop.obj ((pUFunctor p).obj K), varthetaR p K A.base⟩
  haveI := sc_glFib I S
  haveI := sc_sing (glFib I S)
  have h := pi01_of_sc K
  obtain ⟨e, _⟩ := exists_basedHomotopyEquiv_LS p K x h.1 h.2
    (fgπ_sing (glFib I S) (fh_glFib I S) x)
  have he : IsCubicalWeakEquivalence e.toFun :=
    isCubicalWeakEquivalence_of_homotopyEquiv (modelEquiv (SP p) A (B := Y) e.symm).symm
  have heps : StableAdams.ArithmeticFractureSquare.ModP.epsPU p K Y.pt = (thetaPU p K).hom A.base :=
    DFunLike.congr_fun (epsPU_varthetaR p K) A.base
  have hPU : PointedWeaklyEquivalent
      ⟨LS (SP p) A, lsBase (SP p) A⟩ ⟨PUp p K, (thetaPU p K).hom A.base⟩ :=
    .trans _ Y _ (pointed_of_weak e.toFun e.map_base he)
      (pointed_of_weak (StableAdams.ArithmeticFractureSquare.ModP.epsPU p K) heps
        (SingularCounitTriad.isCubicalWeakEquivalence_counit _))
  let c : PtHom A V :=
    ⟨(sSetTopAdj.counit.app (glFib I S)).hom, counit_base (V)⟩
  have hc := isCubicalWeakEquivalence_lsMap (S := SP p)
    (isClosedHEP_real _ _) (hasPointedCWType_real _ _)
    (isClosedHEP_Vpt n (Iv I) (Sv S)) (hasPointedCWType_Vpt n (Iv I) (Sv S))
    c (SingularCounitTriad.isCubicalWeakEquivalence_counit _)
  have hcu : IsCubicalWeakEquivalence (lsMap (SP p) (fibCounitPt n (Iv I) (Sv S))) :=
    weq_localizedCounit n (Iv I) (Sv S) (SP p)
  haveI hSC : SimplyConnectedSpace (PUp p K) :=
    simplyConnected_PU p K x h.1 h.2 (fgπ_sing (glFib I S) (fh_glFib I S) x)
  have hmark := original_marked_of_topWE (TopWE.refl (PUp p K)) hSC
    ((thetaPU p K).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (glVertex I S))) ((thetaPU p K).hom A.base)
  have h1 : PointedWeaklyEquivalent
      ⟨PUp p K, (thetaPU p K).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (glVertex I S))⟩
      ⟨LS (SP p) A, lsBase (SP p) A⟩ :=
    .trans _ _ _ hmark (.symm _ _ hPU)
  have h2 : PointedWeaklyEquivalent ⟨LS (SP p) A, lsBase (SP p) A⟩ ⟨LS (SP p) V, lsBase (SP p) V⟩ :=
    pointed_of_weak (lsMap (SP p) c) (lsMap_base (SP p) c) hc
  have h3 : PointedWeaklyEquivalent ⟨LS (SP p) F, lsBase (SP p) F⟩ ⟨LS (SP p) V, lsBase (SP p) V⟩ :=
    pointed_of_weak (lsMap (SP p) (fibCounitPt n (Iv I) (Sv S)))
      (lsMap_base (SP p) (fibCounitPt n (Iv I) (Sv S))) hcu
  exact .trans _ _ _ h1 (.trans _ _ _ h2 (.symm _ _ h3))

private abbrev fullV (m : ℕ) := Vpt 1 (fun _ ↦ m) Finset.univ
private abbrev fullF (m : ℕ) := Fpt 1 (fun _ ↦ m) Finset.univ

private def fullSphereHomeo (m : ℕ) :
    (fullV (m + 1)).carrier ≃ₜ TopCat.sphere.{1} (2 * (m + 1)) := by
  let e : CS (Fin (m + 1)) ≃ₜ Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (2 * (m + 1) + 1))) 1 := by
    have e₀ := csHomeo (Fin (m + 1))
    rw [Fintype.card_fin] at e₀
    exact e₀
  exact Homeomorph.ulift.trans ((targetFibHomeo (m + 1)).trans
    ((sphTHomeo (m + 1) (Nat.succ_pos m)).symm.trans (e.trans Homeomorph.ulift.symm)))

/-- Each supported coordinate, including rank zero, admits the marked weak comparison map. -/
theorem exists_original_localized_full_factor_map (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ∃ f : C(LS (SP p) (fullF m), RV (singularLocalTwoSphere p) m),
      f (lsBase (SP p) (fullF m)) = rpt (singularLocalTwoSphere p) m ∧
        IsCubicalWeakEquivalence f := by
  cases m with
  | zero =>
    let e : (fullV 0).carrier ≃ₜ SphT 0 := Homeomorph.ulift.trans (targetFibHomeo 0)
    letI : Subsingleton (fullV 0).carrier :=
      ⟨fun a b ↦ e.injective (Subsingleton.elim _ _)⟩
    letI := subsingleton_LS (SP p) (fullV 0)
    letI : Unique (LS (SP p) (fullV 0)) := uniqueOfSubsingleton (lsBase (SP p) (fullV 0))
    letI : Subsingleton (RV (singularLocalTwoSphere p) 0) := subsingleton_RV_zero
    letI : Unique (RV (singularLocalTwoSphere p) 0) :=
      uniqueOfSubsingleton (rpt (singularLocalTwoSphere p) 0)
    let e₀ := Homeomorph.homeomorphOfUnique (LS (SP p) (fullV 0))
      (RV (singularLocalTwoSphere p) 0)
    refine ⟨(e₀ : C(_, _)).comp (lsMap (SP p) (fibCounitPt 1 (fun _ ↦ 0) Finset.univ)),
      Subsingleton.elim _ _, ?_⟩
    exact (isCubicalWeakEquivalence_homeomorph e₀).comp
      (weq_localizedCounit 1 (fun _ ↦ 0) Finset.univ (SP p))
  | succ m =>
    let e := fullSphereHomeo m
    let v := e (fullV (m + 1)).base
    let E := e.trans (LocalizedSmashUnit.spherePointToPole (2 * (m + 1)) v)
    let A := pointedSphere (2 * (m + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (m + 1))))
    let g : PtHom (fullV (m + 1)) A :=
      ⟨⟨⇑E, E.continuous⟩, LocalizedSmashUnit.spherePointToPole_base _ _⟩
    letI : SimplyConnectedSpace A.carrier := sphere_simplyConnected _ (by omega)
    have hg := isCubicalWeakEquivalence_lsMap (S := SP p)
      (isClosedHEP_Vpt 1 _ _) (hasPointedCWType_Vpt 1 _ _) (sphere_pointHEP _ A.base)
      (PostnikovFibers.hasPointedCWType_of_homeomorph
        (hasPointedCWType_Vpt 1 _ _) E g.map_base)
      g (isCubicalWeakEquivalence_homeomorph E)
    let c := fibCounitPt 1 (fun _ ↦ m + 1) Finset.univ
    refine ⟨(originalJStrictSpherePositiveMap p m).comp
      ((lsMap (SP p) g).comp (lsMap (SP p) c)), ?_, ?_⟩
    · change originalJStrictSpherePositiveMap p m
        (lsMap (SP p) g (lsMap (SP p) c (lsBase (SP p) (fullF (m + 1))))) = _
      rw [lsMap_base (SP p) c, lsMap_base (SP p) g,
        original_strict_sphere_positive_map_mark]
    · exact (original_strict_sphere_positive_map_weak p m).comp
        (hg.comp (weq_localizedCounit 1 (fun _ ↦ m + 1) Finset.univ (SP p)))

/-- The archived marked fibre has the actual product of the concrete realized factors. -/
theorem original_glPU_marked_realizedFactors (p : ℕ) [Fact p.Prime] :
    PointedWeaklyEquivalent
      ⟨PUp p K, (thetaPU p K).hom (StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.vertex (glVertex I S))⟩
      ⟨Fobj (realizedFactors (singularLocalTwoSphere p) (fun i ↦ I.val i.succ)) S,
        ptF (realizedFactors (singularLocalTwoSphere p) (fun i ↦ I.val i.succ)) S⟩ := by
  let X := singularLocalTwoSphere p
  let Y := realizedFactors X (fun i ↦ I.val i.succ)
  let k := Fintype.card (Crd S)
  obtain ⟨e⟩ : Nonempty (Fin k ≃ Crd S) := ⟨(Fintype.equivFin (Crd S)).symm⟩
  let u : Crd S ≃ {t // t ∈ Sv S} :=
    ⟨fun j ↦ ⟨j.1, (mem_Sv S j.1).2 j.2⟩,
      fun t ↦ ⟨t.1, (mem_Sv S t.1).1 t.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let s := e.trans u
  let a (r : Fin k) := I.val (e r).val.succ
  choose f hf hw using fun r : Fin k ↦ exists_original_localized_full_factor_map p (a r)
  let T := ∀ j : Crd S, RV X (I.val j.val.succ)
  let reindex : (∀ r : Fin k, RV X (a r)) ≃ₜ T :=
    Homeomorph.piCongrLeft (Y := fun j : Crd S ↦ RV X (I.val j.val.succ)) e
  let pair := lsPairC (SP p) F (fun r ↦ fullF (a r)) (fun r ↦ fibPr (Sv S) (s r).1)
  let g : C(LS (SP p) F, T) := (reindex : C(_, _)).comp ((ContinuousMap.piMap f).comp pair)
  have hg : IsCubicalWeakEquivalence g := by
    have hpair : IsCubicalWeakEquivalence pair := weq_lsFibPair (Sv S) s (SP p)
    have hprod := (StableAdams.SimplicialSpaceRealization.isWeak_iff_cubical _).1
      (StableAdams.SimplicialSpaceRealization.isWeak_piMap f (fun r ↦ (StableAdams.SimplicialSpaceRealization.isWeak_iff_cubical _).2 (hw r)))
    exact (isCubicalWeakEquivalence_homeomorph reindex).comp (hprod.comp hpair)
  letI : IsGeneratedBy tests.{1} (F).carrier := isGeneratedBy_of_uCompactlyGeneratedSpace _
  letI : IsGeneratedBy tests.{1} (LS (SP p) F) := isGeneratedBy_LS (SP p) F
  let sourceHomeo : LS (SP p) F ≃ₜ kify.{1} (LS (SP p) F) :=
    ⟨WithGeneratedByTopology.equiv.symm,
      (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{1}) _).2 continuous_id,
      WithGeneratedByTopology.continuous_equiv⟩
  let targetHomeo : kify.{1} T ≃ₜ Fobj Y S :=
    (StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo T).symm
  let G : C(LS (SP p) F, Fobj Y S) :=
    (targetHomeo : C(_, _)).comp ((kifyMap.{1} g).comp sourceHomeo)
  have hG : IsCubicalWeakEquivalence G :=
    (isCubicalWeakEquivalence_homeomorph targetHomeo).comp
      ((isCubicalWeakEquivalence_kifyMap_iff.2 hg).comp
        (isCubicalWeakEquivalence_homeomorph sourceHomeo))
  have hGpt : G (lsBase (SP p) F) = ptF Y S := by
    apply funext
    intro j
    obtain ⟨r, rfl⟩ := e.surjective j
    change g (lsBase (SP p) F) (e r) = rpt X (a r)
    change reindex (fun i ↦ f i (pair (lsBase (SP p) F) i)) (e r) = _
    rw [show reindex (fun i ↦ f i (pair (lsBase (SP p) F) i)) (e r) =
      f r (pair (lsBase (SP p) F) r) from
        Equiv.piCongrLeft_apply_apply (fun j : Crd S ↦ RV X (I.val j.val.succ)) e
          (fun i ↦ f i (pair (lsBase (SP p) F) i)) r]
    have hpr : pair (lsBase (SP p) F) r = lsBase (SP p) (fullF (a r)) := by
      show lsMap (SP p) (fibPr (Sv S) (s r).1) (lsBase (SP p) F) = _
      exact lsMap_base (SP p) (fibPr (Sv S) (s r).1)
    rw [hpr]
    exact hf r
  exact .trans _ _ _
    (original_glPU_marked_lsFpt I S p) (pointed_of_weak G hGpt hG)

section LiteralRF

open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

local notation "Bpre" => AFS.afsObj (kapAn p E eP eS eE e₁ e₃)
local notation "R₁" => Constr.RF.obj Bpre
local notation "L" => componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)

/-- The literal RF section has the concrete sphere fibre model at every positive grade. -/
theorem original_literal_rf_concrete_hasFibreModel_pos
    (hLadder : RigSObj.WeaklyEquivalent Bpre L) {n : ℕ} (I : Vec n)
    (hI : I ≠ zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    HasFibreModel (R₁).X n I (singularLocalTwoSphere p) := by
  intro S b
  exact .trans _ _ _
    (original_literal_rf_marked_glPU p E eP eS eE e₁ e₃ eT₃ hLadder I hI S b)
    (original_glPU_marked_realizedFactors I S p)

end LiteralRF

end StableAdams.SectionedFibrationClassification.CBar
