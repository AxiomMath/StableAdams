module

public import StableAdams.Topology.Homotopy.HomotopyPullback.Localization
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Localization.GLQuotientComparison
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRowCospan
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.ZeroGrade
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SimplyConnected
import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.LocalHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Connectivity.RetractiveQuotient
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The FS image of the actual clause (3) square

For the actual positive-grade glDiskRigidSections object `A = AGL eT` (`glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT`, universe 1),
a pointed `d`, `I ≠ 0` and `U`, **`fsClause3HC_glDiskRigidSections_of_base`** proves the homotopy cartesianness of
the literal `FS`-image square

`(FS p).map (pd A.X d I U)`, `(FS p).map (rQuotProj A.X d I U)`, `(FS p).map (tgtRetr A.X d I U)`,
`(FS p).map (A.X.lift d I (zeroRS m))`

from the base clause (3) square `Clause3HC A.X d I U` (the only premise).
This is a statement about the FS image; it is distinct from (and is the right-hand side of)
`clause3HC_componentwisePLocalization_glDiskRigidSections_iff`. Combining the two, **`clause3HC_componentwisePLocalization_glDiskRigidSections_of_base`** gives clause (3) of
`componentwisePLocalization p A` from the base clause (3) square.

Every preservation hypothesis is proved for these exact maps, nothing is assumed about localization
preserving homotopy pullbacks:
* corners: `|Q|` (`glDiskRigidSections_rQuot_sc_finite_pos`), `|B|` (`sec_sc`, `sec_fin` at `I ≠ 0`),
  and the target sections `E_{dI}^{d_I U}`, `E_{dI}^{d_I 0}` at **either** target grade: `push d I ≠ 0`
  by `sec_sc`/`sec_fin`, `push d I = 0` by the degreewise subsingleton collapse
  (`sc_GU_zero`, `fin_GU_zero`), with vertices from the source zero section;
* each realized `ηFS` is an `SP p`-localization on `π_{k+2}` (`sLocM_rz_ηFS`: the counit square
  `ε ∘ |ηFS_X| = θ_{Sing|X|} ∘ |unit_X|` and `pU_endpoint_general`), and each `|FS X|` is simply
  connected with `SP p`-local homotopy (`good_FS`);
* the right leg `tgtRetr` is split by `tgtSec` (so `π_*` of the homotopy pullbacks is the fibre product);
* `isWeakHomotopyEquivalence_hoLift_of_sLoc` and the realization criterion
  `RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized`.
-/

open CategoryTheory Limits AlgebraicTopology Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreLocal

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime]

section Corners

theorem sLocM_mapHom_rfl_of {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x : X} {y : Y} (hf : f x = y) (k : ℕ)
    (h : SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) f (rfl : f x = f x))) :
    SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) f hf) := by
  subst hf
  exact h

theorem sLocM_mapHom_pt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {x x' : X} (hx : x' = x) (k : ℕ)
    (h : SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) f (rfl : f x = f x))) :
    SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) f (rfl : f x' = f x')) := by
  subst hx
  exact h

/-- The counit square: `ε ∘ |ηFS_X| = θ_{Sing|X|} ∘ |unit_X|`. -/
theorem counit_comp_ηFS (X : SSet.{u}) :
    (sSetTopAdj.counit.app (ModP.PUp p (SR.obj X))).hom.comp (SSet.toTop.map ((ηFS p).app X)).hom =
      (ModP.thetaPU p (SR.obj X)).hom.comp (SSet.toTop.map (sSetTopAdj.unit.app X)).hom := by
  have : SSet.toTop.map ((ηFS p).app X) ≫ sSetTopAdj.counit.app (ModP.PUp p (SR.obj X)) =
      SSet.toTop.map (sSetTopAdj.unit.app X) ≫ ModP.thetaPU p (SR.obj X) := by
    change SSet.toTop.map (sSetTopAdj.unit.app X ≫ sSetTopAdj.unit.app (SR.obj X) ≫
      TopCat.toSSet.map (ModP.thetaPU p (SR.obj X))) ≫ _ = _
    simp only [Functor.map_comp, Category.assoc]
    erw [sSetTopAdj.counit.naturality (ModP.thetaPU p (SR.obj X))]
    rw [← Category.assoc (SSet.toTop.map (sSetTopAdj.unit.app (SR.obj X)))]
    erw [sSetTopAdj.left_triangle_components]
    rw [Category.id_comp]
    rfl
  exact congrArg TopCat.Hom.hom this

/-- **The realized FS unit is an `SP p`-localization on `π_{k+2}`** at every realized vertex. -/
theorem sLocM_rz_ηFS (X : SSet.{u}) [SimplyConnectedSpace (SSet.toTop.obj X)]
    (hH : ∀ n : ℕ, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj X)) n))
    (k : ℕ) (y : SSet.toTop.obj X) (hy : ∃ v, ModP.vPt X v = y) :
    SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) (SSet.toTop.map ((ηFS p).app X)).hom
      (rfl : _ = (SSet.toTop.map ((ηFS p).app X)).hom y)) := by
  obtain ⟨v, rfl⟩ := hy
  let K := SR.obj X
  let x := (sSetTopAdj.unit.app X).app _ v
  have : SimplyConnectedSpace (SSet.toTop.obj K) := simplyConnected_real_sing (SSet.toTop.obj X)
  obtain ⟨hψ, -, -⟩ := ModP.pU_endpoint_general p K x (finite_singH_SR X hH)
  obtain ⟨ψ, hψk⟩ := hψ k
  let θ := (ModP.thetaPU p K).hom
  let un := (SSet.toTop.map (sSetTopAdj.unit.app X)).hom
  let ε := (sSetTopAdj.counit.app (ModP.PUp p K)).hom
  let rη := (SSet.toTop.map ((ηFS p).app X)).hom
  have hθ : SLocM p (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) θ (rfl : θ (ModP.vPt K x) = _)) :=
    (sLoc_toAdditive_iff p _).1
      (sLoc_of_tensorEquiv p (MonoidHom.toAdditive (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom θ rfl)) ψ hψk)
  have hpt : un (ModP.vPt X v) = ModP.vPt K x := ModP.vPt_natural _ v
  have hθ' := sLocM_mapHom_pt p θ hpt k hθ
  have hcomp := counit_comp_ηFS p X
  have hpt2 : θ (un (ModP.vPt X v)) = ε (rη (ModP.vPt X v)) :=
    (DFunLike.congr_fun hcomp (ModP.vPt X v)).symm
  have hθ'' := sLocM_mapHom_rfl_of p θ hpt2 k hθ'
  have hu : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) un
      (rfl : un (ModP.vPt X v) = _)) :=
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit X).2 (k + 1) (ModP.vPt X v)
  have h1 := SLocM.comp_bijective p hθ'' hu
  have h2 : SLocM p ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ε rfl).comp
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) rη (rfl : rη (ModP.vPt X v) = _))) :=
    SLocM.congr p (fun t => (mapHom_comp_eq ε rη θ un hcomp rfl rfl rfl hpt2 t).symm) h1
  have hε : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) ε
      (rfl : ε (rη (ModP.vPt X v)) = _)) :=
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit (ModP.PUp p K)).2.2 (k + 2) _
  exact SLocM.of_comp_bijective p hε h2

/-- **The realized FS objects have `SP p`-local higher homotopy** at every point. -/
theorem isLocalMul_FS (K : SSet.{u}) [SimplyConnectedSpace (SSet.toTop.obj K)]
    (hH : ∀ n : ℕ, Module.Finite ℤ (SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj K)) n))
    (k : ℕ) (z : SSet.toTop.obj ((FS p).obj K)) :
    StrictLocalizationFiber.IsLocalMul (ArithmeticFracture.SP p)
      (HomotopyGroup (Fin (k + 2)) (SSet.toTop.obj ((FS p).obj K)) z) := by
  obtain ⟨-, hsc, hl⟩ := good_FS p K hH
  exact (StrictLocalizationFiber.isLocalMul_iff _ _).2
    (isLocal_pi_of_isLocal_singH p (ModP.hasPointedCWType_real _ z) (isLocal_singH_real p _ hl) k)

end Corners

section Row

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

/-- **Target sections at either grade** (zero target grade: degreewise subsingleton collapse). -/
theorem sc_fin_sec_any {n : ℕ} (J : Vec n) (S : RS n)
    (hv : Nonempty ((((AGL eT).X.sec n J).obj S) _⦋0⦌)) :
    SimplyConnectedSpace (SSet.toTop.obj (((AGL eT).X.sec n J).obj S)) ∧
      ∀ k, Module.Finite ℤ (SerreSS.singH (ULift.{1} ℤ)
        (TopCat.of (SSet.toTop.obj (((AGL eT).X.sec n J).obj S))) k) := by
  by_cases hJ : J = zv (FinPt.of n)
  · obtain ⟨y⟩ := hv
    exact ⟨sc_GU_zero (WtopGL n J) hJ S y, fin_GU_zero (WtopGL n J) hJ S y⟩
  · exact ⟨StableAdams.RetractiveQuotientConnectivity.sec_sc eT hJ S, StableAdams.RetractiveQuotientConnectivity.sec_fin eT hJ S⟩

variable {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) {I : Vec m} (hI : I ≠ zv (FinPt.of m)) (U : RS m)

include hI in
/-- **The FS image of the actual clause (3) square is homotopy cartesian, given the base square.** -/
theorem fsClause3HC_glDiskRigidSections_of_base (hbase : Clause3HC (AGL eT).X d I U) :
    ProperModelDerivedPullback.IsHomotopyCartesian ProperModelDerivedPullback.sSetFact ((FS p).map (tgtRetr (AGL eT).X d I U))
      ((FS p).map ((AGL eT).X.lift d I (zeroRS m))) ((FS p).map (pd (AGL eT).X d I U))
      ((FS p).map (rQuotProj (AGL eT).X d I U)) (FS_pd_proj p (AGL eT) d I U) := by
  -- the corners
  obtain ⟨hQsc, hQfin⟩ := StableAdams.RetractiveQuotientConnectivity.glDiskRigidSections_rQuot_sc_finite_pos eT d hI U
  have hBsc := StableAdams.RetractiveQuotientConnectivity.sec_sc eT hI (zeroRS m)
  have hBfin := StableAdams.RetractiveQuotientConnectivity.sec_fin eT hI (zeroRS m)
  obtain ⟨v, -⟩ := StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero.exists_joined_vertex
    (K := ((AGL eT).X.sec m I).obj (zeroRS m)) (Classical.arbitrary _)
  obtain ⟨hTsc, hTfin⟩ := sc_fin_sec_any eT (MonoidGamma.push d I) (imageRS d I (zeroRS m))
    ⟨((AGL eT).X.lift d I (zeroRS m)).app _ v⟩
  obtain ⟨hEsc, hEfin⟩ := sc_fin_sec_any eT (MonoidGamma.push d I) (imageRS d I U)
    ⟨(tgtSec (AGL eT).X d I U).app _ (((AGL eT).X.lift d I (zeroRS m)).app _ v)⟩
  obtain ⟨-, hQ'sc, -⟩ := good_FS p (rQuot (AGL eT).X d I U) hQfin
  obtain ⟨-, hB'sc, -⟩ := good_FS p (((AGL eT).X.sec m I).obj (zeroRS m)) hBfin
  obtain ⟨-, hT'sc, -⟩ := good_FS p (((AGL eT).X.sec n (MonoidGamma.push d I)).obj
    (imageRS d I (zeroRS m))) hTfin
  obtain ⟨-, hE'sc, -⟩ := good_FS p (((AGL eT).X.sec n (MonoidGamma.push d I)).obj
    (imageRS d I U)) hEfin
  -- realization
  rw [RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized]
  have hb := (RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized (pd (AGL eT).X d I U)
    ((AGL eT).X.lift d I (zeroRS m)) (rQuotProj (AGL eT).X d I U) (tgtRetr (AGL eT).X d I U)
    (pd_proj (AGL eT).X d I U)).1 hbase
  refine StableAdams.ArithmeticFractureSquare.BKCompleteness.isWeakHomotopyEquivalence_of_continuousMap ?_
  let x₀ := RestrictedEndRoofComparison.rz (rQuotSec (AGL eT).X d I U) (ModP.vPt _ v)
  have hP := RestrictedEndRoofComparison.rz_w (pd (AGL eT).X d I U) ((AGL eT).X.lift d I (zeroRS m))
    (rQuotProj (AGL eT).X d I U) (tgtRetr (AGL eT).X d I U) (pd_proj (AGL eT).X d I U)
  have hP' := RestrictedEndRoofComparison.rz_w ((FS p).map (pd (AGL eT).X d I U)) ((FS p).map ((AGL eT).X.lift d I (zeroRS m)))
    ((FS p).map (rQuotProj (AGL eT).X d I U)) ((FS p).map (tgtRetr (AGL eT).X d I U))
    (FS_pd_proj p (AGL eT) d I U)
  have h1 : (RestrictedEndRoofComparison.rz ((FS p).map ((AGL eT).X.lift d I (zeroRS m)))).comp
      (RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec m I).obj (zeroRS m)))) =
      (RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))))).comp (RestrictedEndRoofComparison.rz ((AGL eT).X.lift d I (zeroRS m))) := by
    rw [RestrictedEndRoofComparison.rz_comp, RestrictedEndRoofComparison.rz_comp]
    exact congrArg (fun φ => RestrictedEndRoofComparison.rz φ) (ηFS_nat p _).symm
  have h2 : (RestrictedEndRoofComparison.rz ((FS p).map (tgtRetr (AGL eT).X d I U))).comp
      (RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)))) =
      (RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))))).comp (RestrictedEndRoofComparison.rz (tgtRetr (AGL eT).X d I U)) := by
    rw [RestrictedEndRoofComparison.rz_comp, RestrictedEndRoofComparison.rz_comp]
    exact congrArg (fun φ => RestrictedEndRoofComparison.rz φ) (ηFS_nat p _).symm
  have hη1 : (RestrictedEndRoofComparison.rz ((FS p).map (rQuotProj (AGL eT).X d I U))).comp
      (RestrictedEndRoofComparison.rz ((ηFS p).app (rQuot (AGL eT).X d I U))) =
      (RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec m I).obj (zeroRS m)))).comp (RestrictedEndRoofComparison.rz (rQuotProj (AGL eT).X d I U)) := by
    rw [RestrictedEndRoofComparison.rz_comp, RestrictedEndRoofComparison.rz_comp]
    exact congrArg (fun φ => RestrictedEndRoofComparison.rz φ) (ηFS_nat p _).symm
  have hη2 : (RestrictedEndRoofComparison.rz ((FS p).map (pd (AGL eT).X d I U))).comp
      (RestrictedEndRoofComparison.rz ((ηFS p).app (rQuot (AGL eT).X d I U))) =
      (RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)))).comp (RestrictedEndRoofComparison.rz (pd (AGL eT).X d I U)) := by
    rw [RestrictedEndRoofComparison.rz_comp, RestrictedEndRoofComparison.rz_comp]
    exact congrArg (fun φ => RestrictedEndRoofComparison.rz φ) (ηFS_nat p _).symm
  have hσ : (RestrictedEndRoofComparison.rz (tgtRetr (AGL eT).X d I U)).comp (RestrictedEndRoofComparison.rz (tgtSec (AGL eT).X d I U)) =
      ContinuousMap.id _ := by
    rw [RestrictedEndRoofComparison.rz_comp, tgtSec_tgtRetr]
    exact congrArg TopCat.Hom.hom (SSet.toTop.map_id _)
  have hσ' : (RestrictedEndRoofComparison.rz ((FS p).map (tgtRetr (AGL eT).X d I U))).comp
      (RestrictedEndRoofComparison.rz ((FS p).map (tgtSec (AGL eT).X d I U))) = ContinuousMap.id _ := by
    rw [RestrictedEndRoofComparison.rz_comp, ← Functor.map_comp, tgtSec_tgtRetr, CategoryTheory.Functor.map_id]
    exact congrArg TopCat.Hom.hom (SSet.toTop.map_id _)
  have hc₀ := section_fix _ hσ (c₀ := RestrictedEndRoofComparison.rz (pd (AGL eT).X d I U) x₀)
    ⟨RestrictedEndRoofComparison.rz ((AGL eT).X.lift d I (zeroRS m)) (ModP.vPt _ v), by
      rw [RestrictedEndRoofComparison.rz_comp_apply, RestrictedEndRoofComparison.rz_comp_apply, quotSec_pd]⟩
  have hmor : (AGL eT).X.lift d I (zeroRS m) ≫ (ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))) ≫ (FS p).map (tgtSec (AGL eT).X d I U) =
      rQuotSec (AGL eT).X d I U ≫ (ηFS p).app (rQuot (AGL eT).X d I U) ≫ (FS p).map (pd (AGL eT).X d I U) :=
    calc (AGL eT).X.lift d I (zeroRS m) ≫ (ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m))) ≫ (FS p).map (tgtSec (AGL eT).X d I U)
        = (AGL eT).X.lift d I (zeroRS m) ≫ (tgtSec (AGL eT).X d I U ≫ (ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I U))) :=
          congrArg ((AGL eT).X.lift d I (zeroRS m) ≫ ·) (ηFS_nat p (tgtSec (AGL eT).X d I U)).symm
      _ = ((AGL eT).X.lift d I (zeroRS m) ≫ tgtSec (AGL eT).X d I U) ≫ (ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)) :=
          (Category.assoc _ _ _).symm
      _ = (rQuotSec (AGL eT).X d I U ≫ pd (AGL eT).X d I U) ≫ (ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I U)) := by rw [quotSec_pd]
      _ = rQuotSec (AGL eT).X d I U ≫ (pd (AGL eT).X d I U ≫ (ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I U))) := Category.assoc _ _ _
      _ = rQuotSec (AGL eT).X d I U ≫ (ηFS p).app (rQuot (AGL eT).X d I U) ≫ (FS p).map (pd (AGL eT).X d I U) :=
          congrArg (rQuotSec (AGL eT).X d I U ≫ ·) (ηFS_nat p (pd (AGL eT).X d I U))
  have hc₀' := section_fix _ hσ'
    (c₀ := RestrictedEndRoofComparison.rz ((FS p).map (pd (AGL eT).X d I U)) (RestrictedEndRoofComparison.rz ((ηFS p).app (rQuot (AGL eT).X d I U)) x₀))
    ⟨RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m)))) (RestrictedEndRoofComparison.rz ((AGL eT).X.lift d I (zeroRS m)) (ModP.vPt _ v)), by
      rw [RestrictedEndRoofComparison.rz_comp_apply, RestrictedEndRoofComparison.rz_comp_apply, RestrictedEndRoofComparison.rz_comp_apply, RestrictedEndRoofComparison.rz_comp_apply, hmor]⟩
  have hb' : RestrictedEndRoofComparison.rz ((ηFS p).app (((AGL eT).X.sec n (MonoidGamma.push d I)).obj (imageRS d I (zeroRS m)))) (RestrictedEndRoofComparison.rz (tgtRetr (AGL eT).X d I U)
      (RestrictedEndRoofComparison.rz (pd (AGL eT).X d I U) x₀)) =
      RestrictedEndRoofComparison.rz ((FS p).map (tgtRetr (AGL eT).X d I U)) (RestrictedEndRoofComparison.rz ((FS p).map (pd (AGL eT).X d I U))
        (RestrictedEndRoofComparison.rz ((ηFS p).app (rQuot (AGL eT).X d I U)) x₀)) :=
    (DFunLike.congr_fun h2 _).symm.trans (congrArg _ (DFunLike.congr_fun hη2 x₀).symm)
  have := hQ'sc; have := hB'sc; have := hT'sc; have := hE'sc
  exact isWeakHomotopyEquivalence_hoLift_of_sLoc p hP hP' _ _ _ h1 h2 _ hη1 hη2 x₀
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    (fun y => SphereDegreeGen.subsingleton_pi1_of_simplyConnected y)
    _ hσ hc₀ _ hσ' hc₀'
    (fun k => hb.2 (k + 1) x₀)
    (fun k => sLocM_rz_ηFS p _ hQfin k x₀ ⟨_, (ModP.vPt_natural (rQuotSec (AGL eT).X d I U) v).symm⟩)
    (fun k => sLocM_mapHom_rfl_of p _ _ k (sLocM_rz_ηFS p _ hBfin k _ ⟨v, by
      rw [RestrictedEndRoofComparison.rz_comp_apply, rQuotSec_proj]
      exact (DFunLike.congr_fun (congrArg TopCat.Hom.hom (SSet.toTop.map_id _)) _).symm⟩))
    (fun k => sLocM_mapHom_rfl_of p _ _ k (sLocM_rz_ηFS p _ hEfin k _
      ⟨(rQuotSec (AGL eT).X d I U ≫ pd (AGL eT).X d I U).app _ v, by
        rw [RestrictedEndRoofComparison.rz_comp_apply]; exact (ModP.vPt_natural _ v).symm⟩))
    hb'
    (fun k => sLocM_mapHom_rfl_of p _ _ k (sLocM_rz_ηFS p _ hTfin k _
      ⟨((rQuotSec (AGL eT).X d I U ≫ pd (AGL eT).X d I U) ≫ tgtRetr (AGL eT).X d I U).app _ v, by
        rw [RestrictedEndRoofComparison.rz_comp_apply, RestrictedEndRoofComparison.rz_comp_apply]; exact (ModP.vPt_natural _ v).symm⟩))
    (fun k => isLocalMul_FS p _ hQfin k _)
    (fun k => isLocalMul_FS p _ hBfin k _)
    (fun k => isLocalMul_FS p _ hEfin k _)
    (fun k => isLocalMul_FS p _ hTfin k _)

include hI in
/-- **Localized clause (3) of the actual glDiskRigidSections object from the base clause (3) square.** -/
theorem clause3HC_componentwisePLocalization_glDiskRigidSections_of_base (hbase : Clause3HC (AGL eT).X d I U) :
    Clause3HC (componentwisePLocalization p (AGL eT)).X d I U :=
  (clause3HC_componentwisePLocalization_glDiskRigidSections_iff p eT d hI U).2 (fsClause3HC_glDiskRigidSections_of_base p eT d hI U hbase)

end Row

end StableAdams.ArithmeticFractureSquare.SerreLocal
