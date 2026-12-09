module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ComparisonZigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockRetraction
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.OutsideSupport
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset StableAdams.ConnectiveComplexKTheory.GammaBar
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.ModP

/-!
# Clause (2): the faces of the comparison of the realized May model with the actual rigid bundle

* `Sv_zero`, `retr_cast`, `retr_cast_tgt`, `proj_cast`: the rigid retractions and projections commute with the
  identifications of equal grades and supports;
* the four faces `mayRig_q`, `mayRig_q'`, `mayRig_d`, `mayRig_c` of the comparison `mayCmpU` (`mayCmp_sq`,
  `mayCmp_proj_sq`, `mayCmp_proj_out_sq`, `incl_retr_self`).
-/

noncomputable section
namespace StableAdams.ArithmeticFractureSquare.FdCoord

theorem Sv_zero (n : ℕ) : Sv (zeroRS n) = ∅ := by
  ext t
  simp [Sv, zeroRS, Fin.succ_ne_zero]

theorem retr_cast {m : ℕ} {J J' : Fin m → ℕ} (hJ : J = J') {S S' T T' : Finset (Fin m)} (hS : S = S') (hT : T = T')
    (h1 : (rigidGL m J S).actionCat.singNerve = (rigidGL m J' S').actionCat.singNerve)
    (h2 : (rigidGL m J T).actionCat.singNerve = (rigidGL m J' T').actionCat.singNerve) :
    eqToHom h1 ≫ rigidRetrGL (I := J') S' T' = rigidRetrGL (I := J) S T ≫ eqToHom h2 := by
  subst hJ hS hT; simp

theorem retr_cast_tgt {m : ℕ} {J : Fin m → ℕ} (S : Finset (Fin m)) {T T' : Finset (Fin m)} (hT : T = T')
    (h : (rigidGL m J T).actionCat.singNerve = (rigidGL m J T').actionCat.singNerve) :
    rigidRetrGL (I := J) S T ≫ eqToHom h = rigidRetrGL (I := J) S T' := by
  subst hT; simp

theorem proj_cast {m : ℕ} {J : Fin m → ℕ} {S S' : Finset (Fin m)} (hS : S = S') (t : Fin m)
    (h : (rigidGL m J S).actionCat.singNerve = (rigidGL m J S').actionCat.singNerve) :
    eqToHom h ≫ rigidProjGL (I := J) S' t = rigidProjGL (I := J) S t := by
  subst hS; simp

theorem sr_face {X Y X' Y' : SSet.{1}} {f : X ⟶ Y} {g : X' ⟶ Y'} {a : X ⟶ X'} {b : Y ⟶ Y'} (h : a ≫ g = f ≫ b) :
    SR.map a ≫ SR.map g = SR.map f ≫ SR.map b := by
  rw [← SR.map_comp, ← SR.map_comp, h]

section Faces

variable {n : ℕ} (I : Vec n) (U : RS n)

theorem hB : (rigidGL n (Iv I) (Sv (zeroRS n))).actionCat.singNerve = (rigidGL n (Iv I) ∅).actionCat.singNerve := by
  rw [Sv_zero]

theorem hout (t : Fin n) : t ∉ nz (zeroRS n).carrier := by
  change t ∉ Sv (zeroRS n); rw [Sv_zero]; exact Finset.notMem_empty t

/-- The base comparison `glMayU 0 → E(I, ∅)`. -/
abbrev phiB : glMayU (I := I) (zeroRS n) ⟶ SSet.uliftFunctor.{1, 0}.obj (rigidGL n (Iv I) ∅).actionCat.singNerve :=
  mayCmpU I (zeroRS n) ≫ SSet.uliftFunctor.{1, 0}.map (eqToHom (hB I))

/-- The target comparison `glMayU (d_t I, d_t U) → E(i_t, 1)` for `t ∈ U`. -/
abbrev phiE' (t : Fin n) (ht : t ∈ nz U.carrier) : glMayU (I := MonoidGamma.push (FinPt.proj n t) I) (imageRS (FinPt.proj n t) I U) ⟶
    SSet.uliftFunctor.{1, 0}.obj (rigidGL 1 (singI (I := Iv I) t) Finset.univ).actionCat.singNerve :=
  mayCmpU (MonoidGamma.push (FinPt.proj n t) I) (imageRS (FinPt.proj n t) I U) ≫
    SSet.uliftFunctor.{1, 0}.map (eqToHom (congrArg ContArrowCat.singNerve (rigidGL_proj_eq I U t ht)))

/-- The target base comparison `glMayU (d_t I, d_t 0) → E(i_t, ∅)`. -/
abbrev phiB' (t : Fin n) : glMayU (I := MonoidGamma.push (FinPt.proj n t) I) (imageRS (FinPt.proj n t) I (zeroRS n)) ⟶
    SSet.uliftFunctor.{1, 0}.obj (rigidGL 1 (singI (I := Iv I) t) ∅).actionCat.singNerve :=
  mayCmpU (MonoidGamma.push (FinPt.proj n t) I) (imageRS (FinPt.proj n t) I (zeroRS n)) ≫
    SSet.uliftFunctor.{1, 0}.map (eqToHom (congrArg ContArrowCat.singNerve (rigidGL_proj_out_eq I (zeroRS n) t (hout t))))

set_option maxHeartbeats 0 in
theorem mayRig_q : mayCmpU I U ≫ SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := Iv I) (Sv U) ∅) =
    mayLowerU I U (zeroRS n) ≫ phiB I := by
  rw [← retr_cast_tgt (Sv U) (Sv_zero n) (hB I), Functor.map_comp, ← Category.assoc, mayCmp_sq, Category.assoc]

set_option maxHeartbeats 0 in
theorem mayRig_d (t : Fin n) (ht : t ∈ nz U.carrier) :
    mayCmpU I U ≫ SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := Iv I) (Sv U) t) = mayProjU I U t ≫ phiE' I U t ht :=
  mayCmp_proj_sq I U t ht

set_option maxHeartbeats 0 in
theorem mayRig_c (t : Fin n) :
    phiB I ≫ SSet.uliftFunctor.{1, 0}.map (dBase (I := Iv I) t) = mayProjU I (zeroRS n) t ≫ phiB' I t := by
  have h1 := mayCmp_proj_out_sq I (zeroRS n) t (hout t)
  have h2 : eqToHom (hB I) ≫ rigidProjGL (I := Iv I) ∅ t = rigidProjGL (I := Iv I) (Sv (zeroRS n)) t :=
    proj_cast (Sv_zero n) t (hB I)
  have h3 := incl_retr_self (singI (I := Iv I) t) (Finset.empty_subset Finset.univ)
  calc phiB I ≫ SSet.uliftFunctor.{1, 0}.map (dBase (I := Iv I) t)
      = mayCmpU I (zeroRS n) ≫ SSet.uliftFunctor.{1, 0}.map (eqToHom (hB I) ≫ rigidProjGL (I := Iv I) ∅ t) ≫
          SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := singI (I := Iv I) t) Finset.univ ∅) := by
        simp only [phiB, Functor.map_comp, Category.assoc]
    _ = (mayCmpU I (zeroRS n) ≫ SSet.uliftFunctor.{1, 0}.map (rigidProjGL (I := Iv I) (Sv (zeroRS n)) t)) ≫
          SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := singI (I := Iv I) t) Finset.univ ∅) := by
        rw [h2, Category.assoc]
    _ = mayProjU I (zeroRS n) t ≫ phiB' I t := by
        rw [h1]
        simp only [Category.assoc, phiB']
        rw [← Functor.map_comp (SSet.uliftFunctor.{1, 0}) (rigidInclGL _) (rigidRetrGL _ _), h3,
          CategoryTheory.Functor.map_id, Category.comp_id]

set_option maxHeartbeats 0 in
theorem mayRig_q' (t : Fin n) (ht : t ∈ nz U.carrier) :
    phiE' I U t ht ≫ SSet.uliftFunctor.{1, 0}.map (rigidRetrGL (I := singI (I := Iv I) t) Finset.univ ∅) =
      mayLowerU (MonoidGamma.push (FinPt.proj n t) I) (imageRS (FinPt.proj n t) I U)
        (imageRS (FinPt.proj n t) I (zeroRS n)) ≫ phiB' I t := by
  have hr := retr_cast (Iv_push_proj I t) (Sv_imageRS_proj I U t ht) (Sv_imageRS_proj_out I (zeroRS n) t (hout t))
    (congrArg ContArrowCat.singNerve (rigidGL_proj_eq I U t ht))
    (congrArg ContArrowCat.singNerve (rigidGL_proj_out_eq I (zeroRS n) t (hout t)))
  simp only [phiE', phiB', Category.assoc]
  rw [← Functor.map_comp, hr, Functor.map_comp, ← Category.assoc, mayCmp_sq, Category.assoc]

end Faces

end StableAdams.ArithmeticFractureSquare.FdCoord
