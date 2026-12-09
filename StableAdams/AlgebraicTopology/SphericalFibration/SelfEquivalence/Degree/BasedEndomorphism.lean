module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPower.DegreeSphereEquiv
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

noncomputable section
namespace StableAdams.SectionedFibrationClassification.CBar

section Conjugation

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {a : A} {b : B}

private def conjRep (e : BasedHomotopyEquiv A B a b) (f : PtMapSet b b) : PtMapSet a a :=
  ⟨e.invFun.comp (f.1.comp e.toFun), by simp [e.map_base, f.2, e.inv_map_base]⟩

private def conjClass (e : BasedHomotopyEquiv A B a b) : PtEnd b → PtEnd a :=
  Quotient.map (conjRep e) fun _ _ h =>
    (homotopicRel_precomp h e.toFun e.map_base).comp_continuousMap e.invFun

private theorem conj_cancel (e : BasedHomotopyEquiv A B a b) (c : PtEnd b) :
    conjClass e.symm (conjClass e c) = c := by
  induction c using PtEnd.ind with
  | h f =>
    apply (PtEnd.mk_eq_mk_iff _ _).2
    have hr : (e.toFun.comp e.invFun).HomotopicRel (ContinuousMap.id B) {b} := ⟨e.right⟩
    exact homotopicRel_comp (f.2 : f.1 b = b) hr (hr.comp_continuousMap f.1)

private def conjEquiv (e : BasedHomotopyEquiv A B a b) : PtEnd b ≃* PtEnd a where
  toFun := conjClass e
  invFun := conjClass e.symm
  left_inv := conj_cancel e
  right_inv := conj_cancel e.symm
  map_mul' f g := by
    induction f using PtEnd.ind with
    | h f =>
      induction g using PtEnd.ind with
      | h g =>
        apply (PtEnd.mk_eq_mk_iff _ _).2
        have hr : (e.toFun.comp e.invFun).HomotopicRel (ContinuousMap.id B) {b} := ⟨e.right⟩
        exact (homotopicRel_precomp hr.symm (g.1.comp e.toFun)
          (by change g.1 (e.toFun a) = b; rw [e.map_base, g.2])).comp_continuousMap
            (e.invFun.comp f.1)

end Conjugation

variable (p : ℕ) [Fact p.Prime] (m : ℕ)

/-- The degree of a based self-map of the actual rank-`m+1` realization classifies
the map up to based homotopy and sends composition to multiplication. -/
def originalMayPositivePtEndDegreeEquiv :
    PtEnd (rpt (singularLocalTwoSphere p) (m+1)) ≃* PLocal.R p :=
  (conjEquiv (originalMayPositiveDegreeSphereEquiv p m)).trans (degreeEquiv.{1} p (2*m))

theorem originalMayPositivePtEndDegreeEquiv_mk
    (f : PtMapSet (rpt (singularLocalTwoSphere p) (m+1)) (rpt (singularLocalTwoSphere p) (m+1))) :
    let e := originalMayPositiveDegreeSphereEquiv p m
    originalMayPositivePtEndDegreeEquiv p m (PtEnd.mk f) =
      degree p (2*m) (PtEnd.mk ⟨e.invFun.comp (f.1.comp e.toFun), by
        simp [e.map_base, f.2, e.inv_map_base]⟩) := rfl

/-- A based self-map of this realization is a based homotopy equivalence exactly
when its classified degree is a p-local unit. -/
theorem originalMayPositive_isUnit_degree_iff
    (f : PtMapSet (rpt (singularLocalTwoSphere p) (m+1)) (rpt (singularLocalTwoSphere p) (m+1))) :
    IsUnit (originalMayPositivePtEndDegreeEquiv p m (PtEnd.mk f)) ↔
      ∃ e : BasedHomotopyEquiv _ _ (rpt (singularLocalTwoSphere p) (m+1))
        (rpt (singularLocalTwoSphere p) (m+1)), e.toFun = f.1 := by
  rw [MulEquiv.isUnit_map]
  exact PtEnd.isUnit_mk_iff_basedHomotopyEquiv f

end StableAdams.SectionedFibrationClassification.CBar
