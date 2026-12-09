module

public import StableAdams.Topology.Homotopy.Pointed.HomotopyEquiv
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Topology.Homotopy.Pointed.HomotopyEquivProduct
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.PointedCWType
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

variable {n : ℕ} (F : Rig n ⥤ SSet.{u})

theorem realized_fibre_pointed_cw (S : Rig n) (b : Bse (F ⋙ SSet.toTop)) :
    ∃ cw : CWComplex (univ : Set (Fib (F ⋙ SSet.toTop) S b)),
      letI : CWComplex (univ : Set (Fib (F ⋙ SSet.toTop) S b)) := cw
      ∃ pt : CWComplex.Subcomplex (univ : Set (Fib (F ⋙ SSet.toTop) S b)),
        (pt : Set (Fib (F ⋙ SSet.toTop) S b)) = {secF (F ⋙ SSet.toTop) S b} := by
  have hs : F.map (incl0 S) ≫ F.map (retr0 S) = 𝟙 _ := by
    rw [← F.map_comp, incl0_retr0, F.map_id]
  obtain ⟨cw, j, hj⟩ := StableAdams.ArithmeticFractureSquare.SlicedFibre.point_fibre_cw_section
    (F.map (retr0 S)) b (F.map (incl0 S)) hs
  letI : CWComplex (univ : Set (Fib (F ⋙ SSet.toTop) S b)) := cw
  have hc : RelCWComplex.closedCell (D := ∅) (C := (univ : Set (Fib (F ⋙ SSet.toTop) S b))) 0 j = {secF (F ⋙ SSet.toTop) S b} := by
    rw [RelCWComplex.closedCell_zero_eq_singleton, ← RelCWComplex.openCell_zero_eq_singleton]
    exact hj
  letI : T2Space (Fib (F ⋙ SSet.toTop) S b) :=
    inferInstanceAs (T2Space (StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre (F.map (retr0 S)) b))
  exact ⟨cw, StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.CWSmash.pointSub _ j hc, rfl⟩

theorem realized_fibre_type (Yf : CWFactors.{u} n)
    (h : ∀ S b, PointedWeaklyEquivalent
      ⟨Fib (F ⋙ SSet.toTop) S b, secF (F ⋙ SSet.toTop) S b⟩
      ⟨Fobj Yf S, ptF Yf S⟩) :
    ∀ S b, ∃ v : C(Fib (F ⋙ SSet.toTop) S b, Fobj Yf S),
      IsPtdHE v (secF (F ⋙ SSet.toTop) S b) (ptF Yf S) := by
  intro S b
  obtain ⟨cw, pt, hpt⟩ := realized_fibre_pointed_cw F S b
  letI : CWComplex (univ : Set (Fib (F ⋙ SSet.toTop) S b)) := cw
  letI : T2Space (Fib (F ⋙ SSet.toTop) S b) :=
    inferInstanceAs (T2Space (StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre (F.map (retr0 S)) b))
  exact pointed_equivalence_of_weak_type _ pt hpt _
    (prodSubcomplex (fun j : Crd S => Yf.pt j.1))
    (coe_prodSubcomplex_pt _ _ (fun j : Crd S => Yf.hpt j.1)) (h S b)

theorem sectioned_fibre_type (A : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RigSObj.{u})
    (X : StableAdams.SectionedFibrationClassification.SmashPow.PtSSet.{u}) (h : IsSectioned X A)
    (n : ℕ) (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    ∀ S b, ∃ v : C(Fib (A.X.sec n I ⋙ SSet.toTop) S b,
      Fobj (realizedFactors X (fun i : Fin n => I.val i.succ)) S),
      IsPtdHE v (secF (A.X.sec n I ⋙ SSet.toTop) S b)
        (ptF (realizedFactors X (fun i : Fin n => I.val i.succ)) S) :=
  realized_fibre_type (A.X.sec n I) _ (h.fibreModel n I)

end StableAdams.RigidSubsetReedyRealization
