module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
public import StableAdams.Topology.Homotopy.SerreFibration.PathInvariance
public import StableAdams.Topology.Homotopy.Pointed.HomotopyEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.FiberType
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.BasePointTransport
import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial
open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ConnectiveComplexKTheory.Principalization
open scoped unitInterval
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

variable {n : ℕ} (F : Rig n ⥤ SSet.{u}) (S : Rig n)

theorem realized_path_pointed_equivalences
    (hp : IsSerreFibration (pr (F ⋙ SSet.toTop) S))
    (β : C(I, Bse (F ⋙ SSet.toTop))) :
    ∃ (L : C(Fib (F ⋙ SSet.toTop) S (β 0) × I, |F.obj S|))
      (hL : ∀ q, pr (F ⋙ SSet.toTop) S (L q) = β q.2),
      (∀ x, L (x, 0) = x.val) ∧
      (∀ t, L (secF (F ⋙ SSet.toTop) S (β 0), t) = sec (F ⋙ SSet.toTop) S (β t)) ∧
      ∀ t, IsPtdHE (famAt β L hL t)
        (secF (F ⋙ SSet.toTop) S (β 0)) (secF (F ⋙ SSet.toTop) S (β t)) := by
  obtain ⟨cw₀, pt₀, hpt₀⟩ := realized_fibre_pointed_cw F S (β 0)
  letI : CWComplex (univ : Set (Fib (F ⋙ SSet.toTop) S (β 0))) := cw₀
  letI : T2Space (Fib (F ⋙ SSet.toTop) S (β 0)) :=
    inferInstanceAs (T2Space (StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre (F.map (retr0 S)) (β 0)))
  obtain ⟨L, hL, h₀, hs, hw⟩ := pointed_transport_weak
    (pr (F ⋙ SSet.toTop) S) hp (sec (F ⋙ SSet.toTop) S)
    (ContinuousMap.ext (pr_sec (F ⋙ SSet.toTop) S))
    (secF (F ⋙ SSet.toTop) S (β 0)) pt₀ hpt₀ β (ContinuousMap.id _) rfl
    (cweak_homeo (Homeomorph.refl _))
  refine ⟨L, hL, h₀, hs, fun t => ?_⟩
  obtain ⟨cwt, ptt, hptt⟩ := realized_fibre_pointed_cw F S (β t)
  letI : CWComplex (univ : Set (Fib (F ⋙ SSet.toTop) S (β t))) := cwt
  letI : T2Space (Fib (F ⋙ SSet.toTop) S (β t)) :=
    inferInstanceAs (T2Space (StableAdams.ArithmeticFractureSquare.SlicedFibre.PointFibre (F.map (retr0 S)) (β t)))
  exact isPtdHE_of_weak_cw _ pt₀ hpt₀ _ ptt hptt _
    (Subtype.ext (hs t)) (hw t)

end StableAdams.RigidSubsetReedyRealization
