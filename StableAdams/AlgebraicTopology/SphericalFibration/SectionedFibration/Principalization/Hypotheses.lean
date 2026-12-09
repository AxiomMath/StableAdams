module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.SingletonCoordinateComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Principalization.FiberType
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CWComplex.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

open Simplicial
open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.SectionedSmashFibration StableAdams.SectionedSmashFibration.SectionedGammaSpace
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr StableAdams.ArithmeticFractureSquare.Serre
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.RigidSubsetReedyRealization

def realizedRigidHyp (A : RigSObj.{u}) (X : SmashPow.PtSSet.{u})
    (h : IsSectioned X A) (n : ℕ) (I : Vec n)
    (hr : IsReedyFibrant (A.X.sec n I ⋙ SSet.toTop)) :
    RigidHyp (realizedFactors X (fun i : Fin n => I.val i.succ))
      (A.X.sec n I ⋙ SSet.toTop) where
  wh S := by
    letI : T2Space ((A.X.sec n I ⋙ SSet.toTop).obj S) :=
      inferInstanceAs (T2Space |(A.X.sec n I).obj S|)
    exact fun K f => (isCompact_range f.continuous).isClosed
  reedy := hr
  cwB := ⟨|(A.X.sec n I).obj (zero n)|, inferInstance, inferInstance,
    inferInstance, ⟨ContinuousMap.HomotopyEquiv.refl _⟩⟩
  ser S := realized_projection_serre _ S (h.fibration n I S)
  fibType := sectioned_fibre_type A X h n I
  fibW S b := internal_rmap_fibre_weak A.X n I b (h.singletonProduct n I) S

end StableAdams.RigidSubsetReedyRealization
