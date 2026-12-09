module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.ExternalProduct.RightInverse
public import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open StableAdams.SphereKTheory.ComplexTopologicalKTheory StableAdams.SphereKTheory.ComplexTopologicalKTheory.BottExternal
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.HemisphereStable

namespace StableAdams.BottProductSplitting

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

variable [T35Space X] [LocallyCompactSpace X] [PreconnectedSpace X]

def donorEquiv : (KTheory.KZeroSpace X × KTheory.KZeroSpace X) ≃+
    KTheory.KZeroSpace (X × StableAdams.SphereKTheory.ComplexTopologicalKTheory.SphereTwo) :=
  { bottSplittingForward X with
    invFun := bottSplittingInverseCandidate
    left_inv := fun z ↦ bottSplittingInverseCandidate_forward z.1 z.2
    right_inv := bottSplittingForward_inverseCandidate }

end StableAdams.BottProductSplitting
