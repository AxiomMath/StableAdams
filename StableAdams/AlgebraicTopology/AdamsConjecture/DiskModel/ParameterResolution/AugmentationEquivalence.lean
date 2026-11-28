module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.RigidSections
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.NormalizerTensor
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ParameterResolution.SingletonPushFamily

@[expose] public section

/-!
# The rigid push of a fixed-compatible functor is the May push

`pushRigidK_eq`: for a graded continuous permutative functor `Φ` with the fixed-smash
compatibilities `hΦ : FixedCompat hCP hCQ Φ`, the rigid push
`GammaSpaceRigidSections.pushRigidK hΦ J S` is the May push `MayGamma.pushRigidK` of the fixed-smash
map `hΦ.toHom`.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.SectionedFibrationClassification.KBar

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable (D : GradedTopData) (A : ParAct D) (hS : ParSig A)

variable (hD : D.toGradedTPC.ConstantSymmetry) (hpt : PointedLabels D.toGradedTPC)

/-- The GammaSpaceRigidSections rigid push is the May push of the fixed-smash map. -/
theorem pushRigidK_eq {P Q : GradedTPC.{0}} {hCP : P.ConstantSymmetry} {hptP : PointedLabels P}
    {hCQ : Q.ConstantSymmetry} {hptQ : PointedLabels Q} {Φ : GradedContPermFunctor P Q} (hΦ : FixedCompat hCP hCQ Φ)
    {B : Type} [DecidableEq B] [Fintype B] {b₀ : B} (J : NatGrade B b₀) (S : StableAdams.SectionedFibrationClassification.RigidSubset B b₀) :
    GammaSpaceRigidSections.pushRigidK (hptP := hptP) (hptQ := hptQ) hΦ J S =
      StableAdams.ConnectiveComplexKTheory.MayGamma.pushRigidK (hΦ.toHom (hptP := hptP) (hptQ := hptQ)) J S :=
  kfext (fun a => Subtype.ext (pushOb_eq hΦ a.1)) fun f => Subtype.ext (pushArrF_eq hΦ f.1)

end StableAdams.ArithmeticFractureSquare.Coherent
