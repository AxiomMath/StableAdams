module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.LiftIdentities
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The constant-target leg of `β`

The proved `β` of the singular Čech zigzag lands in `singTargetC`, the homotopy limit of the constant
diagram `C(diag Sing P(Xo))`; it is not that completed singular object itself.
`EtGamma.constTarget` is a genuine map **from** the lifted completed diagonal singular object
`liftTarget C Xo = ulift C(diag Sing P(Xo))` into (the raw form of) that holim. It is a weak
equivalence (`constTarget_weq`), natural (`constTarget_natural`), but not invertible strictly.

* `tgtLeg : liftTarget ⟶ singTargetC`: `constTarget` followed by the canonical identification
  `holim(constComp)`. It is a weak equivalence (`tgtLeg_isWeak`).
* `ptsToSingC_eq` (**point-source equation**): `ptsToSingC = ulift C(constSingular) ≫ tgtLeg`. The
  point source `X(ℂ)_disc → diag Sing P(Xo)` of the paper (constant singular simplices) followed by
  the leg.

No strict inverse of `tgtLeg` is used or claimed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial MonoidalCategory
  MonoidalClosed HomotopicalAlgebra

namespace StableAdams.EtaleHomotopyType

namespace RigidNerveEtaleComparison

open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.AlgebraicPermutativeCategories.SimplicialRigidCover EtaLift HoLim
  StableAdams.ArithmeticFractureSquare.Totalization

variable (Xo : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xo ⋙ Over.forget SpecC).obj (op n))]
  (C : SSet.{0} ⥤ SSet.{0})

/-- The leg `ulift C(diag Sing P(Xo)) ⟶ singTargetC`. -/
def tgtLeg : liftTarget C Xo ⟶ singTargetC ℂ C Xo :=
  constTarget (Ω := ℂ) C Xo ≫ (holim _).map (Functor.constComp _ _ C).hom

/-- **The point-source equation.** -/
theorem ptsToSingC_eq :
    ptsToSingC Xo C = SSet.uliftFunctor.map (C.map (constSingular.app Xo)) ≫ tgtLeg Xo C := by
  simp only [ptsToSingC, tgtLeg]
  rfl

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime]

/-- **The leg is a weak equivalence** for the literal completion. -/
theorem tgtLeg_isWeak : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (tgtLeg Xo (completionFunctor₀ p)) := by
  have h1 := constTarget_weq (Ω := ℂ) (completionFunctor₀ p) Xo
  rw [tgtLeg]
  exact ((kq_weakEquivalence_iff _).1 h1).comp
    (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso ((holim (PS ℂ (Xo ⋙ Over.forget SpecC))).mapIso
      (Functor.constComp _ _ (completionFunctor₀ p))).hom)

end RigidNerveEtaleComparison

end StableAdams.EtaleHomotopyType
