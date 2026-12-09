module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Tensor.Cotensor
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Limits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Tensor descent through an ordinary Γ pushout

The actual tensor–cotensor adjunction transports the full pushout universal
property, retaining both tensor legs. Provenance: fracture-adams.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma
noncomputable section
universe u
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

variable {A B C D : GammaSpace.{u}} (a : A ⟶ B) (b : A ⟶ C) (K : SSet.{u})
  (H : tensObj B K ⟶ D) (J : tensObj C K ⟶ D)
  (h : tensMapL a K ≫ H = tensMapL b K ≫ J)

/-- Tensor descent is the transpose of the actual ordinary pushout descent. -/
def gammaTensorPushoutDesc : tensObj (pushout a b) K ⟶ D :=
  (cotEquiv (pushout a b) K D).symm
    (pushout.desc (cotEquiv B K D H) (cotEquiv C K D J)
      (by
        rw [← cotEquiv_natA, ← cotEquiv_natA]
        exact congrArg (cotEquiv A K D) h))

/-- The entire first tensor leg, not only its vertices, is retained. -/
theorem gammaTensorPushoutDesc_inl :
    tensMapL (pushout.inl a b) K ≫ gammaTensorPushoutDesc a b K H J h = H := by
  apply (cotEquiv B K D).injective
  rw [cotEquiv_natA, gammaTensorPushoutDesc, Equiv.apply_symm_apply, pushout.inl_desc]

/-- The entire second tensor leg is retained. -/
theorem gammaTensorPushoutDesc_inr :
    tensMapL (pushout.inr a b) K ≫ gammaTensorPushoutDesc a b K H J h = J := by
  apply (cotEquiv C K D).injective
  rw [cotEquiv_natA, gammaTensorPushoutDesc, Equiv.apply_symm_apply, pushout.inr_desc]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
