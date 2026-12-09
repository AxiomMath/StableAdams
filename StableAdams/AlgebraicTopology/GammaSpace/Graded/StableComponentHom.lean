module

public import StableAdams.AlgebraicTopology.GammaSpace.MappingTorus.StableHomotopy.DegreeZeroGroupCompletion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The literal stable component homomorphism

The actual bar edge factors through the actual group-completion unit.
Its ordered stable image is multiplicative-to-additive, and is natural
in the original Γ-space maps.
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet
open StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.CoherentGamma
open StableAdams.GammaSpaceHomotopyTheory.SpectrificationSegalCondition StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion StableAdams.SuspensionSpectrumHomEquiv
open scoped Topology.Homotopy Simplicial
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual unit on components, followed by the two literal first-level identifications. -/
def segalUnitBarHom (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    (lev (srcSp B hB) 1).π₀ →*
      HomotopyGroup (Fin 1) (|toSSet.obj (B.nabla.E 1)|) (B.nabla.rb 1) :=
  (oneIsoPi B).toMonoidHom.comp
    ((gasPiZeroMulEquiv B hB).toMonoidHom.comp (unitPi0Hom B hB))

/-- The factorized unit is the actual bar edge, with no reversal of its structure loop. -/
theorem segalUnitBarHom_apply (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (a : (lev (srcSp B hB) 1).π₀) :
    segalUnitBarHom B hB a = barEdge B a := by
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective a
  change oneIsoPi B (gasPiZeroMulEquiv B hB (unitPi0Hom B hB (SSet.π₀.mk y))) = _
  rw [gas_unit_mk]
  have h : FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1 ≫
      (oneSmash (FinPt.of 1)).hom = 𝟙 _ := by
    apply FinPt.hom_ext
    intro x
    fin_cases x <;> rfl
  have hy : B.act (oneSmash (FinPt.of 1)).hom (op ⦋0⦌)
      (B.act (FinPt.smashRight (FinPt.of 1) (FinPt.of 1) 1) (op ⦋0⦌) y) = y :=
    (B.act_comp _ _ _ y).symm.trans
      ((congrArg (fun g => B.act g (op ⦋0⦌) y) h).trans (B.act_id _ y))
  exact (barEdge_oneIso B _).symm.trans (congrArg (fun z => barEdge B (SSet.π₀.mk z)) hy)

/-- The actual component map to the literal ordered stable degree-zero group. -/
def segalStableComponentHom (B : GammaSpace.{u}) (hB : B.IsSpecial) :
    Additive (lev (srcSp B hB) 1).π₀ →+ B.nabla.stableHomotopyGroup 0 :=
  (levelOneToStableZero B.nabla).comp (MonoidHom.toAdditive (segalUnitBarHom B hB))

/-- Evaluation is the actual componentStable map through the actual zero-level isomorphism. -/
theorem segalStableComponentHom_apply (B : GammaSpace.{u}) (hB : B.IsSpecial)
    (a : (lev (srcSp B hB) 1).π₀) :
    segalStableComponentHom B hB (Additive.ofMul a) =
      componentStable B.nabla (SSet.mapπ₀ (toSSet.map B.nablaZeroIso.inv) a) := by
  change levelOneToStableZero B.nabla (Additive.ofMul (segalUnitBarHom B hB a)) = _
  rw [segalUnitBarHom_apply]
  exact levelOneToStableZero_piZeroToPiOne B.nabla _

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
