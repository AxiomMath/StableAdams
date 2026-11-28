module

public import StableAdams.AlgebraicTopology.Completion.ModP.SimplyConnected.UnitLadder
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre comparison of the unit ladder at the base point

For a principal Kan fibration `q : E ⟶ B` with fibre `Ω` and base vertex `ω₀`, and a field `F`,
`fibComp_unit_pt` shows that the fibre comparison `fibComp q e₀ P` sends the unit image of `ω₀` to
the unit image of `e₀`, as the base point `fibreBase` of its fibre for `resQTot q e₀`.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen
  StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing
  StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution SSet SSet.modelCategoryQuillen

/-! ### The unit ladder of a principal fibration -/

section Principal

variable {F : Type u} [Field F] (hZ : ∀ c : F, ∃ n : ℤ, (n : F) = c)
  {E B : SSet.{u}} [KanComplex E] [KanComplex B] (q : E ⟶ B) [Fibration q] (e₀ : E _⦋0⦌)
  (hq : ∀ p, Function.Surjective (q.app p))
  {Ω : SSet.{u}} [KanComplex Ω] {ω₀ : Ω _⦋0⦌} (P : PrincipalAct q e₀ Ω ω₀)

omit [KanComplex E] [KanComplex B] [Fibration q] [KanComplex Ω] in
lemma fibComp_unit_pt :
    (fibComp (F := F) q e₀ P).app _ ((unitAff F Ω).app _ ω₀) =
      fibreBase (resQTot (F := F) q e₀) ((unitAff F E : E ⟶ Tot.obj (RCech F 0 (Eov q e₀)).Z).app _ e₀) := by
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) ω₀) (unitAff_fibComp (F := F) q e₀ P)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
  rw [h, fibInclLift_pt]
  exact fibreMap_app_fibreBase _

end Principal

end StableAdams.ArithmeticFractureSquare.ModP
