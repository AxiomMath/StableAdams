module

public import StableAdams.AlgebraicTopology.Completion.UniverseLift.Subsingleton
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps into degreewise subsingleton simplicial sets

`dsub_ext`: any two maps into a degreewise subsingleton simplicial set (`DSub`) are equal.
-/

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Totalization

noncomputable section

universe w v w' v' u

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

theorem dsub_ext {X Y : SSet.{u}} (hY : DSub Y) (f g : X ⟶ Y) : f = g :=
  NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun _ => (hY k).elim _ _)

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.ModP.Et
