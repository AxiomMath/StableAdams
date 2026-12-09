module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Monodromy.Lift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-! Strict naturality of the explicit return-path map on the endpoint model. -/

open CategoryTheory
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

variable {A B : TopCat.{u}} (p : A ⟶ B) {x y : B} (γ : Path x y)

local notation "π" => TopCat.ofHom (endpointMap p.hom)

/-- The path of the returned point is obtained by the fixed two-piece
concatenation of its old path and the specified return path. -/
theorem homotopyFibrePathEndpoint_apply_snd (z : fiberTop π x) (s : I) :
    ((homotopyFibrePathEndpoint p γ z).val).val.2 s =
      if (s : ℝ) * 2 ≤ 1 then z.val.val.2 (projI ((s : ℝ) * 2))
      else γ (projI ((s : ℝ) * 2 - 1)) := by
  classical
  change (if (s : ℝ) * (1 + ((1 : I) : ℝ)) ≤ 1 then
      z.val.val.2 (projI ((s : ℝ) * (1 + ((1 : I) : ℝ))))
      else γ (projI ((s : ℝ) * (1 + ((1 : I) : ℝ)) - 1))) = _
  congr 3 <;> norm_num

variable {A' B' : TopCat.{u}} (p' : A' ⟶ B')
  (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ p' = p ≫ b)

end StableAdams.RankOneFiberDegree
