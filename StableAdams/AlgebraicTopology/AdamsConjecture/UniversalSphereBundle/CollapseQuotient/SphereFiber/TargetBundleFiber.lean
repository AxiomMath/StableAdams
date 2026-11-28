module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre of the one-coordinate target bundle

* `sphTHomeo`: `(ℂ^N)⁺ ≃ₜ 𝕊^N = SphT N` for `N ≥ 1`;
* `targetFibHomeo`: the actual fibre `FibX 1 (fun _ => N) univ` of the one-coordinate bundle is
  `SphT N`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.ArithmeticFractureSquare.ReducedLocalization OnePoint

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- `(ℂ^N)⁺ ≃ₜ 𝕊^N` for `N ≥ 1`. -/
def sphTHomeo (N : ℕ) (h : 1 ≤ N) : CS (Fin N) ≃ₜ SphT N :=
  match N, h with
  | 0, h => absurd h (by omega)
  | _ + 1, _ => Homeomorph.refl _

/-- **The actual fibre of the one-coordinate target bundle** `∏_{t : Fin 1} V_t ≃ₜ 𝕊^N`. -/
def targetFibHomeo (N : ℕ) : FibX 1 (fun _ => N) Finset.univ ≃ₜ SphT N :=
  (Homeomorph.piUnique _).trans
    ((Homeomorph.setCongr (by simp [sphSet])).trans (Homeomorph.Set.univ _))

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
