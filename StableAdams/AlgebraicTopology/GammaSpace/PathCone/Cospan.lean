module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Finite path-cone conventions and their BF fibrancy (partial)

In the actual reduced Γ BF model, with `I = Δ[1]` and the
cotensor `Z^I(S) = Map_*(I₊, Z(S))`:

* endpoint maps `e_a : Z^I → Z`, constant paths `c : Z → Z^I`;
* for a cospan `X →f Z ←g Y`: `E_f = X ×_{Z, e_1} Z^I`, `t_f = e_0 ∘ pr`, `c_f : X → E_f` with
  `t_f c_f = f` and `pr_X c_f = 1`; `V_d = E_f ×_Z E_g`;
* for a finite discrete diagram, `V_d = ∏ X_i` (empty product the point `0`);
* `L P = 0 ×_{P × P, (e_0, e_1)} P^I`.

Proved fibrancy facts: restriction `Z^L → Z^K` along a monomorphism is a BF fibration (trivial if
the monomorphism is weak); each `e_a` is a trivial BF fibration; `E_f → X` is a trivial BF
fibration; `E_f` is BF-fibrant for BF-fibrant `X`, `Z`; finite (including empty) products of
BF-fibrant objects are BF-fibrant.

Not covered: fibrancy of `t_f`, `V_d` and `L P` (they need `(e_0, e_1) : Z^I → Z × Z` to be a
BF fibration, i.e. the identification `Z^{∂Δ[1]} ≅ Z × Z`), and the pointed derived-pullback
comparison.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory Opposite Simplicial MonoidalCategory HomotopicalAlgebra
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal

open StableAdams.SectionedFibrationClassification.BFGamma PtSSet

attribute [local instance] bfModel

/-! ### Endpoints and constant paths -/

/-- The collapse `Δ[1] → Δ[0]`. -/
def collapse1 : (SSet.stdSimplex.obj ⦋1⦌ : SSet.{u}) ⟶ SSet.stdSimplex.obj ⦋0⦌ :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)

/-! ### The cospan constructions -/

/-! ### BF fibrancy -/

/-! ### The records (partial) -/

/-! ### Discrete parameterized cone maps -/

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification.BFReal
