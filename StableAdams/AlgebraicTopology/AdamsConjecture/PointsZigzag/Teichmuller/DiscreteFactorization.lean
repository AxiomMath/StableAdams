module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.CompletedZigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.CompletedPoints
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed discrete-to-analytic comparison of complex points

`topRigSCU p : rigSObjFCU p ℂ ⟶ rigSObjAnCU p` is the completed comparison of discrete and analytic
complex points of the `(S, N)` system (`topNat`), as a morphism of Γ-spaces with rigid sections in
universe `1`.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The completed discrete-to-analytic comparison of complex points**, in universe `1`. -/
def topRigSCU : rigSObjFCU p ℂ ⟶ rigSObjAnCU p :=
  structRigSHom ((ofNT topNat).whiskerRightU (compU p)) hTT (eFCU p ℂ) (eAnCU p) (constSymm_SN ZB)

end StableAdams.ArithmeticFractureSquare.PointNerve
