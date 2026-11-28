module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.AnalyticPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.TeichmullerFrobeniusSquares
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological power maps of `ℂ^×` and of the sphere model

* `powTopK k : ℂ^× ⟶ ℂ^×`: the continuous map `w ↦ w^k`;
* `powTopSK k i`: the induced self-map of the topological sphere model `sphTop i`, the conjugate
  of `(sphereModel i).map (powTopK k)` by the comparison `sphTopCmp i`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-- The continuous `k`-th power map of `ℂ^×`. -/
def powTopK (k : ℕ) : CTop ⟶ CTop := TopCat.ofHom ⟨powMonoidHom k, continuous_pow k⟩

/-- The `k`-th power map of the topological sphere model `sphTop i`. -/
def powTopSK (k i : ℕ) : sphTop i ⟶ sphTop i :=
  (sphTopCmp i).inv ≫ (sphereModel i).map (powTopK k) ≫ (sphTopCmp i).hom

end StableAdams.ArithmeticFractureSquare.PointNerve
