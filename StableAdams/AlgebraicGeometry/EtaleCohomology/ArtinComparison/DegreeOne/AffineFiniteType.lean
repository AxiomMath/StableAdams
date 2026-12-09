module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.RealAlgebraicSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `H¹` killing over affine finite-type complex schemes

`StableAdams.ConnectiveComplexKTheory.SingularLocal.analyticLocallyH1Trivial`
discharges the local-triviality premise of
`h1_killing_of_riemannExistence` for every affine complex scheme of finite type: singular,
nonreduced, reducible, disconnected or empty.

* **`h1_killing_of_riemannExistence_affine`**: for `Z` affine of finite type, `RiemannExistenceAffine Z`
  implies that every class `c ∈ H¹(Pt Z; 𝔽_p)` is killed by a finite étale surjection. The premise
  `RiemannExistenceAffine Z` remains explicit.
-/

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Simplicial TopCat

namespace StableAdams.EtaleHomotopyType

namespace Artin

open ConstCoh

/-- **`H¹` killing for affine finite-type complex schemes, from Riemann existence.** -/
theorem h1_killing_of_riemannExistence_affine (p : ℕ) [Fact p.Prime] (Z : Over SpecC)
    [IsAffine Z.left] [LocallyOfFiniteType Z.hom] (hRE : RiemannExistenceAffine Z)
    (c : H (ZMod p) (toSSet.obj (ptFunctor.obj Z)) 1) :
    ∃ (W : Over SpecC) (g : W ⟶ Z),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (toSSet.map (ptFunctor.map g)) 1 c = 0 :=
  h1_killing_of_riemannExistence p Z hRE
    (StableAdams.ConnectiveComplexKTheory.SingularLocal.analyticLocallyH1Trivial (ZMod p) Z) c

end Artin

end StableAdams.EtaleHomotopyType
