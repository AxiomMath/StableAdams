module

public import Mathlib.Algebra.Field.ZMod
public import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.SingularBisimplicialSet
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The higher killing statement

* `HigherKilling`: for every prime `p`, every affine `Z` of finite type over `ℂ` and every class
  `c` of degree `q + 2` on the analytic space of `Z` with `ZMod p` coefficients, there is an étale
  surjection `W ⟶ Z` along which `c` pulls back to zero.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace RDom

open ConstCoh

/-- **The degree-`q + 2` killing statement.** For affine `Z` over `Spec ℂ`, being of finite type is
`[LocallyOfFiniteType Z.hom]` (an affine source over an affine base is quasi-compact). -/
def HigherKilling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] (q : ℕ)
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) (q + 2)),
    ∃ (W : Over SpecC) (g : W ⟶ Z), Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) (q + 2) c = 0

end RDom

end StableAdams.EtaleHomotopyType
