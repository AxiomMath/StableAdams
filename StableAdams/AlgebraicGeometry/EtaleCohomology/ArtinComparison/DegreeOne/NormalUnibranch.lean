module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.NormalExtension.AffineOfDenseOpen
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.AffineFiniteType
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# H¹ killing in all dimensions, from the two analytic cores

**`h1_killing_of_cores`**: assume `NormalUnibranch` and `DenseOpenRE`. Then every class in
`H¹(Pt Z; 𝔽_p)` of every affine `Z`, locally of finite type over `ℂ`, is killed by a finite étale
surjection. The proof uses `riemannExistenceAffine_of_cores` and
`h1_killing_of_riemannExistence_affine`. The two premises are explicit hypotheses.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

open ConstCoh

/-- **H¹ killing for all affine finite-type complex schemes** (conditional on the two cores). -/
theorem h1_killing_of_cores (hUB : NormalUnibranch) (hD : DenseOpenRE) (p : ℕ) [Fact p.Prime]
    (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    (c : H (ZMod p) (TopCat.toSSet.obj (ptFunctor.obj Z)) 1) :
    ∃ (W : Over SpecC) (g : W ⟶ Z),
      AlgebraicGeometry.IsFinite g.left ∧ Etale g.left ∧ Surjective g.left ∧
      Hmap (ZMod p) (TopCat.toSSet.map (ptFunctor.map g)) 1 c = 0 :=
  h1_killing_of_riemannExistence_affine p Z (riemannExistenceAffine_of_cores hUB hD Z) c

end Artin

end StableAdams.EtaleHomotopyType
