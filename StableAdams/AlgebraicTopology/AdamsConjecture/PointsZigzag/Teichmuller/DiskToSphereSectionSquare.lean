module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.DiskToSphereNerveSquare
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.DiskRigidSection
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.PermutativeFunctor

@[expose] public section

/-!
# Squares of natural values pushed through a functor

`sqU`: for functors `A B : 𝒞 ⥤ 𝒟` and `Φ : 𝒟 ⥤ ℰ` and a map `g : a ⟶ b`, a commutative square
`A.map g ≫ ub = ua ≫ B.map g` gives the commutative square
`(A ⋙ Φ).map g ≫ Φ.map ub = Φ.map ua ≫ (B ⋙ Φ).map g`.
-/

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 40000000

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (p : ℕ) [Fact p.Prime]

/-- **A square of natural values pushed through a functor, with abstract functors** (generic). -/
lemma sqU {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ] (A B : 𝒞 ⥤ 𝒟) (Φ : 𝒟 ⥤ ℰ) {a b : 𝒞}
    (g : a ⟶ b) (ua : A.obj a ⟶ B.obj a) (ub : A.obj b ⟶ B.obj b) (h : A.map g ≫ ub = ua ≫ B.map g) :
    (A ⋙ Φ).map g ≫ Φ.map ub = Φ.map ua ≫ (B ⋙ Φ).map g :=
  (Φ.map_comp _ _).symm.trans ((congrArg Φ.map h).trans (Φ.map_comp _ _))

end StableAdams.ArithmeticFractureSquare.PointNerve
