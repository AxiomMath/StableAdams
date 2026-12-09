module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.UncompletedPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.RigidSection
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Commutative squares of rigid-section morphisms and the completion unit

* `structRigSHom_square`: a commutative square of structurally natural families on the full nerves
  gives a commutative square of morphisms of Γ-spaces with rigid sections;
* `ofNT`: a natural transformation of point functors of the `(S, N)` system as a structurally
  natural family;
* `unitNat`: the completion unit `completionUnit₀` as a natural transformation `𝟭 ⟶ C_p` on
  `SSet.{0}` (natural by `completionUnit₀_naturality`).
-/

universe v

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 4000000

/-! ### Commutative squares of structurally natural families -/

section square

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {C : ObjectProperty (SimplexCategoryᵒᵖ ⥤ Over B)}
  {hD : ∀ {n : ℕ} (J : Fin n → ℕ), C (diagN P J)}
  {hR : ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)), C (rigN P J S)} {hpt : P.BasepointFixed}
  {E1 E2 E3 E4 : C.FullSubcategory ⥤ SSet.{v}}
  (α : StructTrans C hD hR hpt E1 E2) (β : StructTrans C hD hR hpt E2 E4)
  (α' : StructTrans C hD hR hpt E1 E3) (β' : StructTrans C hD hR hpt E3 E4)
  (hT : C ptSimp) (v1 : (E1.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (v2 : (E2.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (v3 : (E3.obj (termC C hT)).obj (op (SimplexCategory.mk 0)))
  (v4 : (E4.obj (termC C hT)).obj (op (SimplexCategory.mk 0))) (hcs : ConstSymm P)

/-- **A commutative square of structurally natural families on the full nerves gives a commutative square of
morphisms of Γ-spaces with rigid sections.** -/
theorem structRigSHom_square (h : ∀ {n : ℕ} (J : Fin n → ℕ), α.appF J ≫ β.appF J = α'.appF J ≫ β'.appF J) :
    (structRigSHom α hT v1 v2 hcs).comp (structRigSHom β hT v2 v4 hcs) =
      (structRigSHom α' hT v1 v3 hcs).comp (structRigSHom β' hT v3 v4 hcs) := by
  apply RigSHom.ext
  apply GradedHom.ext
  refine ObjectProperty.hom_ext _ ?_
  have hp : structPreGammaMap α ≫ structPreGammaMap β = structPreGammaMap α' ≫ structPreGammaMap β' := by
    refine NatTrans.ext (funext fun X => NatTrans.ext (funext fun k => ConcreteCategory.hom_ext _ _ fun p => ?_))
    obtain ⟨a, x⟩ := p
    exact congrArg (Sigma.mk a)
      (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ k) : _ → _) x) (h (vecI a)))
  exact (EtGamma.normMap_comp _ _ _ _ _).symm.trans
    ((congrArg (EtGamma.normMap _ _) hp).trans (EtGamma.normMap_comp _ _ _ _ _))

end square

variable (p : ℕ) [Fact p.Prime]

/-- A natural transformation of point functors of the `(S, N)` system as a structurally natural family. -/
abbrev ofNT {E0 E0' : CT.FullSubcategory ⥤ SSet.{0}} (β : E0 ⟶ E0') :
    StructTrans CT hDT hRT (basepointFixed_SN ZB) E0 E0' :=
  StructTrans.ofNatTrans (C := CT) (hD := hDT) (hR := hRT) (hpt := basepointFixed_SN ZB) β

/-- The completion unit as a natural transformation `𝟭 ⟶ C_p` on `SSet.{0}`. -/
def unitNat : 𝟭 SSet.{0} ⟶ StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p where
  app X := StableAdams.ArithmeticFractureSquare.Totalization.completionUnit₀ p X
  naturality _ _ f := StableAdams.ArithmeticFractureSquare.ModP.Et.completionUnit₀_naturality p f

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

variable (hpq : p ≠ q)

end StableAdams.ArithmeticFractureSquare.PointNerve
