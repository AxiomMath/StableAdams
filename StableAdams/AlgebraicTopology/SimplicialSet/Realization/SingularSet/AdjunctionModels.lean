module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Transport of the realization–singular adjunction from the coordinate to the baseline model

Write
* `L_o ⊣ R_o` for `CoordinateSimplex.sSetTopAdj` (adapted from `sSetTopAdj` at Mathlib `6c193806`),
* `L_b ⊣ R_b` for Mathlib's `sSetTopAdj` (the baseline).

The coordinate identification is `alphaOB : R_o ≅ R_b`. The isomorphism of left adjoints
`theta : L_o ≅ L_b` is its conjugate (`leftIsoOfRightIso`, from Mathlib's `conjugateIsoEquiv`), and
it satisfies the unit equation `theta_unit`, composition being written with `≫` (left to right).
-/

open CategoryTheory

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.Models

section Generic

variable {C D : Type*} [Category C] [Category D] {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- The isomorphism of left adjoints conjugate to an isomorphism of right adjoints. -/
def leftIsoOfRightIso (β : R₁ ≅ R₂) : L₁ ≅ L₂ :=
  ((conjugateIsoEquiv adj₁ adj₂).symm β).symm

lemma leftIsoOfRightIso_unit (β : R₁ ≅ R₂) (c : C) :
    adj₁.unit.app c ≫ β.hom.app (L₁.obj c) ≫ R₂.map ((leftIsoOfRightIso adj₁ adj₂ β).hom.app c) =
      adj₂.unit.app c := by
  rw [← Category.assoc, unit_conjugateEquiv_symm adj₁ adj₂ β.hom c, Category.assoc,
    ← R₂.map_comp]
  have : ((conjugateEquiv adj₁ adj₂).symm β.hom).app c ≫
      (leftIsoOfRightIso adj₁ adj₂ β).hom.app c = 𝟙 _ :=
    (leftIsoOfRightIso adj₁ adj₂ β).inv_hom_id_app c
  rw [this]
  simp

end Generic

/-! ### The coordinate and baseline adjunctions -/

/-- `α : R_o ≅ R_b`, the coordinate identification (the definitions coincide). -/
noncomputable def alphaOB : CoordinateSimplex.toSSet.{u} ≅ TopCat.toSSet.{u} := CoordinateSimplex.toSSetIsoBaseline

/-- `θ : L_o ≅ L_b`. -/
noncomputable def theta : CoordinateSimplex.realization.{u} ≅ SSet.toTop.{u} :=
  leftIsoOfRightIso CoordinateSimplex.sSetTopAdj sSetTopAdj alphaOB

/-- `R_b(θ_K) α_{L_oK} η^o_K = η^b_K`. -/
theorem theta_unit (K : SSet.{u}) :
    CoordinateSimplex.sSetTopAdj.unit.app K ≫ alphaOB.hom.app (CoordinateSimplex.realization.obj K) ≫
      TopCat.toSSet.map (theta.hom.app K) = sSetTopAdj.unit.app K :=
  leftIsoOfRightIso_unit _ _ _ K

end StableAdams.GammaSpaceHomotopyTheory.Models
