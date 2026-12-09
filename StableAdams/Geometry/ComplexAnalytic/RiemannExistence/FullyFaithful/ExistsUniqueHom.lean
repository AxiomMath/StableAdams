module

public import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.FullyFaithful.Full
import Mathlib.AlgebraicGeometry.QuasiAffine
import StableAdams.AlgebraicGeometry.Analytification.PathComponentsFiniteType
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Full faithfulness of complex points on finite étale covers, unconditionally

The path-component premise `hpc` of `existsUnique_hom_of_continuous_of_pathComponents` is discharged
by `analyticPathComponents_lft`, applied at the actual fibre product `X₁ ×_S X₂` with its structure
map `vStr`. The fibre product is locally of finite type over `ℂ` because `pullback.fst` is a base
change of the finite `f₂` (`locallyOfFiniteType_vStr`).

* `existsUnique_overHom_of_continuous_lft`: the `ptFunctor` form, with its Noetherian and
  separatedness hypotheses and no `hpc`;
* **`existsUnique_overHom_of_continuous_affine`**: over an affine `Z` locally of finite type, for
  finite `g₁` and finite étale `g₂`, the separatedness of `W₂` and the Noetherianity of the fibre
  product are derived, giving an unconditional full faithfulness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.EtaleHomotopyType

namespace Artin

section scheme

variable {X₁ X₂ S : Scheme.{0}} (s : S ⟶ SpecC) (f₁ : X₁ ⟶ S) (f₂ : X₂ ⟶ S)

instance locallyOfFiniteType_vStr [IsFinite f₂] [LocallyOfFiniteType (f₁ ≫ s)] :
    LocallyOfFiniteType (vStr s f₁ f₂) := by
  unfold vStr
  infer_instance

variable [IsFinite f₂] [Etale f₂] [IsSeparated (f₂ ≫ s)] [LocallyOfFiniteType (f₁ ≫ s)]
  [TopologicalSpace.NoetherianSpace ↥(pullback f₁ f₂ : Scheme.{0})]

end scheme

section overForm

variable {Z W₁ W₂ : Over SpecC} (g₁ : W₁ ⟶ Z) (g₂ : W₂ ⟶ Z)

/-- **Full faithfulness of `ptFunctor` on finite étale covers** (without `hpc`). -/
theorem existsUnique_overHom_of_continuous_lft
    [IsFinite g₂.left] [Etale g₂.left] [IsSeparated W₂.hom] [LocallyOfFiniteType W₁.hom]
    [TopologicalSpace.NoetherianSpace ↥(pullback g₁.left g₂.left : Scheme.{0})]
    (σ : ptFunctor.obj W₁ → ptFunctor.obj W₂) (hσc : Continuous σ)
    (hσ : ∀ a, ptFunctor.map g₂ (σ a) = ptFunctor.map g₁ a) :
    ∃! u : W₁ ⟶ W₂, u ≫ g₂ = g₁ ∧ ∀ a, ptFunctor.map u a = σ a := by
  have : LocallyOfFiniteType (g₁.left ≫ Z.hom) := by rw [Over.w g₁]; infer_instance
  have : LocallyOfFiniteType (Over.mk (vStr Z.hom g₁.left g₂.left)).hom :=
    inferInstanceAs (LocallyOfFiniteType (vStr Z.hom g₁.left g₂.left))
  exact existsUnique_overHom_of_continuous g₁ g₂ (analyticPathComponents_lft _) σ hσc hσ

/-- **Unconditional full faithfulness over an affine base**: finite `g₁`, finite étale `g₂`. -/
theorem existsUnique_overHom_of_continuous_affine [IsAffine Z.left] [LocallyOfFiniteType Z.hom]
    [IsFinite g₁.left] [IsFinite g₂.left] [Etale g₂.left]
    (σ : ptFunctor.obj W₁ → ptFunctor.obj W₂) (hσc : Continuous σ)
    (hσ : ∀ a, ptFunctor.map g₂ (σ a) = ptFunctor.map g₁ a) :
    ∃! u : W₁ ⟶ W₂, u ≫ g₂ = g₁ ∧ ∀ a, ptFunctor.map u a = σ a := by
  have : IsSeparated W₂.hom := by rw [← Over.w g₂]; infer_instance
  have : LocallyOfFiniteType W₁.hom := by rw [← Over.w g₁]; infer_instance
  have : IsAffine W₁.left := isAffine_of_isAffineHom g₁.left
  have : IsAffine (pullback g₁.left g₂.left) := isAffine_of_isAffineHom (pullback.fst g₁.left g₂.left)
  have : LocallyOfFiniteType (vStr Z.hom g₁.left g₂.left) := by
    have : LocallyOfFiniteType (g₁.left ≫ Z.hom) := by rw [Over.w g₁]; infer_instance
    infer_instance
  have : IsLocallyNoetherian (pullback g₁.left g₂.left) :=
    LocallyOfFiniteType.isLocallyNoetherian (vStr Z.hom g₁.left g₂.left)
  have : IsNoetherian (pullback g₁.left g₂.left) := {}
  exact existsUnique_overHom_of_continuous_lft g₁ g₂ σ hσc hσ

end overForm

end Artin

end StableAdams.EtaleHomotopyType
