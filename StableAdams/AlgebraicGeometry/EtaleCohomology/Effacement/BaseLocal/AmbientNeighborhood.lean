/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.BaseLocal.ClosedStratumVanishing
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `Spec A` over `ℂ` through `Spec R`

Let `A` be an `R`-algebra, both over `ℂ`.

* `algOverIso`: `Spec A` over `ℂ` through `Spec R` (`algOver A`) is isomorphic to
  `Over.mk (specStr A)`, by the identity of `Spec A` (`algOverIso_hom_left`).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

open StableAdams.EtaleHomotopyType.HigherKilling

variable {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A] [Algebra R A]
  [IsScalarTower ℂ R A]

variable (A) in
/-- `Spec A` over `ℂ` through `Spec R` is `Spec A` over `ℂ`. -/
def algOverIso : algOver (A := R) A ≅ Over.mk (specStr A) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])

lemma algOverIso_hom_left : (algOverIso (R := R) A).hom.left = 𝟙 _ := rfl

variable {p : ℕ} [Fact p.Prime]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
