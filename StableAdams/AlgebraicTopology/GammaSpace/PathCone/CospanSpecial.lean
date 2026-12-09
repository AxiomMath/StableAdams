module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Product
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed Segal map

* `segP B n : B(n₊) → B(1₊)ⁿ` is the Segal map as a map of *pointed* simplicial sets into the
  concrete power `PtPow`; its underlying map is literally `GammaSpace.segalMap`
  (`toSSet_map_segP`), so `B` is special iff every `segP B n` is a weak equivalence of the pointed
  model (`isSpecial_iff_segP`). It is natural in `B` (`segP_nat`).
* `isIso_piMap`: a product of isomorphisms of pointed simplicial sets is an isomorphism.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure

open PtSSet StableAdams.SectionedFibrationClassification.BFGamma

/-! ### The pointed Segal map -/

/-- The Segal map `B(n₊) → B(1₊)ⁿ` as a map of pointed simplicial sets. -/
def segP (B : GammaSpace.{u}) (n : ℕ) :
    B.obj.obj (FinPt.of n) ⟶ PtPow (B.obj.obj (FinPt.of 1)) n :=
  plift fun i => B.obj.map (FinPt.proj n i)

/-- Its underlying map is literally the Segal map. -/
lemma toSSet_map_segP (B : GammaSpace.{u}) (n : ℕ) : toSSet.map (segP B n) = B.segalMap n := rfl

/-- Naturality of the pointed Segal maps. -/
lemma segP_nat {A B : GammaSpace.{u}} (φ : A ⟶ B) (n : ℕ) :
    φ.hom.app (FinPt.of n) ≫ segP B n = segP A n ≫ powMap (φ.hom.app (FinPt.of 1)) n :=
  phom_ext fun i => by
    simp only [segP, Category.assoc, plift_π, piMap_π, plift_π_assoc]
    exact (φ.hom.naturality (FinPt.proj n i)).symm

attribute [local instance] bfModel PointedSimplicialSetModel.PointedModel.modelCategory

lemma isSpecial_iff_segP (B : GammaSpace.{u}) :
    B.IsSpecial ↔ ∀ n, WeakEquivalence (segP B n) := by
  refine forall_congr' fun n => ?_
  rw [weakEquivalence_iff]
  exact Iff.rfl

instance : ProperModelDerivedPullback.IsRightProper PtSSet.{u} := PointedSimplicialSetModel.PointedModel.isRightProper

/-! ### Finite products -/

section Products

variable {J : Type} [Finite J] (X : J → GammaSpace.{u})

instance isIso_piMap {ι : Type} {W W' : ι → PtSSet.{u}} (f : ∀ i, W i ⟶ W' i)
    [∀ i, IsIso (f i)] : IsIso (piMap f) :=
  ⟨⟨piMap fun i => inv (f i), phom_ext fun i => by simp, phom_ext fun i => by simp⟩⟩

end Products

end StableAdams.GammaSpaceHomotopyTheory.SpecialPathConeClosure
