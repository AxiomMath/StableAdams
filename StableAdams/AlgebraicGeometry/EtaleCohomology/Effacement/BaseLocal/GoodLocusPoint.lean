/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.ComplexPointsComponent
public import StableAdams.Topology.Sheaves.ConstantSheaf.SingularComparisonPullback
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Functoriality of the maps on singular cohomology

* `hmap_map_comp`, `hmap_map_id`: the maps `ConstCoh.Hmap` induced by continuous maps respect
  composition and identities;
* `topRetr_comp_topIncl`: `topRetr X ≫ topIncl X = 𝟙 X`;
* `restrMap_top_comp_topIncl`: `restrMap φ ⊤ ≫ topIncl X = topIncl X' ≫ φ` for `φ : X' ⟶ X`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SheafComparison
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic AlgebraicGeometry MvPolynomial
  StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {A : Type} [CommRing A] [Algebra ℂ A] {m : ℕ}

section hmap

variable (k : Type) [Field k]

lemma hmap_map_comp {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (x : ConstCoh.H k (TopCat.toSSet.obj Z) n) :
    ConstCoh.Hmap k (TopCat.toSSet.map (f ≫ g)) n x =
      ConstCoh.Hmap k (TopCat.toSSet.map f) n (ConstCoh.Hmap k (TopCat.toSSet.map g) n x) := by
  rw [Functor.map_comp, ConstCoh.Hmap_comp_apply]

lemma hmap_map_id {X : TopCat.{0}} (n : ℕ) (x : ConstCoh.H k (TopCat.toSSet.obj X) n) :
    ConstCoh.Hmap k (TopCat.toSSet.map (𝟙 X)) n x = x := by
  rw [CategoryTheory.Functor.map_id, ConstCoh.Hmap_id]
  rfl

lemma topRetr_comp_topIncl (X : TopCat.{0}) : topRetr X ≫ topIncl X = 𝟙 X := by
  ext x
  rfl

lemma restrMap_top_comp_topIncl {X' X : TopCat.{0}} (φ : X' ⟶ X) :
    restrMap φ (⊤ : Opens X) ≫ topIncl X = topIncl X' ≫ φ := by
  ext x
  rfl

end hmap

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
