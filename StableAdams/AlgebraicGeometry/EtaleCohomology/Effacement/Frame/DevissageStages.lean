/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.Model
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame model is of finite type

`finiteType_model`: for a subalgebra `S ⊆ Γ(W)` containing the image of `ℂ[x]`, with
`g : W ⟶ Spec ℂ[x]_δ`, such that `modelPoly : ℂ[x] → S` is finite, `S` is a `ℂ`-algebra of finite
type.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian AlgebraicGeometry TensorProduct StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType
 StableAdams.EtaleHomotopyType.Artin

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (δ : MvPolynomial (Fin m) ℂ) {W : Over SpecC} [IsAffine W.left]
  (g : W ⟶ specOver (Localization.Away δ)) {S : Subalgebra ℂ (ZAlg W)} (hS : (polyHom δ g).range ≤ S)
  (hden : ∀ d : ZAlg W, ∃ n : ℕ, polyHom δ g δ ^ n * d ∈ S)
  (hfin : (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).Finite)
  (R : OSh (TopCat.of (Fin m → ℂ))) {p : ℕ} [Fact p.Prime]
  (τ : (oPull (ptFunctor.map g ≫ ptAwayHom δ ≫ openIncl (complOpen δ))).obj R ≅
      (constantSheaf (Opens.grothendieckTopology (ptFunctor.obj W)) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of (ZMod p)))

include hfin in
lemma finiteType_model : Algebra.FiniteType ℂ S := by
  let _ : Algebra (MvPolynomial (Fin m) ℂ) S := (modelPoly δ g hS : MvPolynomial (Fin m) ℂ →+* S).toAlgebra
  have : IsScalarTower ℂ (MvPolynomial (Fin m) ℂ) S :=
    IsScalarTower.of_algebraMap_eq fun r => ((modelPoly δ g hS).commutes r).symm
  have : Module.Finite (MvPolynomial (Fin m) ℂ) S := hfin
  exact Algebra.FiniteType.trans (S := MvPolynomial (Fin m) ℂ) inferInstance inferInstance

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
