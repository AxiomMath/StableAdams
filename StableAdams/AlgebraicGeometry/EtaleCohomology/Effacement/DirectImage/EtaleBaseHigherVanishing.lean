/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteMorphism
public import StableAdams.Topology.Sheaves.DirectImage.ProperFiniteFibers
public import Mathlib.Tactic.Lemma
public import Mathlib.Topology.Algebra.MvPolynomial
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coordinate homeomorphism `AffPt ℂ[x₁, …, x_m] ≃ₜ ℂ^m`

* `coordHomeo`: `AffPt ℂ[x₁, …, x_m] ≃ₜ ℂ^m`, sending a point to its values on the variables;
  `coordIso` is the same as an isomorphism of `TopCat`;
* `coordMapHom_eq`: for `g : ℂ[x₁, …, x_m] → A`, `coordMapHom g = comapHom g ≫ coordIso.hom`.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace TensorProduct MvPolynomial StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ}

/-- `AffPt ℂ[x₁, …, x_m] ≃ₜ ℂ^m`. -/
def coordHomeo : AffPt (MvPolynomial (Fin m) ℂ) ≃ₜ (Fin m → ℂ) where
  toFun x i := x (X i)
  invFun z := MvPolynomial.aeval z
  left_inv x := MvPolynomial.algHom_ext fun i => by simp
  right_inv z := funext fun i => by simp
  continuous_toFun := continuous_pi fun i => AffPt.continuous_apply _
  continuous_invFun := by
    rw [AffPt.continuous_iff]
    intro t
    simpa [MvPolynomial.coe_aeval_eq_eval] using MvPolynomial.continuous_eval t

/-- The coordinate iso in `TopCat`. -/
def coordIso : TopCat.of (AffPt (MvPolynomial (Fin m) ℂ)) ≅ TopCat.of (Fin m → ℂ) :=
  TopCat.isoOfHomeo (X := TopCat.of (AffPt (MvPolynomial (Fin m) ℂ))) (Y := TopCat.of (Fin m → ℂ)) coordHomeo

lemma coordMapHom_eq {A : Type} [CommRing A] [Algebra ℂ A] (g : MvPolynomial (Fin m) ℂ →ₐ[ℂ] A) :
    coordMapHom g = comapHom g ≫ (coordIso (m := m)).hom := rfl

variable (k : Type) [Field k] {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
