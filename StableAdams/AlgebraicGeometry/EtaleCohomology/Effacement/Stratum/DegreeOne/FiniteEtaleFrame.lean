/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.DegreeOne.LocalSystem
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.IsoFrameTrivialization
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.DirectImage.DegreeOne.FiniteEtaleTrivialization
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.ConstantOnCover

@[expose] public section

/-!
# Finite stalks of a finite pushforward

`finite_push_stalk`: for `f : X ⟶ ℂ^m` finite-closed and a sheaf `F` on `X`, the stalk of `f_* F` at
`y` is finite when the stalks of `F` at the points of `f⁻¹{y}` are. The stalks of `f_* F` are finite
products of stalks of `F` (`stalkProdIso`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  AlgebraicGeometry StableAdams.EtaleHomotopyType.Artin StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

section generic

variable {X : TopCat.{0}} {m : ℕ} (f : X ⟶ TopCat.of (Fin m → ℂ)) (F : TopCat.Sheaf AddCommGrpCat.{0} X)
  (hf : IsFiniteClosed f) (δ : MvPolynomial (Fin m) ℂ) (hcovO : IsCoveringMapOn f (complOpen δ : Set (Fin m → ℂ)))
  (hF : ∀ U ∈ contrOpens (complOpen δ), ∀ V : Opens X, (V : Set X) ⊆ f ⁻¹' U → Set.InjOn f V → f '' V = U →
      ∀ x (hx : x ∈ V), Function.Bijective (F.presheaf.germ V x hx))
  (G : Type) [AddCommGroup G]

include hf in
/-- Stalks of a finite pushforward are finite when the stalks over the fibre are. -/
lemma finite_push_stalk (y : Fin m → ℂ) (hfin : ∀ x : X, f x = y → Finite (F.presheaf.stalk x)) :
    Finite (TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPush f).obj F)) y) := by
  have : Finite (Fib f y) := hf.finite_fib y
  have : ∀ x : Fib f y, Finite (F.presheaf.stalk x.1) := fun x => hfin x.1 x.2
  have e := (stalkProdIso f hf F y).addCommGroupIsoToAddEquiv.toEquiv.trans
      (Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1))
  exact Finite.of_equiv _ e.symm

end generic

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A} {δ : MvPolynomial (Fin (m' + 1)) ℂ}
  {k : Type} [Field k]

variable (k G' δ)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
