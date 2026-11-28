/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-torsion stalks of a finite pushforward

`push_stalk_nsmul_eq_zero`: for `f : X ⟶ ℂ^m` finite-closed and a sheaf `F` on `X`, the stalk of
`f_* F` at `y` is killed by `p` when the stalks of `F` at the points of `f⁻¹{y}` are. The proof goes
through `stalkProdIso`.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial
 StableAdams.EtaleHomotopyType.FiniteAnalytic
 AlgebraicGeometry StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  {G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A} {δ : MvPolynomial (Fin (m' + 1)) ℂ} {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
/-- Stalks of a finite pushforward of a sheaf with `p`-torsion stalks over the fibre are `p`-torsion. -/
theorem push_stalk_nsmul_eq_zero {X : TopCat.{0}} {m : ℕ} (f : X ⟶ TopCat.of (Fin m → ℂ))
    (F : TopCat.Sheaf AddCommGrpCat.{0} X) (hf : IsFiniteClosed f) (y : Fin m → ℂ)
    (htor : ∀ x : X, f x = y → ∀ s : F.presheaf.stalk x, p • s = 0)
    (t : TopCat.Presheaf.stalk (C := AddCommGrpCat.{0}) (TopCat.Sheaf.presheaf (C := AddCommGrpCat.{0})
      ((oPush f).obj F)) y) : p • t = 0 := by
  let e := (stalkProdIso f hf F y).addCommGroupIsoToAddEquiv
  apply e.injective
  refine (map_nsmul e p t).trans (Eq.trans ?_ (map_zero e).symm)
  apply (Concrete.productEquiv (fun x : Fib f y => F.presheaf.stalk x.1)).injective
  funext x
  simp only [Concrete.productEquiv_apply_apply, map_nsmul, map_zero]
  exact htor x.1 x.2 _

variable (G' δ p)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
