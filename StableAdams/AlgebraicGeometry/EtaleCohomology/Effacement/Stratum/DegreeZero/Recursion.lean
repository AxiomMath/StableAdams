/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Sheaves.DirectImage.FiniteFiberExact
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stalks of the pushforward of a morphism along a finite map

`push_stalk_bijective_of_fibre`: for `f` finite-closed and `α : F ⟶ G`, the stalk of `f_* α` at `y`
is bijective when the stalks of `α` at every point of `f⁻¹{y}` are. The proof goes through the stalk
product (`stalkProd_naturality`).
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial
 StableAdams.EtaleHomotopyType.FiniteAnalytic
 AlgebraicGeometry StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **Stalks of a finite pushforward of a morphism are bijective over good fibres.** -/
theorem push_stalk_bijective_of_fibre {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : IsFiniteClosed f)
    {F G : TopCat.Sheaf AddCommGrpCat.{0} X} (α : F ⟶ G) (y : Y)
    (hα : ∀ x : X, f x = y → Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x).map α.hom)) :
    Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).map α.hom)) := by
  have hiso : ∀ x : Fib f y, IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.1).map α.hom) := fun x =>
    (ConcreteCategory.isIso_iff_bijective _).2 (hα x.1 x.2)
  have hPi : IsIso (Limits.Pi.map (fun x : Fib f y =>
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.1).map α.hom)) := by
    have := Limits.Pi.map_isIso (fun x : Fib f y =>
      (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} x.1).map α.hom)
    exact this
  have hsq := stalkProd_naturality f (F := F) (G := G) α y
  have hF : IsIso (StableAdams.EtaleHomotopyType.FiniteAnalytic.stalkProd f F y) := (stalkProdIso f hf F y).isIso_hom
  have hG : IsIso (StableAdams.EtaleHomotopyType.FiniteAnalytic.stalkProd f G y) := (stalkProdIso f hf G y).isIso_hom
  have h2 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).map α.hom) ≫ StableAdams.EtaleHomotopyType.FiniteAnalytic.stalkProd f G y) := by
    rw [hsq]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hF hPi
  have h3 : IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{0} y).map
      ((TopCat.Presheaf.pushforward AddCommGrpCat.{0} f).map α.hom)) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hG h2
  exact (ConcreteCategory.isIso_iff_bijective _).1 h3

variable {m' : ℕ} {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
  (G' : MvPolynomial (Fin (m' + 2)) ℂ →ₐ[ℂ] A) (δ : MvPolynomial (Fin (m' + 1)) ℂ)

variable (k : Type) [Field k]

variable {G' δ k}

variable (G' δ k)

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
