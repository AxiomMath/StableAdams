module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Simplicial homology as a functor of the coefficient module over a field

Let `K` be a field and `X` a simplicial set.  The assignment `A ↦ H_n(X; A)` is an additive
endofunctor of `ModuleCat K` (`coeffHomologyFunctor`).  This gives:

* `homologyIsoOfIso` : an isomorphism `M ≅ M'` of coefficients induces `H_n(X; M) ≅ H_n(X; M')`;
* `homologyBiproductIso` : homology turns a finite biproduct of coefficients into a biproduct;
* `coeffIsoBiproduct` : a finite-dimensional `K`-vector space `M` is `⨁_{Fin (finrank M)} K`;
* `homology_finite_and_finrank_of_finite` : if `H_n(X; K)` is finite dimensional, then so is
  `H_n(X; M)`, and `finrank K H_n(X; M) = finrank K H_n(X; K) * finrank K M`.

Everything lives in the namespace `StableAdams.EtaleHomotopyType.OddSphere.CoefficientHomologyFunctor`.
-/

@[expose] public section

namespace StableAdams.EtaleHomotopyType.OddSphere.CoefficientHomologyFunctor

open CategoryTheory CategoryTheory.Limits AlgebraicTopology

universe u

variable {K : Type u} [Field K]

/-- The functor `A ↦ H_n(X; A)` from `ModuleCat K` to itself, for a fixed simplicial set `X`
and degree `n`.  Its value on `A` is `X.homology A n` by definition. -/
noncomputable def coeffHomologyFunctor (X : SSet.{u}) (n : ℕ) :
    ModuleCat.{u} K ⥤ ModuleCat.{u} K :=
  SSet.chainComplexFunctor (ModuleCat.{u} K) ⋙
    (CategoryTheory.evaluation SSet.{u} (ChainComplex (ModuleCat.{u} K) ℕ)).obj X ⋙
      HomologicalComplex.homologyFunctor (ModuleCat.{u} K) (ComplexShape.down ℕ) n

instance coeffHomologyFunctor_additive (X : SSet.{u}) (n : ℕ) :
    (coeffHomologyFunctor (K := K) X n).Additive := by
  unfold coeffHomologyFunctor
  infer_instance

@[simp]
theorem coeffHomologyFunctor_obj (X : SSet.{u}) (n : ℕ) (A : ModuleCat.{u} K) :
    (coeffHomologyFunctor (K := K) X n).obj A = X.homology A n := rfl

/-! ### Isomorphisms of coefficients -/

/-- An isomorphism of coefficient modules `M ≅ M'` induces an isomorphism of simplicial
homology `H_n(X; M) ≅ H_n(X; M')`. -/
noncomputable def homologyIsoOfIso {M M' : ModuleCat.{u} K} (e : M ≅ M') (X : SSet.{u})
    (n : ℕ) : X.homology M n ≅ X.homology M' n :=
  (coeffHomologyFunctor X n).mapIso e

/-! ### Finite biproducts of coefficients -/

/-- Homology takes a finite biproduct of coefficients to the biproduct of the homologies. -/
noncomputable def homologyBiproductIso (X : SSet.{u}) (n : ℕ) {J : Type} [Finite J]
    (f : J → ModuleCat.{u} K) :
    X.homology (⨁ f) n ≅ ⨁ fun j => X.homology (f j) n :=
  (coeffHomologyFunctor (K := K) X n).mapBiproduct f

/-- A finite-dimensional `K`-vector space is isomorphic to a finite biproduct of copies of `K`,
indexed by `Fin (finrank K M)`. -/
noncomputable def coeffIsoBiproduct (M : ModuleCat.{u} K) [Module.Finite K M] :
    M ≅ ⨁ (fun _ : Fin (Module.finrank K M) => ModuleCat.of K K) :=
  LinearEquiv.toModuleIso (Module.finBasis K M).equivFun ≪≫
    (ModuleCat.biproductIsoPi (fun _ : Fin (Module.finrank K M) => ModuleCat.of K K)).symm

/-- **Homology with finite-dimensional coefficients.**  If `H_n(X; K)` is finite dimensional
over `K`, then for a finite-dimensional `K`-vector space `M` of dimension `r`, `H_n(X; M)` is
finite dimensional of dimension `r · dim_K H_n(X; K)`. -/
theorem homology_finite_and_finrank_of_finite (X : SSet.{u}) (n : ℕ) (M : ModuleCat.{u} K)
    [Module.Finite K M] [Module.Finite K (X.homology (ModuleCat.of K K) n : ModuleCat.{u} K)] :
    Module.Finite K (X.homology M n : ModuleCat.{u} K) ∧
      Module.finrank K (X.homology M n : ModuleCat.{u} K) =
        Module.finrank K (X.homology (ModuleCat.of K K) n : ModuleCat.{u} K) *
          Module.finrank K M := by
  let V : ModuleCat.{u} K := X.homology (ModuleCat.of K K) n
  let e : X.homology M n ≅
      ModuleCat.of K (∀ _ : Fin (Module.finrank K M), (V : Type u)) :=
    homologyIsoOfIso (coeffIsoBiproduct M) X n ≪≫ homologyBiproductIso X n
      (fun _ : Fin (Module.finrank K M) => ModuleCat.of K K) ≪≫
        ModuleCat.biproductIsoPi (fun _ : Fin (Module.finrank K M) => V)
  let g : (X.homology M n : ModuleCat.{u} K) ≃ₗ[K]
      (∀ _ : Fin (Module.finrank K M), (V : Type u)) :=
    e.toLinearEquiv
  have hfin : Module.Finite K (X.homology M n : ModuleCat.{u} K) := Module.Finite.equiv g.symm
  refine ⟨hfin, ?_⟩
  rw [g.finrank_eq, Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  ring

end StableAdams.EtaleHomotopyType.OddSphere.CoefficientHomologyFunctor
