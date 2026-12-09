module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.CategoryTheory.Monoidal.Cartesian.OrderedFiniteProduct
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of ordered finite products over `ℂ`

`finProdPtHomeo f : P(∏ₖ f k) ≃ₜ ∏ₖ P(f k)` is the
iterated canonical point homeomorphism of fiber products over `ℂ`, and its `k`-th coordinate is the
point map of the actual projection `finπ f k` (`finProdPtHomeo_apply`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

open GradedPermCat

/-- `α 0 × ∏ α (succ i) ≃ₜ ∏ α i`. -/
def finConsHomeo {n : ℕ} (α : Fin (n + 1) → Type) [∀ i, TopologicalSpace (α i)] :
    α 0 × (∀ i : Fin n, α i.succ) ≃ₜ ∀ i, α i where
  toEquiv := Fin.consEquiv α
  continuous_toFun := continuous_pi fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

instance (f : Fin 0 → Over SpecC) : Subsingleton (Pt (finProd 0 f).hom) :=
  inferInstanceAs (Subsingleton (Pt (𝟙 SpecC)))

/-- Generic support: points of an ordered finite product over `ℂ`. -/
def finProdPtHomeo : ∀ {n : ℕ} (f : Fin n → Over SpecC), Pt (finProd n f).hom ≃ₜ ∀ k, Pt (f k).hom
  | 0, f => homeoOfSubsingleton (⟨𝟙 SpecC, Category.id_comp _⟩ : Pt (𝟙 SpecC)) (fun k => k.elim0)
  | n + 1, f => (prodPtHomeomorph (f 0).hom (finProd n fun k => f k.succ).hom).trans
      (((Homeomorph.refl _).prodCongr (finProdPtHomeo fun k => f k.succ)).trans
        (finConsHomeo fun k => Pt (f k).hom))

theorem finProdPtHomeo_apply : ∀ {n : ℕ} (f : Fin n → Over SpecC) (x : Pt (finProd n f).hom) (k : Fin n),
    finProdPtHomeo f x k = (ptE _).symm (ptE _ x ≫ finπ f k)
  | 0, _, _, k => k.elim0
  | n + 1, f, x, ⟨0, _⟩ => rfl
  | n + 1, f, x, ⟨k + 1, h⟩ => by
    show finProdPtHomeo (fun k => f k.succ) (prodPt _ _ x).2 ⟨k, Nat.lt_of_succ_lt_succ h⟩ = _
    rw [finProdPtHomeo_apply]
    rfl

end

end StableAdams.AlgebraicPermutativeCategories
