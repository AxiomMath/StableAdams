module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ActionCategory.FixedRankPoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import StableAdams.AlgebraicGeometry.Limits.CoproductOnePointMaps
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rank decomposition of the complex points of the total object scheme

For a graded permutative category `P` over `ℂ` and a simplex `s`, every complex point of the total object scheme
`TO = ∐ₙ Xⁿ_s` lies in exactly one rank:

* `specC_eq`: `Spec ℂ` has exactly one point (Mathlib's `Unique (PrimeSpectrum ℂ)`);
* **`ptRankOb x : Σ n, Xⁿ_s(ℂ)`**: the rank and the analytic point of a complex point `x` of `TO`
  (`sigma_point_factor`);
* **`ptRankOb_eq`**: it is characterized by any factorization `x = y ≫ ιO n` (`sigma_point_index_unique`,
  `sigma_point_lift_unique`); in particular **`ptRankOb_rkO`**: on the rank-`r` points `rkO r y` it is
  `⟨r, y⟩`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

theorem specC_eq (a b : SpecC) : a = b := Subsingleton.elim (α := PrimeSpectrum ℂ) a b

variable {P : GradedPermCat (Over SpecC)} (s : SimplexCategoryᵒᵖ)

/-- The point of `Spec ℂ`. -/
def specPt : SpecC := (default : PrimeSpectrum ℂ)

theorem exists_rank (x : P.PtO s (𝟙_ (Over SpecC)).hom) :
    ∃ n, ∃ y : SpecC ⟶ (P.Xs s n).left, y ≫ P.ιO s n = x.1 :=
  sigma_point_factor (fun n => (P.Xs s n).left) x.1 specPt fun a => specC_eq a specPt

/-- The rank of a complex point of `TO`. -/
def ptRank (x : P.PtO s (𝟙_ (Over SpecC)).hom) : ℕ := (exists_rank s x).choose

/-- The rank-component map of a complex point of `TO`. -/
def ptLeft (x : P.PtO s (𝟙_ (Over SpecC)).hom) : SpecC ⟶ (P.Xs s (ptRank s x)).left :=
  (exists_rank s x).choose_spec.choose

theorem ptLeft_spec (x : P.PtO s (𝟙_ (Over SpecC)).hom) : ptLeft s x ≫ P.ιO s (ptRank s x) = x.1 :=
  (exists_rank s x).choose_spec.choose_spec

theorem ptLeft_hom (x : P.PtO s (𝟙_ (Over SpecC)).hom) : ptLeft s x ≫ (P.Xs s (ptRank s x)).hom = 𝟙 _ := by
  rw [← ι_pO, ← Category.assoc, ptLeft_spec]
  exact x.2

/-- **The rank and analytic point of a complex point of `TO`.** -/
def ptRankOb (x : P.PtO s (𝟙_ (Over SpecC)).hom) : Σ n, P.XP n s :=
  ⟨ptRank s x, ⟨ptLeft s x, ptLeft_hom s x⟩⟩

theorem sigma_pt_eq {n r : ℕ} (yn : SpecC ⟶ (P.Xs s n).left) (hn : yn ≫ (P.Xs s n).hom = 𝟙 _)
    (y : P.XP r s) (h : yn ≫ P.ιO s n = y.1 ≫ P.ιO s r) :
    (⟨n, ⟨yn, hn⟩⟩ : Σ n, P.XP n s) = ⟨r, y⟩ := by
  have hnr : n = r := sigma_point_index_unique (fun n => (P.Xs s n).left) yn y.1 h specPt
  subst hnr
  have hy : yn = y.1 := sigma_point_lift_unique (fun n => (P.Xs s n).left) yn y.1 h
  subst hy
  rfl

/-- **The rank decomposition is characterized by any factorization.** -/
theorem ptRankOb_eq (x : P.PtO s (𝟙_ (Over SpecC)).hom) {r : ℕ} (y : P.XP r s) (hx : x.1 = y.1 ≫ P.ιO s r) :
    ptRankOb s x = ⟨r, y⟩ :=
  sigma_pt_eq s _ _ y ((ptLeft_spec s x).trans hx)

/-- **On rank-`r` points it is `⟨r, y⟩`.** -/
theorem ptRankOb_rkO {r : ℕ} (y : P.XP r s) : ptRankOb s (rkO r (ptE _ y)) = ⟨r, y⟩ :=
  ptRankOb_eq s _ y rfl

end StableAdams.ArithmeticFractureSquare.Coherent
