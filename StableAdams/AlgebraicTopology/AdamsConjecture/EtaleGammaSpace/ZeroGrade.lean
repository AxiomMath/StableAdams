module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.UnnormalizedDiagram
public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.Normalization

@[expose] public section

/-!
# Zero rank and the zero grade vector

For a graded permutative category `P` over `Spec ℂ`:

* `isTerminal_rigN_zero`: every degree of every zero-grade rigid diagonal nerve (any `n`, any rigid
  subset `S`, including `∅` and `n = 0`) is terminal; `termL`: the terminal simplicial scheme
  `Spec ℂ` as an object of `LFTSimp`;
* `vec_eq_zv`, `zv_zero_eq`: a grade vector all of whose coordinates vanish is the zero vector
  `zv X`; in particular every grade vector over `0₊` is;
* `natGammaU = H(ULift ℕ)`: the Γ-space `𝒩` lifted to universe `v`.
-/

universe v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.GammaSpaceHomotopyTheory Opposite

set_option maxHeartbeats 4000000

namespace StableAdams.AlgebraicPermutativeCategories

namespace EtGamma

open GradedPermCat StrictPermCat

variable (P : GradedPermCat (Over specC)) (hP : GoodFactors P)

/-- Every degree of a zero-grade rigid diagonal action nerve is terminal. -/
noncomputable def isTerminal_rigN_zero {n : ℕ} (J : Fin n → ℕ) (hJ : ∀ t, J t = 0) (S : Finset (Fin n))
    (s : SimplexCategoryᵒᵖ) : IsTerminal ((rigN P J S).obj s) := by
  obtain rfl : J = fun _ => 0 := funext hJ
  exact isTerminal_tensor (P.isTerminal_OIS_zero s S)
    (IsTerminal.ofUniqueHom (fun Z => Pi.lift fun _ => (P.isTerminal_KI_zero).from Z)
      (fun Z f => Pi.hom_ext _ _ fun _ => (P.isTerminal_KI_zero).hom_ext _ _))

/-- The terminal simplicial complex scheme `Spec ℂ` in the domain. -/
noncomputable def termL : LFTSimp := ⟨termSimp, fun _ => inferInstanceAs (LocallyOfFiniteType (𝟙 specC))⟩

variable (E : LFTSimp ⥤ SSet.{v})

/-! ### The zero grade vector -/

lemma vec_eq_zv {X : FinPt} (a : MonoidGamma.Vec ℕ X) (h : ∀ t, vecI a t = 0) : a = zv X := by
  refine Subtype.ext (funext fun s => ?_)
  cases s using Fin.cases with
  | zero => exact a.2
  | succ t => exact h t

lemma vecI_zv (X : FinPt) (t : Fin X.n) : vecI (zv X) t = 0 := rfl

lemma zv_zero_eq (a : MonoidGamma.Vec ℕ (FinPt.of 0)) : a = zv _ := vec_eq_zv a fun t => Fin.elim0 t

/-! ### The Γ-space `𝒩` -/

/-- The Γ-space `𝒩 = H(ℕ)`, lifted to universe `v` as `H(ULift ℕ)`. -/
noncomputable abbrev natGammaU : GammaSpace.{v} := MonoidGamma.gammaSpace (ULift.{v} ℕ)

end EtGamma

end StableAdams.AlgebraicPermutativeCategories
