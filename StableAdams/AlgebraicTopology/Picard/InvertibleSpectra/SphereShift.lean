module

public import StableAdams.AlgebraicTopology.Picard.InvertibleSpectra.SphereHomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The explicit sphere-family shift in `H`

For `M : H` (the monoidal stable homotopy category) and every `q : ℤ`, the actual shift

`shiftE M q i : π_i(M ⊗ S q) ≃+ π_{i-q}(M ⊗ S 0)`

is built from the shift isomorphisms `θ q : S (q + 1) ≅ L ⊗ S q`, the braiding and the actual suspension
`σ` (`stepE'`), by recursion over the positive and over the negative integers. Unlike the existence statement
`shift_nonempty`, it is an explicit equivalence. The inverse of the suspension isomorphism `σE` is
natural (`σE_natural`).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.MonoidalStableHomotopyCategory StableAdams.SectionedFibrationClassification.CWedge StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho

/-! ### Naturality of the elementary pieces -/

theorem pE_apply (i : ℤ) {Y Y' : Ho.H} (e : Y ≅ Y') (x : piH i Y) : pE i e x = pmap i e.hom x := rfl

theorem σE_apply (i : ℤ) (X : Ho.H) (x : piH i X) : σE i X x = σ i x := rfl

theorem σE_natural (i : ℤ) {X X' : Ho.H} (f : X ⟶ X') (z : piH (i + 1) (hoD.L ⊗ X)) :
    (σE i X').symm (pmap (i + 1) (hoD.L ◁ f) z) = pmap i f ((σE i X).symm z) := by
  rw [AddEquiv.symm_apply_eq, σE_apply, ← σ_natural, ← σE_apply, AddEquiv.apply_symm_apply]

/-- The one-step isomorphism `M ⊗ S (q + 1) ≅ L ⊗ (M ⊗ S q)`. -/
def stepIso (q : ℤ) (M : Ho.H) : M ⊗ hoD.S (q + 1) ≅ hoD.L ⊗ (M ⊗ hoD.S q) :=
  whiskerLeftIso M (hoD.θ q) ≪≫ (α_ M hoD.L (hoD.S q)).symm ≪≫ whiskerRightIso (β_ M hoD.L) (hoD.S q) ≪≫
    α_ hoD.L M (hoD.S q)

/-- **One sphere step**, `π_{i+1}(M ⊗ S (q + 1)) ≃+ π_i(M ⊗ S q)`. -/
def stepE' (i q : ℤ) (M : Ho.H) : piH (i + 1) (M ⊗ hoD.S (q + 1)) ≃+ piH i (M ⊗ hoD.S q) :=
  (pE (i + 1) (stepIso q M)).trans (σE i (M ⊗ hoD.S q)).symm

/-- Change of sphere index along an equality. -/
def idxE (i : ℤ) (M : Ho.H) {a b : ℤ} (h : a = b) : piH i (M ⊗ hoD.S a) ≃+ piH i (M ⊗ hoD.S b) :=
  pE i (whiskerLeftIso M (eqToIso (congrArg hoD.S h)))

/-! ### The recursions -/

/-- The positive shift, `π_i(M ⊗ S n) ≃+ π_{i-n}(M ⊗ S 0)`. -/
def shPos (M : Ho.H) : (n : ℕ) → (i : ℤ) → piH i (M ⊗ hoD.S n) ≃+ piH (i - n) (M ⊗ hoD.S 0)
  | 0, i => degE (by simp) _
  | n + 1, i =>
    (idxE i M (by push_cast; rfl : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1)).trans
      ((degE (by omega : i = i - 1 + 1) _).trans ((stepE' (i - 1) n M).trans
        ((shPos M n (i - 1)).trans (degE (by push_cast; omega) _))))

/-- The negative shift, `π_i(M ⊗ S (-(n+1))) ≃+ π_{i+(n+1)}(M ⊗ S 0)`. -/
def shNeg (M : Ho.H) : (n : ℕ) → (i : ℤ) → piH i (M ⊗ hoD.S (Int.negSucc n)) ≃+ piH (i + (n + 1)) (M ⊗ hoD.S 0)
  | 0, i =>
    ((stepE' i (Int.negSucc 0) M).symm.trans (idxE (i + 1) M (by decide))).trans (degE (by push_cast; omega) _)
  | n + 1, i =>
    (((stepE' i (Int.negSucc (n + 1)) M).symm.trans (idxE (i + 1) M (by omega))).trans
      (shNeg M n (i + 1))).trans (degE (by push_cast; omega) _)

/-- **The explicit sphere-family shift**, every `q : ℤ`: `π_i(M ⊗ S q) ≃+ π_{i-q}(M ⊗ S 0)`. -/
def shiftE (M : Ho.H) : (q : ℤ) → (i : ℤ) → piH i (M ⊗ hoD.S q) ≃+ piH (i - q) (M ⊗ hoD.S 0)
  | Int.ofNat n, i => (shPos M n i).trans (degE (by simp) _)
  | Int.negSucc n, i => (shNeg M n i).trans (degE (by rw [Int.negSucc_eq]; omega) _)

theorem shiftE_ofNat (M : Ho.H) (n : ℕ) (i : ℤ) (x : piH i (M ⊗ hoD.S (n : ℤ))) :
    shiftE M (n : ℤ) i x = degE (by simp) _ (shPos M n i x) := rfl

theorem shiftE_negSucc (M : Ho.H) (n : ℕ) (i : ℤ) (x : piH i (M ⊗ hoD.S (Int.negSucc n))) :
    shiftE M (Int.negSucc n) i x = degE (by rw [Int.negSucc_eq]; omega) _ (shNeg M n i x) := rfl

end StableAdams.PLocalPicardGroup.InvertibleSpectra
