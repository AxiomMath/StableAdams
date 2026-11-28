module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.Juxtaposition
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegPreSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.DiskLegFusion
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.IteratedTensor.LabelTensorBlockSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The tensor of the positive pre-space and its `a`-law

For `p ∈ PreP M` and `p' ∈ PreP M'`:

* `compTens`: the juxtaposed composition, total dimension `(M + 1) + (M' + 1)`;
* `appCast`, `parTens`: the block-index identification `Fin (n' + n + 2) ≃ Fin ((n + 1) + (n' + 1))` (by value) and the
  juxtaposed cube parameter `blockU s s'` read through it;
* **`preTens`**: the tensor on the pre-space — block-sum frame `blockGL (u, u')`, juxtaposed string (`appStr`),
  juxtaposed cube parameter;
* `castXr_tXR`: grade transport of a realized tensor;
* **`aPre_tens`**: the leg `a` is strictly multiplicative, `a (p ⊗ p') = a p ⊗ a p'` for the actual realized tensor
  (`aStr_app`, `tXR_act`, `glPtMulEquiv_tGAn`).
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates unitInterval

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

variable {M M' : ℕ}

/-- The juxtaposed composition. -/
def compTens (c : CompP M) (c' : CompP M') : CompP (M + 1 + M') :=
  ⟨c'.1 + c.1 + 1, appE c.1 c.2.1 c'.2.1, (gradeN_app c.1 c.2.1 c'.2.1).trans (by rw [c.2.2, c'.2.2])⟩

/-- The block-index identification of a juxtaposition. -/
def appCast (n n' : ℕ) : Fin (n' + n + 1 + 1) ≃ Fin (n + 1 + (n' + 1)) := finCongr (by omega)

/-- The juxtaposed cube parameter. -/
def parTens {n n' : ℕ} (s : Par (n + 1)) (s' : Par (n' + 1)) : Par (n' + n + 1 + 1) :=
  fun j k => blockU s s' (appCast n n' j) (appCast n n' k)

/-- **The tensor on the positive pre-space.** -/
def preTens (p : PreP M) (p' : PreP M') : PreP (M + 1 + M') :=
  ⟨compTens p.1 p'.1, ((StableAdams.AlgebraicPermutativeCategories.blockGL (i := M + 1) (j := M' + 1) (p.2.1.1, p'.2.1.1), appStr p.1.1 p.1.2.1 p'.1.2.1 p.2.1.2 p'.2.1.2),
    parTens p.2.2 p'.2.2)⟩

/-- Grade transport of a realized tensor. -/
theorem castXr_tXR {k₁ k₂ k₃ : ℕ} (h₁ : k₁ = M) (h₂ : k₂ = M') (h₃ : k₃ = M + 1 + M') (x : dglBlock.Xr (k₃ + 1))
    (x₁ : dglBlock.Xr (k₁ + 1)) (x₂ : dglBlock.Xr (k₂ + 1)) (h : HEq x (dglBlock.tXR (k₁ + 1) (k₂ + 1) x₁ x₂)) :
    castXr h₃ x = dglBlock.tXR (M + 1) (M' + 1) (castXr h₁ x₁) (castXr h₂ x₂) := by
  subst h₁ h₂ h₃
  exact eq_of_heq h

theorem tGAn_glPt_symm (a b : ℕ) (g : GL (Fin (a + 1)) ℂ) (g' : GL (Fin (b + 1)) ℂ) :
    (tGAn ((glPtMulEquiv (a + 1)).symm g) ((glPtMulEquiv (b + 1)).symm g') : PDGL.GP (a + 1 + (b + 1))) =
      (glPtMulEquiv (a + 1 + b + 1)).symm (StableAdams.AlgebraicPermutativeCategories.blockGL (i := a + 1) (j := b + 1) (g, g')) := by
  apply (glPtMulEquiv (a + 1 + b + 1)).injective
  erw [glPtMulEquiv_tGAn, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- The multiplicativity step over plain grades. -/
theorem a_tens_core (a b : ℕ) (A : dglBlock.Xr (a + 1)) (B : dglBlock.Xr (b + 1)) (g : GL (Fin (a + 1)) ℂ)
    (g' : GL (Fin (b + 1)) ℂ) :
    dglBlock.tXR (a + 1) (b + 1) (dglBlock.actR (a + 1) A ((glPtMulEquiv (a + 1)).symm g⁻¹))
        (dglBlock.actR (b + 1) B ((glPtMulEquiv (b + 1)).symm g'⁻¹)) =
      dglBlock.actR (a + 1 + b + 1) (dglBlock.tXR (a + 1) (b + 1) A B)
        ((glPtMulEquiv (a + 1 + b + 1)).symm (StableAdams.AlgebraicPermutativeCategories.blockGL (i := a + 1) (j := b + 1) (g, g'))⁻¹) := by
  refine (BlockPres.tXR_act (B := dglBlock) (a + 1) (b + 1) A B _ _).trans ?_
  congr 1
  refine (tGAn_glPt_symm a b g⁻¹ g'⁻¹).trans ?_
  rw [← map_inv]
  rfl

/-- **The leg `a` is strictly multiplicative.** -/
theorem aPre_tens (p : PreP M) (p' : PreP M') :
    aPre (preTens p p') = dglBlock.tXR (M + 1) (M' + 1) (aPre p) (aPre p') := by
  rw [aPre_eq, aPre_eq, aPre_eq]
  have hA : castXr (preTens p p').1.2.2 (aStr (preTens p p').1.1 (preTens p p').1.2.1 (preTens p p').2.1.2) =
      dglBlock.tXR (M + 1) (M' + 1) (castXr p.1.2.2 (aStr p.1.1 p.1.2.1 p.2.1.2))
        (castXr p'.1.2.2 (aStr p'.1.1 p'.1.2.1 p'.2.1.2)) :=
    castXr_tXR p.1.2.2 p'.1.2.2 _ _ _ _ (aStr_app p.1.1 p.1.2.1 p'.1.2.1 p.2.1.2 p'.2.1.2)
  rw [hA]
  exact (a_tens_core M M' _ _ p.2.1.1 p'.2.1.1).symm

end StableAdams.ArithmeticFractureSquare.Coherent
