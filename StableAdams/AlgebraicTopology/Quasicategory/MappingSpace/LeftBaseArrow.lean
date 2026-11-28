module

public import StableAdams.AlgebraicTopology.Quasicategory.Core.Basic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Base-tag components of left mapping objects over a nerve

For a left fibration `p : E → N B` and vertices `x, z` of `E`, postcomposition with `p` followed by
the base-arrow label gives a map `M^L_E(x, z) → Hom_B(px, pz)` to a constant simplicial set; its strict
fibers `M^L_E(x, z)_α` are Kan (they lift all left horns: a filler in `M^L_E(x, z)` keeps the label of
any of its faces). For `x, z ∈ E_b` the identity component is `M^L_{E_b}(x, z)`.
-/

open CategoryTheory Limits Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace NLMap

open SSet Core

/-- **Postcomposition on left mapping objects.** -/
def lmapMap {X Y : SSet.{u}} (φ : X ⟶ Y) (x z : X _⦋0⦌) : LMap x z ⟶ LMap (φ.app _ x) (φ.app _ z) where
  app U := ↾fun σ => ⟨φ.app _ σ.1, by rw [← NatTrans.naturality_apply, σ.2.1],
    by rw [← NatTrans.naturality_apply, σ.2.2, NatTrans.naturality_apply]⟩
  naturality U V θ := by
    ext σ
    apply Subtype.ext
    exact NatTrans.naturality_apply φ (ext0 θ.unop).op σ.1

lemma lmapMap_val {X Y : SSet.{u}} (φ : X ⟶ Y) (x z : X _⦋0⦌) {U : SimplexCategoryᵒᵖ} (σ : (LMap x z).obj U) :
    ((lmapMap φ x z).app U σ).1 = φ.app _ σ.1 := rfl

variable {B : Type u} [SmallCategory B] {E : SSet.{u}} (p : E ⟶ nerve B) (x z : E _⦋0⦌)

lemma app_eq_map {Y : SSet.{u}} {m : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Y) {V : SimplexCategoryᵒᵖ}
    (τ : (Δ[m] : SSet.{u}).obj V) : g.app V τ = Y.map (stdSimplex.objEquiv τ).op (SSet.yonedaEquiv g) := by
  conv_lhs => rw [← SSet.yonedaEquiv.symm_apply_apply g, ← stdSimplex.objEquiv.symm_apply_apply τ]
  exact SSet.yonedaEquiv_symm_app_objEquiv_symm _ _

/-! ### The identity component -/

variable {x z} (hz : p.app _ z = p.app _ x)

end NLMap

end StableAdams.SectionedFibrationClassification
