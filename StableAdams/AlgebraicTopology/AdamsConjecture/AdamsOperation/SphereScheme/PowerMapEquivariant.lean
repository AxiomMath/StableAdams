module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.GL1Power
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Equivariance of the power maps of `𝔸¹` and `U₁ = 𝔾_m` for the `GL₁`-actions, as scheme maps

* **`actA_pow`**: the action `actA : 𝔸¹ ×_ℤ GL₁ ⟶ 𝔸¹` satisfies `actA ≫ x^k = (x^k × g^k) ≫ actA`;
* **`actU_pow`**: the action `actU : U₁ ×_ℤ GL₁ ⟶ U₁` satisfies `actU ≫ powU k = (powU k × glPow k) ≫ actU`.

These are the action compatibilities of the integral Adams operation on the cone factors of `𝕊`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

/-- **The `GL₁`-action on `𝔸¹` is equivariant for the `k`-th powers** (scheme maps). -/
theorem actA_pow (k : ℕ) :
    actA ZB 1 ≫ powA k =
      pullback.map (pA ZB 1) (glStr ZB 1) (pA ZB 1) (glStr ZB 1) (powA k) (glPow k).left (𝟙 ZB)
        (toZB_eq _ _) (toZB_eq _ _) ≫ actA ZB 1 := by
  have h := congrArg CommaMorphism.left
    (glAct_pow k (fst (AffOver ZB 1) (GLn ZB 1)) (snd (AffOver ZB 1) (GLn ZB 1)))
  rw [lift_fst_snd, Category.id_comp] at h
  refine h.trans ?_
  change (lift (fst (AffOver ZB 1) (GLn ZB 1) ≫ powAO k) (snd (AffOver ZB 1) (GLn ZB 1) ≫ glPow k)).left ≫
    glAct.left = _
  congr 1

/-- **The `GL₁`-action on `U₁` is equivariant for the `k`-th powers.** -/
theorem actU_pow (k : ℕ) (hk : 0 < k) :
    actU ZB 1 ≫ powU k hk =
      pullback.map (pU ZB 1) (glStr ZB 1) (pU ZB 1) (glStr ZB 1) (powU k hk) (glPow k).left (𝟙 ZB)
        (toZB_eq _ _) (toZB_eq _ _) ≫ actU ZB 1 := by
  apply U_ext
  have e1 : (actU ZB 1 ≫ powU k hk) ≫ (puncturedOpens ZB 1).ι =
      pullback.map (pU ZB 1) (glStr ZB 1) (pA ZB 1) (glStr ZB 1) (puncturedOpens ZB 1).ι (𝟙 _) (𝟙 ZB)
        (toZB_eq _ _) (toZB_eq _ _) ≫ actA ZB 1 ≫ powA k := by
    rw [Category.assoc, powU_ι]
    exact actU_ι_assoc (powA k)
  have e2 : (pullback.map (pU ZB 1) (glStr ZB 1) (pU ZB 1) (glStr ZB 1) (powU k hk) (glPow k).left (𝟙 ZB)
        (toZB_eq _ _) (toZB_eq _ _) ≫ actU ZB 1) ≫ (puncturedOpens ZB 1).ι =
      pullback.map (pU ZB 1) (glStr ZB 1) (pU ZB 1) (glStr ZB 1) (powU k hk) (glPow k).left (𝟙 ZB)
        (toZB_eq _ _) (toZB_eq _ _) ≫
        pullback.map (pU ZB 1) (glStr ZB 1) (pA ZB 1) (glStr ZB 1) (puncturedOpens ZB 1).ι (𝟙 _) (𝟙 ZB)
          (toZB_eq _ _) (toZB_eq _ _) ≫ actA ZB 1 := by
    rw [Category.assoc]
    exact congrArg (_ ≫ ·) (actU_ι (B := ZB) (n := 1))
  rw [e1, e2, actA_pow, ← Category.assoc, ← Category.assoc]
  congr 1
  apply pullback.hom_ext
  · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, powU_ι]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

end StableAdams.ArithmeticFractureSquare.PointNerve
