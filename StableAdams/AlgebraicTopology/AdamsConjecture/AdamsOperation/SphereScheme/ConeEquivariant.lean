module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.GL1Power
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.PowerMapEquivariant
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Adams map `ψ^k` is equivariant for the cone action of `𝕊`

The action of `GL₁` on the cone `𝕊 = C(U₁ → Spec ℤ)` (`coneAct` with `actU` on the `U₁`-summands and the trivial
action on the vertex, the action underlying `SAct`) satisfies, in every degree `s`,

**`psi_coneAct`**: `coneAct ≫ ψ^k_s = (ψ^k_s × glPow k) ≫ coneAct`,

where `ψ^k_s = coneHomApp (powU k) (𝟙)` is `psiHom`. The proof checks the three kinds of points with
`coneAct_pb_ext`, `coneAct_base`, `coneAct_V`, `coneAct_U` and `actU_pow`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (k : ℕ) (hk : 0 < k) (s : SimplexCategory)

/-- The structure map of `𝕊_s`. -/
abbrev strS : coneObj ZB (AffU ZB 1) ZB s ⟶ ZB := coneStrApp (pU ZB 1) (𝟙 ZB) s

/-- The degree-`s` cone action underlying `SAct`. -/
abbrev actS : pullback (strS s) (glStr ZB 1) ⟶ coneObj ZB (AffU ZB 1) ZB s :=
  coneAct (pU ZB 1) (𝟙 ZB) (glStr ZB 1) (actU ZB 1) (triv1 ZB) s

/-- The degree-`s` integral Adams map of `𝕊`. -/
abbrev psiS : coneObj ZB (AffU ZB 1) ZB s ⟶ coneObj ZB (AffU ZB 1) ZB s := coneHomApp (powU k hk) (𝟙 ZB) s

lemma psiS_str : psiS k hk s ≫ strS s = strS s :=
  coneHomApp_coneStrApp _ _ (toZB_eq _ _) (Category.id_comp _) s

/-- **`ψ^k` is equivariant for the cone action of `𝕊`**: `(x · g)^k = x^k · g^k`. -/
theorem psi_coneAct :
    actS s ≫ psiS k hk s =
      pullback.map (strS s) (glStr ZB 1) (strS s) (glStr ZB 1) (psiS k hk s) (glPow k).left (𝟙 ZB)
        (by rw [Category.comp_id, psiS_str]) (toZB_eq _ _) ≫ actS s := by
  apply coneAct_pb_ext (pU ZB 1) (𝟙 ZB) (glStr ZB 1)
  · intro T b g h
    rw [coneAct_base_assoc _ _ _ _ _ s b g h, lift_pbMap_assoc]
    have e : (b ≫ coprod.inl) ≫ psiS k hk s = b ≫ coprod.inl := by
      simp only [psiS, coneHomApp, Category.assoc, coprod.inl_desc]
    rw [liftEq e rfl, coneAct_base _ _ _ _ _ _ _ _ (toZB_eq _ _)]
    simp only [psiS, coneHomApp, coprod.inl_desc]
  · intro T x g h
    rw [coneAct_V_assoc _ _ _ _ _ s x g h, lift_pbMap_assoc]
    have e : (x ≫ coprod.inl ≫ coprod.inr) ≫ psiS k hk s = (x ≫ 𝟙 ZB) ≫ coprod.inl ≫ coprod.inr := by
      simp only [psiS, coneHomApp, Category.assoc, coprod.inr_desc, coprod.inl_desc, Category.id_comp,
        Category.comp_id]
    rw [liftEq e rfl, coneAct_V _ _ _ _ _ _ _ _ (toZB_eq _ _)]
    simp only [psiS, coneHomApp, Category.assoc, coprod.inr_desc, coprod.inl_desc, Category.id_comp,
      pullback.lift_fst_assoc, triv1]
  · intro T a x g h
    rw [coneAct_U_assoc _ _ _ _ _ s a x g h, lift_pbMap_assoc]
    have e : (x ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) a ≫ coprod.inr ≫ coprod.inr) ≫ psiS k hk s =
        (x ≫ powU k hk) ≫ Sigma.ι (fun _ : StableAdams.AlgebraicPermutativeCategories.Mixed s => AffU ZB 1) a ≫ coprod.inr ≫ coprod.inr := by
      simp only [psiS, coneHomApp, Category.assoc, coprod.inr_desc, Sigma.ι_desc]
    rw [liftEq e rfl, coneAct_U _ _ _ _ _ _ _ _ _ (toZB_eq _ _)]
    have e2 : pullback.lift x g h ≫ actU ZB 1 ≫ powU k hk =
        pullback.lift (x ≫ powU k hk) (g ≫ (glPow k).left) (toZB_eq _ _) ≫ actU ZB 1 := by
      rw [actU_pow, lift_pbMap_assoc]
    simp only [psiS, coneHomApp, coprod.inr_desc, Sigma.ι_desc]
    rw [← Category.assoc (actU ZB 1), ← Category.assoc (pullback.lift x g h), e2, Category.assoc]

end StableAdams.ArithmeticFractureSquare.PointNerve
