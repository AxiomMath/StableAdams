module

public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.TwistedEquivariantSmashPower
public import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.GL1Power
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.AdamsConjecture.AdamsOperation.SphereScheme.TorusEquivariant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The integral Adams map is twisted-equivariant for `SAct`; its smash powers on the wreath action

* `glPow_str`: `glPow k` is a map over `Spec ℤ`;
* **`psi_isEquivTw`**: `psiHom k` is `IsEquivTw` for `SAct` along `glPow k` (`psi_actFull`
  and `actFull_inr`);
* **`psi_powAct`**: hence (`IsEquivTw.powAct`) on every point `c`,
  `(c · (σ, γ)) (ψ^k)^{∧(m+1)} = (c (ψ^k)^{∧(m+1)}) · (σ, γ ≫ glPow k)` for the wreath action `SAct.powAct`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.SplitSimplicial
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

lemma glPow_str (k : ℕ) : (glPow k).left ≫ glStr ZB 1 = glStr ZB 1 := Over.w (glPow k)

variable (k : ℕ) (hk : 0 < k)

/-- **The integral Adams map of `𝕊` is twisted-equivariant for `SAct` along `glPow k`.** -/
theorem psi_isEquivTw : IsEquivTw (SAct ZB) (SAct ZB) (psiHom k hk) (glPow k).left (glPow_str k) := by
  intro s T x g h
  have e1 : (SAct ZB).actPt x g h ≫ coprod.inr =
      pullback.lift (x ≫ coprod.inr) g (by rw [Category.assoc, inr_splitStr, h]) ≫
        actFull (glStr ZB 1) s ((SAct ZB).a s) := by
    rw [actFull_inr]
    rfl
  have e2 := congrArg (pullback.lift (x ≫ coprod.inr) g (by rw [Category.assoc, inr_splitStr, h]) ≫ ·)
    (psi_actFull k hk s)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ((psiHom k hk).app s).hom) e1).trans
    ((Category.assoc _ _ _).trans (e2.trans ?_)))
  have e3 : pullback.lift (x ≫ coprod.inr) g (toZB_eq _ _) ≫
      pullback.map (strS s) (glStr ZB 1) (strS s) (glStr ZB 1) (psiS k hk s) (glPow k).left (𝟙 ZB)
        (toZB_eq _ _) (toZB_eq _ _) =
      pullback.lift (x ≫ coprod.inr ≫ psiS k hk s) (g ≫ (glPow k).left) (toZB_eq _ _) := by
    apply pullback.hom_ext
    · exact (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ psiS k hk s) (pullback.lift_fst _ _ _)).trans
          ((Category.assoc _ _ _).trans (pullback.lift_fst _ _ _).symm))))
    · exact (Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (glPow k).left) (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd _ _ _).symm)))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ actFull (glStr ZB 1) s ((SAct ZB).a s)) e3)

variable {m : ℕ} {s : SimplexCategory} {T : Scheme.{0}}

/-- **The smash powers of the integral Adams map are twisted-equivariant for the wreath action.** -/
theorem psi_powAct (σ : Equiv.Perm (Fin (m + 1))) {Γ : Tuple (glStr ZB 1) m}
    (c : T ⟶ ZB ⨿ ((sphereSplitS ZB).smashPow m).obj' s) (t : T ⟶ Γ.Γ)
    (h : c ≫ splitStr (((sphereSplitS ZB).smashPow m).p s) = t ≫ Γ.pΓ) :
    pullback.lift c t h ≫ (SAct ZB).powAct s σ Γ ≫ ((smashPowHom (psiHom k hk) m).app s).hom =
      pullback.lift (c ≫ ((smashPowHom (psiHom k hk) m).app s).hom) t
        (by rw [Category.assoc, SplitHom.comm, h]) ≫ (SAct ZB).powAct s σ (tupTw Γ (glPow_str k)) :=
  (psi_isEquivTw k hk).powAct σ c t h

end StableAdams.ArithmeticFractureSquare.PointNerve
