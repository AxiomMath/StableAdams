module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CharacterMonomials
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rational pullback by powers on the selected circle and torus bars

This computes the torus character action for the Adams identification
in Kitchloo, Remark 24.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ConnectiveComplexKTheory

/-- The bar map induced by the continuous circle power homomorphism. -/
def circleBarPower (q : ℕ) : SB ⟶ SB :=
  singBarMap (powMonoidHom q) (continuous_pow q)

private theorem circleBarPower_succ (q : ℕ) :
    lift (circleBarPower q) (𝟙 SB) ≫ multSB = circleBarPower (q + 1) := by
  rw [circleBarPower, ← singBarMap_id, lift_singBarMap_eq, multSB,
    Category.assoc, IsIso.hom_inv_id_assoc, ← singBarMap_comp]
  apply singBarMap_congr
  apply MonoidHom.ext
  intro z
  change z ^ q * z = z ^ (q + 1)
  exact (pow_succ z q).symm

/-- The circle power pulls back the normalized rational generator by the power. -/
theorem HQmap_circleBarPower_xSB (q : ℕ) :
    HQmap (circleBarPower q) 2 xSB = (q : ℚ) • xSB := by
  induction q with
  | zero =>
    rw [show circleBarPower 0 = cstSB from singBarMap_congr (by ext; simp) _ _]
    simp [HQmap_cstSB]
  | succ q ih =>
    rw [← circleBarPower_succ, HQmap_comp, ConcreteCategory.comp_apply, HQmap_multSB_xSB,
      map_add]
    simp only [ASB, BSB, ← ConcreteCategory.comp_apply, ← HQmap_comp, lift_fst, lift_snd]
    rw [ih, HQmap_id]
    change (q : ℚ) • xSB + xSB = ((q + 1 : ℕ) : ℚ) • xSB
    rw [Nat.cast_succ, add_smul, one_smul]

/-- The bar of the coordinatewise power on the compact torus. -/
def torusBarPower (n q : ℕ) : BT n ⟶ BT n :=
  singBarMap (powMonoidHom q) (continuous_pow q)

/-- The torus power pulls back each degree-two character class by the same power. -/
theorem HQmap_torusBarPower_yT (n q : ℕ) (i : Fin n) :
    HQmap (torusBarPower n q) 2 (yT n i) = (q : ℚ) • yT n i := by
  have h : torusBarPower n q ≫ singBarMap (chiT n i) (continuous_apply i) =
      singBarMap (chiT n i) (continuous_apply i) ≫ circleBarPower q := by
    rw [torusBarPower, circleBarPower, ← singBarMap_comp, ← singBarMap_comp]
    apply singBarMap_congr
    ext x
    rfl
  rw [yT, ← ConcreteCategory.comp_apply, ← HQmap_comp, h, HQmap_comp,
    ConcreteCategory.comp_apply, HQmap_circleBarPower_xSB, map_smul]

end StableAdams.ConnectiveComplexKTheory
