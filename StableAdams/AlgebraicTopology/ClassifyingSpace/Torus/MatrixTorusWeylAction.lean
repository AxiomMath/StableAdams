module

public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.CharacterMonomials
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.MatrixTorusHomology
public import StableAdams.Topology.Algebra.UnitaryGroup.WeylInvariants
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational cohomology of the compact torus bar and the Weyl action

For a finite index type `ι` (possibly empty), let `x_U ∈ H²(B_sing U(1); ℚ)` be the circle generator
and `z_i = (B χ_i)^* x_U ∈ H²(B_sing T_ι^c; ℚ)` its pull-back along the coordinate character
`torusChar i : T_ι^c → U(1)`. The ordered cup monomials in the `z_i` form a basis of
`H^{2k}(B_sing T_ι^c; ℚ)`, odd cohomology vanishes, and the Weyl group acts by permuting the
generators: conjugation by the permutation unitary of `σ` pulls `z_i` back to `z_{σ⁻¹ i}`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex Opposite Finset
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

/-- Pull-back along an isomorphism of simplicial sets, as a linear equivalence. -/
def HQmapLinearEquiv {K L : SSet.{0}} (e : K ≅ L) (n : ℕ) : HQ L n ≃ₗ[ℚ] HQ K n :=
  LinearEquiv.ofLinearMap (HQmap e.hom n).hom (HQmap e.inv n).hom
    (by
      ext α
      change (HQmap e.inv n ≫ HQmap e.hom n) α = α
      rw [← HQmap_comp, e.hom_inv_id, HQmap_id]; rfl)
    (by
      ext α
      change (HQmap e.hom n ≫ HQmap e.inv n) α = α
      rw [← HQmap_comp, e.inv_hom_id, HQmap_id]; rfl)

/-- The generator `x_U ∈ H²(B_sing U(1); ℚ)`. -/
def xU : HQ (singBar (unitary ℂ)) 2 :=
  HQmap (singBarMap unitaryCircleEquiv.toMonoidHom continuous_unitaryCircleEquiv) 2 xSB

variable (ι : Type) [Fintype ι] [DecidableEq ι]

/-- The character classes `z_i = (B χ_i)^* x_U`. -/
def zU (i : ι) : HQ (singBar (torusU ι)) 2 :=
  HQmap (singBarMap (torusChar i) (continuous_torusChar i)) 2 xU

/-- The bar isomorphism `B T_ι^c ≅ B T^{card ι}`. -/
def torusUBarIso : singBar (torusU ι) ≅ BT (Fintype.card ι) :=
  singBarIsoOfMulEquiv (torusUCircleEquiv ι) (continuous_torusUCircleEquiv ι)
    (continuous_torusUCircleEquiv_symm ι)

/-- The circle character classes pull back to the torus character classes. -/
theorem HQmap_torusUBarIso_yT (j : Fin (Fintype.card ι)) :
    HQmap (torusUBarIso ι).hom 2 (yT _ j) = zU ι ((Fintype.equivFin ι).symm j) := by
  rw [yT, zU, xU, ← ConcreteCategory.comp_apply, ← HQmap_comp, ← ConcreteCategory.comp_apply,
    ← HQmap_comp]
  congr 2

/-- **Odd rational cohomology of the compact torus bar vanishes.** -/
theorem HQ_torusU_odd_eq_zero (k : ℕ) (α : HQ (singBar (torusU ι)) (2 * k + 1)) : α = 0 :=
  (HQmapLinearEquiv (torusUBarIso ι) (2 * k + 1)).symm.injective (by
    rw [map_zero]; exact HQ_BT_odd_eq_zero _ k _)

/-! ### The Weyl action -/

/-- Conjugation by the permutation unitary of `σ` on the compact torus. -/
def weylConj (σ : Equiv.Perm ι) : torusU ι →* torusU ι := ((uLift ι).conjAction σ).toMonoidHom

theorem continuous_weylConj (σ : Equiv.Perm ι) : Continuous (weylConj ι σ) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

/-- **The Weyl group permutes the character generators**: `(B c_σ)^* z_i = z_{σ⁻¹ i}`. -/
theorem HQmap_weylConj_zU (σ : Equiv.Perm ι) (i : ι) :
    HQmap (singBarMap (weylConj ι σ) (continuous_weylConj ι σ)) 2 (zU ι i) = zU ι (σ⁻¹ i) := by
  have e : singBarMap (weylConj ι σ) (continuous_weylConj ι σ) ≫
      singBarMap (torusChar i) (continuous_torusChar i) =
      singBarMap (torusChar (σ⁻¹ i)) (continuous_torusChar _) := by
    refine (singBarMap_comp (weylConj ι σ) (continuous_weylConj ι σ) (torusChar i)
      (continuous_torusChar i)).symm.trans (singBarMap_congr ?_ _ _)
    ext t
    exact congrArg (fun u : unitary ℂ => (u : ℂ)) (torusChar_conjAction σ t i)
  rw [zU, zU, ← ConcreteCategory.comp_apply, ← HQmap_comp, e]

end StableAdams.ConnectiveComplexKTheory
