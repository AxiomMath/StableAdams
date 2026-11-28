/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ClosedBaseChange
public import StableAdams.Topology.Sheaves.DirectImage.BaseChangeVanishing
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.Topology.Sheaves.ExtensionByZero.ClopenExtension
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.ExtensionByZeroLift
import StableAdams.Topology.Sheaves.Cohomology.PullbackHomeomorph
import StableAdams.Topology.Sheaves.Cohomology.GlobalClassPullbackComp
import StableAdams.AlgebraicGeometry.Analytification.ZeroLocusQuotient
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Classes on idempotent pieces of affine point spaces

* **`isClopen_idemPiece`**: for an idempotent `ε` of a `ℂ`-algebra `T`, the points `{χ | χ (1 - ε) = 0}` of
  `AffPt T` form a clopen set.
* **`exists_ext_idemPiece`**: every class on `AffPt (T ⧸ (1 - ε))` with coefficients pulled back from `H` on
  `AffPt T` comes from a global class `x`, and the class dies along any `h` for which `x` dies along `h` followed
  by the inclusion (`zeroHomeo`, `exists_ext_of_clopen`).
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Abelian StableAdams.AlgebraicPermutativeCategories StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable (T : Type) [CommRing T] [Algebra ℂ T] {ε : T} (hε : IsIdempotentElem ε)

include hε in
/-- **The points of an idempotent piece form a clopen set.** -/
theorem isClopen_idemPiece : IsClopen {χ : AffPt T | χ (1 - ε) = 0} := by
  have h01 : ∀ χ : AffPt T, χ ε = 0 ∨ χ ε = 1 := fun χ => by
    have : χ ε * χ ε = χ ε := by rw [← map_mul, hε.eq]
    rcases mul_eq_zero.mp (by linear_combination this : χ ε * (χ ε - 1) = 0) with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  have hset : {χ : AffPt T | χ (1 - ε) = 0} = {χ : AffPt T | χ ε ≠ 0} := by
    ext χ
    simp only [Set.mem_ofPred_eq, map_sub, map_one]
    rcases h01 χ with h | h <;> simp [h]
  have hc : Continuous fun χ : AffPt T => χ (1 - ε) := AffPt.continuous_apply _
  refine ⟨isClosed_eq hc continuous_const, ?_⟩
  rw [hset]
  exact isOpen_ne_fun (AffPt.continuous_apply _) continuous_const

include hε in
/-- **Classes on an idempotent piece come from global classes, with kills transferred back.** For a class `y` on
`AffPt(T ⧸ (1 - ε))` with coefficients pulled back from `H` on `AffPt T`, there is a global class `x` such that `y`
dies along every `h` for which `x` dies along `h` followed by the inclusion. -/
theorem exists_ext_idemPiece (H : OSh (TopCat.of (AffPt T))) {n : ℕ}
    (y : Ext.{0} (topFree (TopCat.of (AffPt (T ⧸ Ideal.span {1 - ε}))))
      ((oPull (ptHom (Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - ε})))).obj H) n) :
    ∃ x : Ext.{0} (topFree (TopCat.of (AffPt T))) H n, ∀ {Y' : TopCat.{0}}
      (h : Y' ⟶ TopCat.of (AffPt (T ⧸ Ideal.span {1 - ε}))),
      pullTop (h ≫ ptHom (Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - ε}))) x = 0 → pullTop h y = 0 := by
  let U : Set (TopCat.of (AffPt T)) := {χ : AffPt T | χ (1 - ε) = 0}
  have hU : IsClopen U := isClopen_idemPiece T hε
  let E : TopCat.of (AffPt (T ⧸ Ideal.span {1 - ε})) ≅ TopCat.of U :=
    TopCat.isoOfHomeo (zeroHomeo T (1 - ε))
  let ι := ptHom (Ideal.Quotient.mkₐ ℂ (Ideal.span {1 - ε}))
  have hι : E.hom ≫ zIncl (Bs := TopCat.of (AffPt T)) U = ι := by
    ext χ
    rfl
  have hinv : E.inv ≫ ι = zIncl (Bs := TopCat.of (AffPt T)) U := by
    rw [← hι, ← Category.assoc, E.inv_hom_id, Category.id_comp]
  let κ : (oPull E.inv).obj ((oPull ι).obj H) ≅ (oPull (zIncl (Bs := TopCat.of (AffPt T)) U)).obj H :=
    ((pullCompIso E.inv ι).app H).symm ≪≫ eqToIso (by rw [hinv])
  obtain ⟨x, hx⟩ := exists_ext_of_clopen U hU H ((pullTop E.inv y).comp (Ext.mk₀ κ.hom) (add_zero n))
  refine ⟨x, fun {Y'} h hk => ?_⟩
  have h1 : pullTop (h ≫ E.hom) (pullTop (zIncl (Bs := TopCat.of (AffPt T)) U) x) = 0 := by
    rw [pullTop_comp_eq_zero_iff, Category.assoc, hι]
    exact hk
  rw [hx, pullTop_comp_mk₀] at h1
  have h2 := eq_zero_of_comp_mk₀_iso' ((oPull (h ≫ E.hom)).mapIso κ) _ h1
  rw [pullTop_comp_eq_zero_iff, Category.assoc, E.hom_inv_id, Category.comp_id] at h2
  exact h2

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
