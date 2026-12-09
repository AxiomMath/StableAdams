module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Degree
public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.FreeSummand
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Picard
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.ProjectiveLine.Splitting
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `K⁰(ℂP¹) ≅ ℤ ⊕ ℤ·bott`

* `grass_cover`, `preconnectedSpace_grass12`, `rank_const`: `ℂP¹` is connected, so classes have constant rank;
* `zpow_val_of_sq`, **`of_hopf_zpow`**: `[Hᵏ] = 1 + k·bott` in `K⁰(ℂP¹)` for all `k : ℤ` (`bott² = 0`);
* **`of_mem_cp1`**, **`cp1Hom_surjective`**: `cp1Hom : ℤ × ℤ →+ KZeroS (ℂP¹)` is surjective, hence
  bijective (with `cp1Hom_injective`); **`reduced_eq_zsmul_bott`**: the reduced group `K̃⁰(S²)` is
  `ℤ·bott`.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1

open ProjectionFamilyClassifyingMap Hopf

/-! ### Connectedness -/

theorem grass_cover (P : Grass 1 2) : (∃ y, c0 y = P) ∨ ∃ y, c1 y = P := by
  by_cases h : (P.1 1 1).re ≤ (P.1 0 0).re
  · exact Or.inl ⟨_, c0_inv P (region0 P h).1 (region0 P h).2⟩
  · exact Or.inr ⟨_, c1_inv P (region1 P (le_of_not_ge h)).1 (region1 P (le_of_not_ge h)).2⟩

instance preconnectedSpace_grass12 : PreconnectedSpace (Grass 1 2) := by
  haveI : PreconnectedSpace Dk := Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hU : Set.range c0 ∪ Set.range c1 = Set.univ := by
    ext P
    simp only [Set.mem_union, Set.mem_range, Set.mem_univ, iff_true]
    exact grass_cover P
  refine ⟨?_⟩
  rw [← hU]
  exact IsPreconnected.union (c0 (wP 0)) ⟨_, rfl⟩ ⟨wN 0, (chart_circle 0).symm⟩
    (isPreconnected_range c0.continuous) (isPreconnected_range c1.continuous)

theorem rank_const (f : C(Grass 1 2, MS)) (x : Grass 1 2) : (f x).1 = (f cp1Pt).1 :=
  PreconnectedSpace.constant inferInstance (continuous_rankMS f)

/-! ### Powers of the Hopf class -/

theorem zpow_val_of_sq {R : Type*} [CommRing R] (w : Rˣ) (hw : ((w : R) - 1) ^ 2 = 0) (k : ℤ) :
    ((w ^ k : Rˣ) : R) = 1 + k • ((w : R) - 1) := by
  set b := (w : R) - 1 with hbdef
  have hb2 : b * b = 0 := by rw [← sq]; exact hw
  have hwv : (w : R) = 1 + b := by rw [hbdef]; ring
  have h1 : (w : R) * (1 - b) = 1 := by rw [hwv]; linear_combination (-1 : R) * hb2
  have hinv : ((w⁻¹ : Rˣ) : R) = 1 - b := by
    calc ((w⁻¹ : Rˣ) : R) = ((w⁻¹ : Rˣ) : R) * ((w : R) * (1 - b)) := by rw [h1, mul_one]
      _ = 1 - b := by rw [← mul_assoc, Units.inv_mul, one_mul]
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add_one, Units.val_mul, ih, hwv]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (n : R) * hb2
  | pred n ih =>
    rw [_root_.zpow_sub_one, Units.val_mul, ih, hinv]
    simp only [zsmul_eq_mul]
    push_cast
    linear_combination (n : R) * hb2

/-- `Algebra.GrothendieckAddGroup.of` as a monoid map. -/
def ofM : VectS (Grass 1 2) →* KZeroS (Grass 1 2) where
  toFun := Algebra.GrothendieckAddGroup.of
  map_one' := KRing.of_one
  map_mul' := KRing.of_mul

theorem bott_sq : (hK - 1) ^ 2 = 0 := by
  have := hK_relation
  linear_combination (-1 : KZeroS (Grass 1 2)) * this

/-- **`[Hᵏ] = 1 + k·bott`.** -/
theorem of_hopf_zpow (k : ℤ) :
    Algebra.GrothendieckAddGroup.of ((hopfUnit ^ k : (VectS (Grass 1 2))ˣ) : VectS (Grass 1 2)) = 1 + k • bott := by
  have e : Algebra.GrothendieckAddGroup.of ((hopfUnit ^ k : (VectS (Grass 1 2))ˣ) : VectS (Grass 1 2)) =
      ((Units.map ofM hopfUnit ^ k : (KZeroS (Grass 1 2))ˣ) : KZeroS (Grass 1 2)) := by
    rw [← map_zpow, Units.coe_map]
    rfl
  have hU : ((Units.map ofM hopfUnit : (KZeroS (Grass 1 2))ˣ) : KZeroS (Grass 1 2)) = hK := by
    rw [Units.coe_map]
    rfl
  have hs : ((Units.map ofM hopfUnit : (KZeroS (Grass 1 2))ˣ) - 1 : KZeroS (Grass 1 2)) ^ 2 = 0 := by
    rw [hU]; exact bott_sq
  rw [e, zpow_val_of_sq _ hs, hU]
  rfl

/-! ### Generation -/

/-- **Every class of `K⁰(ℂP¹)` from a bundle is `a + b·bott`.** -/
theorem of_mem_cp1 (v : VectS (Grass 1 2)) : ∃ p : ℤ × ℤ, cp1Hom p = Algebra.GrothendieckAddGroup.of v := by
  induction v using Quotient.inductionOn with | h f => ?_
  set n := (f cp1Pt).1
  have hg : ∀ x, ((sumS f lineS) x).1 = n + 1 := fun x => by
    change (f x).1 + 1 = n + 1
    rw [rank_const f x]
  obtain ⟨k, hk⟩ := vectS_eq_hopf_zpow (by omega) hg
  have e1 : (⟦sumS f lineS⟧ : VectS (Grass 1 2)) = ⟦f⟧ + 1 := rfl
  rw [e1, Nat.add_sub_cancel] at hk
  have h2 := congrArg (Algebra.GrothendieckAddGroup.of (M := VectS (Grass 1 2))) hk
  rw [map_add, map_add, of_hopf_zpow, ← nsmul_one, map_nsmul] at h2
  change _ + (1 : KZeroS (Grass 1 2)) = n • (1 : KZeroS (Grass 1 2)) + (1 + k • bott) at h2
  refine ⟨((n : ℤ), k), ?_⟩
  rw [cp1Hom_apply, natCast_zsmul]
  linear_combination (exp := 1) -h2

theorem cp1Hom_surjective : Surjective cp1Hom := by
  intro y
  obtain ⟨a, b, rfl⟩ := KRing.exists_sub y
  obtain ⟨p, hp⟩ := of_mem_cp1 a
  obtain ⟨q, hq⟩ := of_mem_cp1 b
  exact ⟨p - q, by rw [map_sub, hp, hq]⟩

/-- **`K̃⁰(S²) = ℤ·bott`.** -/
theorem reduced_eq_zsmul_bott (y : KZeroS (Grass 1 2)) (hy : rankKS y cp1Pt = 0) : ∃ b : ℤ, y = b • bott := by
  obtain ⟨⟨a, b⟩, rfl⟩ := cp1Hom_surjective y
  refine ⟨b, ?_⟩
  have hr := hy
  rw [cp1Hom_apply] at hr
  simp only [map_add, map_zsmul, rankKS_bott, Pi.add_apply, Pi.smul_apply, rankKS_one_pt, Pi.zero_apply,
    smul_zero, add_zero, smul_eq_mul, mul_one] at hr
  rw [cp1Hom_apply, hr, zero_smul, zero_add]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.CP1
