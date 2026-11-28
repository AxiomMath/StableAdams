module

public import StableAdams.Topology.Homotopy.Cofibration.NDRPair
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The product-union NDR data with the recorded clocks
-/

open unitInterval Set StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.NDR

/-- The clock `t · min(1, b / a)`. -/
def unionClock (a b t : I) : I :=
  ⟨(t : ℝ) * min 1 ((b : ℝ) / a), mul_nonneg t.2.1 (le_min zero_le_one
      (div_nonneg b.2.1 a.2.1)),
    by
      have := t.2.2
      have h1 : min 1 ((b : ℝ) / a) ≤ 1 := min_le_left _ _
      have h0 : 0 ≤ min 1 ((b : ℝ) / a) := le_min zero_le_one (div_nonneg b.2.1 a.2.1)
      nlinarith [t.2.1]⟩

@[simp] theorem coe_unionClock (a b t : I) :
    (unionClock a b t : ℝ) = (t : ℝ) * min 1 ((b : ℝ) / a) := rfl

/-- The clock as a rescaled time `projI (min (t a) (t b) / a)`, the form used for continuity. -/
theorem unionClock_eq_projI (a b t : I) :
    unionClock a b t = projI (min ((t : ℝ) * a) ((t : ℝ) * b) / a) := by
  apply Subtype.ext
  rcases eq_or_lt_of_le a.2.1 with h0 | h0
  · rw [coe_unionClock, ← h0, div_zero, div_zero, min_eq_right (zero_le_one' ℝ), mul_zero]
    simp [projI_zero]
  · have ht := t.2.1
    have key : min ((t : ℝ) * a) ((t : ℝ) * b) / a = (t : ℝ) * min 1 ((b : ℝ) / a) := by
      rw [← min_div_div_right h0.le, mul_div_assoc, mul_div_assoc, div_self h0.ne',
        mul_one, mul_min_of_nonneg _ _ ht, mul_one]
    rw [key]
    exact (coe_projI (unionClock a b t).2.1 (unionClock a b t).2.2).symm

/-- Where `b ≥ a > 0` the clock is `t` itself. -/
theorem unionClock_of_le {a b : I} (h0 : 0 < (a : ℝ)) (hab : a ≤ b) (t : I) :
    unionClock a b t = t := by
  apply Subtype.ext
  rw [coe_unionClock, min_eq_left ((one_le_div h0).2 hab), mul_one]

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}

/-- The product-union NDR data with the recorded clocks `t · min(1, u_Y / u_X)` and
`t · min(1, u_X / u_Y)`. -/
def ndrProdUnionExact (DX : NDRPair A) (DY : NDRPair B) : NDRPair (coordUnion A B) where
  u := ⟨fun p => min (DX.u p.1) (DY.u p.2), by fun_prop⟩
  h := ⟨fun q => (DX.h (q.1.1, unionClock (DX.u q.1.1) (DY.u q.1.2) q.2),
      DY.h (q.1.2, unionClock (DY.u q.1.2) (DX.u q.1.1) q.2)), by
    simp only [unionClock_eq_projI]
    exact (continuous_rescale DX.h DX.u DX.h_stationary (g := fun q : (X × Y) × I => q.1.1)
      (n := fun q : (X × Y) × I => min ((q.2 : ℝ) * DX.u q.1.1) ((q.2 : ℝ) * DY.u q.1.2))
      (by fun_prop) (by fun_prop)).prodMk
      (continuous_rescale DY.h DY.u DY.h_stationary (g := fun q : (X × Y) × I => q.1.2)
        (n := fun q : (X × Y) × I => min ((q.2 : ℝ) * DY.u q.1.2) ((q.2 : ℝ) * DX.u q.1.1))
        (by fun_prop) (by fun_prop))⟩
  preimage_zero := (ndrProdUnion DX DY).preimage_zero
  h_zero := fun p => by
    have h0 : ∀ a b : I, unionClock a b 0 = 0 := fun a b => Subtype.ext (by simp)
    simp [h0, DX.h_zero, DY.h_zero]
  h_fix := fun p hp t => by
    obtain ⟨x, y⟩ := p
    simp only [coordUnion, mem_union, mem_prod, mem_univ, and_true, true_and] at hp
    simp only [ContinuousMap.coe_mk]
    rcases hp with hx | hy
    · have hu : DX.u x = 0 := (DX.u_eq_zero_iff x).2 hx
      have hc : unionClock (DY.u y) (DX.u x) t = 0 := Subtype.ext (by simp [hu])
      rw [DX.h_fix _ hx, hc, DY.h_zero]
    · have hu : DY.u y = 0 := (DY.u_eq_zero_iff y).2 hy
      have hc : unionClock (DX.u x) (DY.u y) t = 0 := Subtype.ext (by simp [hu])
      rw [DY.h_fix _ hy, hc, DX.h_zero]
  h_mem := fun p t h1 ht => by
    obtain ⟨x, y⟩ := p
    simp only [ContinuousMap.coe_mk] at h1 ht ⊢
    rcases le_total (DX.u x) (DY.u y) with hle | hle
    · rw [min_eq_left hle] at h1 ht
      refine Or.inl ⟨?_, trivial⟩
      rcases eq_or_lt_of_le (DX.u x).2.1 with h0 | h0
      · have hx : x ∈ A := (DX.u_eq_zero_iff x).1 (Subtype.ext h0.symm)
        rw [DX.h_fix _ hx]; exact hx
      · rw [unionClock_of_le h0 hle]; exact DX.h_mem _ _ h1 ht
    · rw [min_eq_right hle] at h1 ht
      refine Or.inr ⟨trivial, ?_⟩
      rcases eq_or_lt_of_le (DY.u y).2.1 with h0 | h0
      · have hy : y ∈ B := (DY.u_eq_zero_iff y).1 (Subtype.ext h0.symm)
        rw [DY.h_fix _ hy]; exact hy
      · rw [unionClock_of_le h0 hle]; exact DY.h_mem _ _ h1 ht

/-- The recorded deformation formula, coordinatewise. -/
theorem ndrProdUnionExact_h (DX : NDRPair A) (DY : NDRPair B) (x : X) (y : Y) (t : I) :
    (ndrProdUnionExact DX DY).h ((x, y), t) =
      (DX.h (x, unionClock (DX.u x) (DY.u y) t), DY.h (y, unionClock (DY.u y) (DX.u x) t)) :=
  rfl

/-- The union of coordinate subspaces of closed HEP pairs is closed HEP, via the recorded clocks. -/
theorem ndr_prod_union_exact {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (hA : IsClosedHEP.{u} A) (hB : IsClosedHEP.{v} B) :
    IsClosedHEP.{w} (coordUnion A B) :=
  (ndrProdUnionExact (ndr_of_closed_hep hA).some (ndr_of_closed_hep hB).some).isClosedHEP

end StableAdams.ArithmeticFractureSquare.NDR
