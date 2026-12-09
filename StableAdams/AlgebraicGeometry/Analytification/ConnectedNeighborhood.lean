/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.TotallySplit
import Mathlib.SetTheory.ZFC.PSet
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.SheetUnramified
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Curve.Lemmas
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connected principal neighbourhoods of a complex point

Let `R` be a finitely generated `ℂ`-algebra and `χ₀ ∈ AffPt R`. Write `Q = ker χ₀`. Choose `f = ∏ a_P` with
`a_P ∈ P ∖ Q`, the product over the finitely many minimal primes `P ⊄ Q`. Then every point `χ` of `{f ≠ 0}` lies on
`V(P)` for a minimal prime `P ⊆ Q`. Each piece `{χ ∈ V(P) | χ f ≠ 0}` is connected, being the points of the domain
`(R ⧸ P)_f`, and contains `χ₀`.

* `isPreconnected_piece`: the pieces are preconnected (Artin `preconnectedSpace_affPt`);
* **`exists_away_preconnected`**: `χ₀ f ≠ 0` and `AffPt(R_f)` is a preconnected space.
-/

noncomputable section

open StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R : Type} [CommRing R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]

/-- **The points of `V(P) ∩ {f ≠ 0}` form a preconnected set** for a prime `P` with `f ∉ P`. -/
theorem isPreconnected_piece (P : Ideal R) [P.IsPrime] (f : R) (hf : f ∉ P) :
    IsPreconnected {χ : AffPt R | P ≤ RingHom.ker (χ : R →+* ℂ) ∧ χ f ≠ 0} := by
  let f' : R ⧸ P := Ideal.Quotient.mk P f
  have hf' : f' ≠ 0 := fun h => hf (Ideal.Quotient.eq_zero_iff_mem.1 h)
  have : IsDomain (Localization.Away f') :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf')
  have : Algebra.FiniteType ℂ (Localization.Away f') :=
    Algebra.FiniteType.trans (S := R ⧸ P) inferInstance inferInstance
  have hpc := StableAdams.EtaleHomotopyType.Artin.preconnectedSpace_affPt (Localization.Away f')
  let φ : AffPt (Localization.Away f') → AffPt R := fun y => AffPt.comap (Ideal.Quotient.mkₐ ℂ P)
    (AffPt.restrictAway f' y)
  have hφ : Continuous φ := (AffPt.continuous_comap _).comp (AffPt.isOpenEmbedding_restrictAway f').1.continuous
  have hrange : Set.range φ = {χ : AffPt R | P ≤ RingHom.ker (χ : R →+* ℂ) ∧ χ f ≠ 0} := by
    ext χ
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨fun a ha => ?_, ?_⟩
      · change (AffPt.restrictAway f' y) (Ideal.Quotient.mk P a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero]
      · exact AffPt.restrictAway_ne_zero f' y
    · rintro ⟨hP, hχ⟩
      let χ' : AffPt (R ⧸ P) := Ideal.Quotient.liftₐ P χ (fun a ha => hP ha)
      have hχ' : χ' f' ≠ 0 := hχ
      obtain ⟨y, hy⟩ : χ' ∈ Set.range (AffPt.restrictAway f') := by
        rw [AffPt.range_restrictAway]
        exact hχ'
      refine ⟨y, ?_⟩
      apply AlgHom.ext
      intro a
      change (AffPt.restrictAway f' y) (Ideal.Quotient.mk P a) = χ a
      rw [hy]
      rfl
  rw [← hrange]
  exact isPreconnected_range hφ

/-- **Every complex point has a principal open neighbourhood with preconnected points.** -/
theorem exists_away_preconnected (χ₀ : AffPt R) :
    ∃ f : R, χ₀ f ≠ 0 ∧ PreconnectedSpace (AffPt (Localization.Away f)) := by
  classical
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  let Q : Ideal R := RingHom.ker (χ₀ : R →+* ℂ)
  have hfin := minimalPrimes.finite_of_isNoetherianRing R
  let S := hfin.toFinset.filter fun P => ¬ P ≤ Q
  let a : Ideal R → R := fun P => if h : ¬ P ≤ Q then (SetLike.not_le_iff_exists.1 h).choose else 1
  have ha : ∀ P, ¬ P ≤ Q → a P ∈ P ∧ a P ∉ Q := fun P h => by
    simp only [a, h, not_false_eq_true]
    exact (SetLike.not_le_iff_exists.1 h).choose_spec
  let f : R := ∏ P ∈ S, a P
  have hf0 : χ₀ f ≠ 0 := by
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun P hP => ?_
    have := (ha P (Finset.mem_filter.1 hP).2).2
    exact this
  refine ⟨f, hf0, ?_⟩
  -- every point of `{f ≠ 0}` lies on a piece through `χ₀`
  let c : Set (Set (AffPt R)) := {T | ∃ P ∈ minimalPrimes R, P ≤ Q ∧
    T = {χ : AffPt R | P ≤ RingHom.ker (χ : R →+* ℂ) ∧ χ f ≠ 0}}
  have hcover : {χ : AffPt R | χ f ≠ 0} = ⋃₀ c := by
    ext χ
    constructor
    · intro hχ
      obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := RingHom.ker (χ : R →+* ℂ)) bot_le
      have hPm : P ∈ minimalPrimes R := hPmin
      have hfP : f ∉ P := fun h => hχ (hPle h)
      have hPQ : P ≤ Q := by
        by_contra hn
        apply hfP
        have hmem : P ∈ S := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hPm, hn⟩
        rw [show f = a P * ∏ P' ∈ S.erase P, a P' from (Finset.mul_prod_erase S a hmem).symm]
        exact Ideal.mul_mem_right _ _ (ha P hn).1
      exact ⟨_, ⟨P, hPm, hPQ, rfl⟩, hPle, hχ⟩
    · rintro ⟨T, ⟨P, -, -, rfl⟩, hχ⟩
      exact hχ.2
  have hpre : IsPreconnected (⋃₀ c) := by
    refine isPreconnected_sUnion χ₀ c ?_ ?_
    · rintro T ⟨P, -, hPQ, rfl⟩
      exact ⟨hPQ, hf0⟩
    · rintro T ⟨P, hPm, hPQ, rfl⟩
      have : P.IsPrime := hPm.1.1
      exact isPreconnected_piece P f fun h => hf0 (hPQ h)
  have hrange : Set.range (AffPt.restrictAway f) = ⋃₀ c := by
    rw [AffPt.range_restrictAway]
    exact hcover
  have hind := (AffPt.isOpenEmbedding_restrictAway f).1.isInducing
  refine ⟨?_⟩
  rw [← hind.isPreconnected_image, Set.image_univ, hrange]
  exact hpre

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
