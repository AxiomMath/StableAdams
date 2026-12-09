/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.FiniteType
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.PuncturedLine.FormallyUnramified
import StableAdams.AlgebraicGeometry.Analytification.ConnectedNeighborhood
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clopen sets of complex points are idempotent loci

Let `D` be a finitely generated `ℂ`-algebra. **`exists_idem_of_isClopen`**: every clopen `V ⊆ AffPt D` is
`{χ | χ ε = 1}` for an idempotent `ε ∈ D`. So the analytic connected components of `AffPt D` are algebraic.

Proof: each minimal prime `P` gives a preconnected piece `{χ | P ⊆ ker χ}` (`isPreconnected_piece`), and
these pieces cover `AffPt D`. Let `I` and `J` be the intersections of the minimal primes whose pieces lie in `V` and
in its complement. A complex point over `I + J` (Nullstellensatz) would lie in both, so `I + J = D`. Writing
`1 = a + b` with `a ∈ I` and `b ∈ J`, `ab` lies in every minimal prime, hence is nilpotent. So `b` is idempotent
modulo the nilradical, and `ε` is its idempotent lift (Mathlib `exists_isIdempotentElem_eq_of_ker_isNilpotent`).
-/

noncomputable section

open StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {D : Type} [CommRing D] [Algebra ℂ D] [Algebra.FiniteType ℂ D]

omit [Algebra.FiniteType ℂ D] in
/-- A complex point kills nilpotents. -/
lemma affPt_eq_zero_of_isNilpotent (χ : AffPt D) {x : D} (hx : IsNilpotent x) : χ x = 0 :=
  (hx.map χ).eq_zero

/-- **Every clopen set of complex points is the locus `χ ε = 1` of an idempotent.** -/
theorem exists_idem_of_isClopen (V : Set (AffPt D)) (hV : IsClopen V) :
    ∃ ε : D, IsIdempotentElem ε ∧ ∀ χ : AffPt D, χ ∈ V ↔ χ ε = 1 := by
  classical
  have : IsNoetherianRing D := Algebra.FiniteType.isNoetherianRing ℂ D
  have hfin := minimalPrimes.finite_of_isNoetherianRing D
  let piece : Ideal D → Set (AffPt D) := fun P => {χ | P ≤ RingHom.ker (χ : D →+* ℂ)}
  have hpiece : ∀ P ∈ minimalPrimes D, IsPreconnected (piece P) := fun P hP => by
    have : P.IsPrime := hP.1.1
    have h := isPreconnected_piece P 1 (fun h => this.ne_top ((Ideal.eq_top_iff_one P).2 h))
    convert h using 1
    ext χ
    simp [piece]
  have hmin : ∀ χ : AffPt D, ∃ P ∈ minimalPrimes D, χ ∈ piece P := fun χ => by
    have : (RingHom.ker (χ : D →+* ℂ)).IsPrime := RingHom.ker_isPrime _
    exact Ideal.exists_minimalPrimes_le (I := ⊥) bot_le
  let s := hfin.toFinset
  let T := s.filter (fun P => ∃ χ ∈ V, χ ∈ piece P)
  let T' := s.filter (fun P => ¬ ∃ χ ∈ V, χ ∈ piece P)
  have hT : ∀ P ∈ T, piece P ⊆ V := fun P hP => by
    obtain ⟨hPs, χ, hχV, hχP⟩ := Finset.mem_filter.1 hP
    exact (hpiece P (hfin.mem_toFinset.1 hPs)).subset_isClopen hV ⟨χ, hχP, hχV⟩
  have hT' : ∀ P ∈ T', ∀ χ ∈ piece P, χ ∉ V := fun P hP χ hχ hχV =>
    (Finset.mem_filter.1 hP).2 ⟨χ, hχV, hχ⟩
  let I : Ideal D := T.inf id
  let J : Ideal D := T'.inf id
  have hIJ : I ⊔ J = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨χ, hχ⟩ := StableAdams.EtaleHomotopyType.Artin.exists_algHom_ker_eq M
    have hp : (RingHom.ker (χ : D →+* ℂ)).IsPrime := RingHom.ker_isPrime _
    have hM' : I ⊔ J ≤ RingHom.ker (χ : D →+* ℂ) := hle.trans (le_of_eq hχ.symm)
    obtain ⟨P, hPT, hP⟩ := (hp.inf_le' (s := T) (f := id)).1 (le_sup_left.trans hM')
    obtain ⟨Q, hQT, hQ⟩ := (hp.inf_le' (s := T') (f := id)).1 (le_sup_right.trans hM')
    exact hT' Q hQT χ hQ (hT P hPT hP)
  have h1 : (1 : D) ∈ I ⊔ J := by rw [hIJ]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 h1
  have hsT : ∀ P ∈ s, P ∈ T ∨ P ∈ T' := fun P hP => by
    by_cases h : ∃ χ ∈ V, χ ∈ piece P
    · exact Or.inl (Finset.mem_filter.2 ⟨hP, h⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨hP, h⟩)
  have hnil : IsNilpotent (a * b) := by
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
    intro p hp
    have : Ideal.IsPrime p := hp
    obtain ⟨P, hPmin, hPp⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := p) bot_le
    rcases hsT P (hfin.mem_toFinset.2 hPmin) with hPT | hPT
    · exact Ideal.mul_mem_right b p (hPp (Finset.inf_le (f := id) hPT ha))
    · exact Ideal.mul_mem_left p a (hPp (Finset.inf_le (f := id) hPT hb))
  let f := Ideal.Quotient.mk (nilradical D)
  have hker : ∀ x ∈ RingHom.ker f, IsNilpotent x := fun x hx => by
    rw [Ideal.mk_ker] at hx
    exact hx
  have hidem : IsIdempotentElem (f b) := by
    change f b * f b = f b
    rw [← map_mul, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, mem_nilradical]
    have : b * b - b = -(a * b) := by
      have ha' : a = 1 - b := by rw [← hab]; ring
      rw [ha']
      ring
    rw [this]
    exact hnil.neg
  obtain ⟨ε, hε, hεb⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f hker (f b) ⟨b, rfl⟩ hidem
  have hχε : ∀ χ : AffPt D, χ ε = χ b := fun χ => by
    have hm : ε - b ∈ nilradical D := Ideal.Quotient.eq.1 hεb
    have := affPt_eq_zero_of_isNilpotent χ (mem_nilradical.1 hm)
    rw [map_sub, sub_eq_zero] at this
    exact this
  refine ⟨ε, hε, fun χ => ?_⟩
  rw [hχε]
  obtain ⟨P, hPm, hχP⟩ := hmin χ
  have hsum : χ a + χ b = 1 := by rw [← map_add, hab, map_one]
  rcases hsT P (hfin.mem_toFinset.2 hPm) with hPT | hPT
  · have hχa : χ a = 0 := hχP (Finset.inf_le (f := id) hPT ha)
    exact ⟨fun _ => by rw [← hsum, hχa, zero_add], fun _ => hT P hPT hχP⟩
  · have hχb : χ b = 0 := hχP (Finset.inf_le (f := id) hPT hb)
    exact ⟨fun h => absurd h (hT' P hPT χ hχP), fun h => by rw [hχb] at h; exact absurd h zero_ne_one⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
