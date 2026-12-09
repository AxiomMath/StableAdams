module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.Linter.Style
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Splitting a reduced algebra along a finite map into its dominant and low parts

Let `A` be a reduced Noetherian `ℂ`-algebra and `G : ℂ[x₀, …, x_m] → A` any algebra map. A minimal prime `P` is
*dominant* when `ℂ[x] → A ⧸ P` is injective, *low* otherwise. No purity, irreducibility or dimension hypothesis.

* `domSet G`, `lowSetG G`, `domI G`, `lowJG G`;
* `domI_or_lowJG`: every prime contains `domI G` or `lowJG G`;
* `not_domI_le`, **`exists_dom_avoid`**: no low component contains `domI G`; some `a ∈ domI G` lies in no low
  component;
* **`dom_quot_injective`**: on every minimal prime of `A ⧸ domI G` the induced map from `ℂ[x]` is injective;
* **`exists_lowG_eq`**: a nonzero `g` with `G g ∈ lowJG G`.
-/

noncomputable section

open MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {A : Type} [CommRing A] [Algebra ℂ A] [IsNoetherianRing A] {m : ℕ}
  (G : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

open Classical in
/-- The dominant components. -/
def domSet : Finset (Ideal A) :=
  (minimalPrimes.finite_of_isNoetherianRing A).toFinset.filter fun P =>
    Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp G)

open Classical in
/-- The low components. -/
def lowSetG : Finset (Ideal A) :=
  (minimalPrimes.finite_of_isNoetherianRing A).toFinset.filter fun P =>
    ¬ Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp G)

/-- The ideal of the dominant part. -/
def domI : Ideal A := (domSet G).inf id

/-- The ideal of the low part. -/
def lowJG : Ideal A := (lowSetG G).inf id

variable {G}

lemma mem_domSet {P : Ideal A} :
    P ∈ domSet G ↔ P ∈ minimalPrimes A ∧ Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp G) := by
  classical
  unfold domSet
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]

lemma mem_lowSetG {P : Ideal A} :
    P ∈ lowSetG G ↔ P ∈ minimalPrimes A ∧ ¬ Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp G) := by
  classical
  unfold lowSetG
  rw [Finset.mem_filter, Set.Finite.mem_toFinset]

lemma domI_le {P : Ideal A} (hP : P ∈ domSet G) : domI G ≤ P := Finset.inf_le hP

lemma lowJG_le {P : Ideal A} (hP : P ∈ lowSetG G) : lowJG G ≤ P := Finset.inf_le hP

/-- **Every prime contains the dominant ideal or the low ideal.** -/
lemma domI_or_lowJG (𝔭 : Ideal A) [𝔭.IsPrime] : domI G ≤ 𝔭 ∨ lowJG G ≤ 𝔭 := by
  obtain ⟨P, hP, hle⟩ := Ideal.exists_minimalPrimes_le (J := 𝔭) bot_le
  by_cases h : Function.Injective ((Ideal.Quotient.mkₐ ℂ P).comp G)
  · exact Or.inl ((domI_le (mem_domSet.2 ⟨hP, h⟩)).trans hle)
  · exact Or.inr ((lowJG_le (mem_lowSetG.2 ⟨hP, h⟩)).trans hle)

/-- **No low component contains the dominant ideal.** -/
lemma not_domI_le {Q : Ideal A} (hQ : Q ∈ lowSetG G) : ¬ domI G ≤ Q := by
  intro h
  obtain ⟨hQm, hQ2⟩ := mem_lowSetG.1 hQ
  have : Q.IsPrime := hQm.1.1
  obtain ⟨P, hP, hPQ⟩ := (Ideal.IsPrime.inf_le' this).1 h
  obtain ⟨hPm, hP2⟩ := mem_domSet.1 hP
  have hPp : P.IsPrime := hPm.1.1
  have hPQ' : P = Q := le_antisymm hPQ (hQm.2 ⟨hPp, bot_le⟩ hPQ)
  exact hQ2 (hPQ' ▸ hP2)

/-- **An element of the dominant ideal in no low component.** -/
theorem exists_dom_avoid : ∃ a ∈ domI G, ∀ Q ∈ lowSetG G, a ∉ Q := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (domI G : Set A) ⊆ ⋃ Q ∈ (↑(lowSetG G) : Set (Ideal A)), ((id Q : Ideal A) : Set A) :=
    fun a ha => by
      obtain ⟨Q, hQ, haQ⟩ := hcon a ha
      exact Set.mem_biUnion (Finset.mem_coe.2 hQ) haQ
  obtain ⟨Q, hQ, hle⟩ := (Ideal.subset_union_prime (f := id) ⊥ ⊥
    (fun i hi _ _ => (mem_lowSetG.1 hi).1.1.1)).1 hsub
  exact not_domI_le hQ hle

/-- **The minimal primes of the dominant quotient come from dominant components.** -/
theorem comap_mem_domSet (P' : Ideal (A ⧸ domI G)) (hP' : P' ∈ minimalPrimes (A ⧸ domI G)) :
    P'.comap (Ideal.Quotient.mk (domI G)) ∈ domSet G := by
  have hp : P'.IsPrime := hP'.1.1
  have hPp : (P'.comap (Ideal.Quotient.mk (domI G))).IsPrime := Ideal.comap_isPrime _ _
  have hIP : domI G ≤ P'.comap (Ideal.Quotient.mk (domI G)) := fun a ha => by
    show Ideal.Quotient.mk _ a ∈ P'
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]; exact P'.zero_mem
  obtain ⟨P₀, hP₀, hP₀P⟩ := (Ideal.IsPrime.inf_le' hPp).1 hIP
  have hIP₀ : domI G ≤ P₀ := domI_le hP₀
  have : P₀.IsPrime := (mem_domSet.1 hP₀).1.1.1
  have hmapp : (P₀.map (Ideal.Quotient.mk (domI G))).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hIP₀)
  have hmaple : P₀.map (Ideal.Quotient.mk (domI G)) ≤ P' := Ideal.map_le_iff_le_comap.2 hP₀P
  have heq : P' = P₀.map (Ideal.Quotient.mk (domI G)) := le_antisymm (hP'.2 ⟨hmapp, bot_le⟩ hmaple) hmaple
  have hc : P'.comap (Ideal.Quotient.mk (domI G)) = P₀ := by
    rw [heq, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.2 hIP₀
  rw [hc]; exact hP₀

/-- **Dominance on every minimal prime of the dominant quotient.** -/
theorem dom_quot_injective (P' : minimalPrimes (A ⧸ domI G)) :
    Function.Injective ((Ideal.Quotient.mkₐ ℂ P'.1).comp ((Ideal.Quotient.mkₐ ℂ (domI G)).comp G)) := by
  have hinj := (mem_domSet.1 (comap_mem_domSet P'.1 P'.2)).2
  rw [injective_iff_map_eq_zero] at hinj ⊢
  intro a ha
  apply hinj a
  have h1 : Ideal.Quotient.mk (domI G) (G a) ∈ P'.1 := Ideal.Quotient.eq_zero_iff_mem.1 ha
  exact Ideal.Quotient.eq_zero_iff_mem.2 h1

/-- **A nonzero polynomial vanishing on the low part.** -/
theorem exists_lowG_eq : ∃ g : MvPolynomial (Fin (m + 1)) ℂ, g ≠ 0 ∧ G g ∈ lowJG G := by
  classical
  have hex : ∀ Q ∈ lowSetG G, ∃ a : MvPolynomial (Fin (m + 1)) ℂ, a ≠ 0 ∧ G a ∈ Q := fun Q hQ => by
    have h := (mem_lowSetG.1 hQ).2
    rw [injective_iff_map_eq_zero] at h
    push Not at h
    obtain ⟨a, ha, ha0⟩ := h
    exact ⟨a, ha0, Ideal.Quotient.eq_zero_iff_mem.1 ha⟩
  choose! a ha0 haQ using hex
  refine ⟨∏ Q ∈ lowSetG G, a Q, Finset.prod_ne_zero_iff.2 fun Q hQ => ha0 Q hQ, ?_⟩
  rw [lowJG, Submodule.mem_finsetInf]
  intro Q hQ
  rw [map_prod]
  obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem (fun Q => G (a Q)) hQ
  rw [hr]
  exact Ideal.mul_mem_right _ _ (haQ Q hQ)

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
