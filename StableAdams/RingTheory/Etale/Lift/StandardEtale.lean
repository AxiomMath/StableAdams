/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Lifting standard étale algebras along surjections

This is the ring-level input for lifting étale neighbourhoods along closed immersions
(Stacks 04D1), which gives the closed-immersion stalk formula `(i_* G)_{i∘z̄} ≅ G_z̄`.

Let `φ : A →+* Ā` be surjective and `P̄ = (f̄, ḡ)` a standard étale pair over `Ā`.

* **`StandardEtalePair.exists_lift`**: there are a standard étale pair `P = (f, g)` over `A` and
  `k : ℕ` with `f ↦ f̄` and `g ↦ ḡ^(k+1)`. Here `f` is a monic lift of `f̄`, and
  `g = (f' q₁ + f q₂) g₀`, where `f̄' p̄₁ + f̄ p̄₂ = ḡⁿ`, the `qᵢ` lift the `p̄ᵢ` and `g₀` lifts `ḡ`.
* **`StandardEtalePair.hasMap_iff_of_map`**: for any `Ā`-algebra `T`, `P.HasMap x ↔ P̄.HasMap x`.
  So `P.Ring` and `P̄.Ring` have the same points in `Ā`-algebras: `P̄.Ring` is the base change of
  `P.Ring` along `A ⟶ Ā` (`homEquivOfMap`).
* **`StandardEtalePair.exists_localization_lift`**: an étale `Ā`-algebra is, Zariski-locally
  around any prime, standard étale with a lift to `A`. This uses Mathlib's local structure
  theorem `Algebra.IsEtaleAt.exists_isStandardEtale` (Stacks 00UE).
-/

noncomputable section

open Polynomial

namespace StableAdams.EtaleHomotopyType

namespace StandardEtalePair

variable {R : Type*} [CommRing R]

variable {A Ab : Type*} [CommRing A] [CommRing Ab] (φ : A →+* Ab)

/-- **Standard étale pairs lift along surjections.** -/
theorem exists_lift (hφ : Function.Surjective φ) (Pb : _root_.StandardEtalePair Ab) :
    ∃ (P : _root_.StandardEtalePair A) (k : ℕ), P.f.map φ = Pb.f ∧ P.g.map φ = Pb.g ^ (k + 1) := by
  obtain ⟨f, hf, -, hmon⟩ := lifts_and_natDegree_eq_and_monic
    (map_surjective φ hφ Pb.f) Pb.monic_f
  obtain ⟨p₁, p₂, n, hc⟩ := Pb.cond
  obtain ⟨q₁, rfl⟩ := map_surjective φ hφ p₁
  obtain ⟨q₂, rfl⟩ := map_surjective φ hφ p₂
  obtain ⟨g₀, hg₀⟩ := map_surjective φ hφ Pb.g
  refine ⟨⟨f, hmon, (derivative f * q₁ + f * q₂) * g₀, q₁ * g₀, q₂ * g₀, 1, by ring⟩, n, hf, ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
    ← derivative_map, hf, hg₀, hc, pow_succ]

variable {P : _root_.StandardEtalePair A} {Pb : _root_.StandardEtalePair Ab} {k : ℕ}

lemma aeval_map_eq {T : Type*} [CommRing T] [Algebra A T] [Algebra Ab T]
    (hT : algebraMap A T = (algebraMap Ab T).comp φ) (x : T) (p : A[X]) :
    aeval x p = aeval x (p.map φ) := by
  rw [aeval_def, aeval_def, eval₂_map, hT]

/-- **`P` and `P̄` have the same points in `Ā`-algebras.** -/
theorem hasMap_iff_of_map (hf : P.f.map φ = Pb.f) (hg : P.g.map φ = Pb.g ^ (k + 1))
    {T : Type*} [CommRing T] [Algebra A T] [Algebra Ab T]
    (hT : algebraMap A T = (algebraMap Ab T).comp φ) (x : T) : P.HasMap x ↔ Pb.HasMap x := by
  unfold _root_.StandardEtalePair.HasMap
  rw [aeval_map_eq φ hT x P.f, aeval_map_eq φ hT x P.g, hf, hg, map_pow, isUnit_pow_succ_iff]

/-- **Base change**: `A`-algebra maps `P.Ring ⟶ T` are the `Ā`-algebra maps `P̄.Ring ⟶ T`, for
`T` an `Ā`-algebra. -/
def homEquivOfMap (hf : P.f.map φ = Pb.f) (hg : P.g.map φ = Pb.g ^ (k + 1))
    {T : Type*} [CommRing T] [Algebra A T] [Algebra Ab T]
    (hT : algebraMap A T = (algebraMap Ab T).comp φ) :
    (P.Ring →ₐ[A] T) ≃ (Pb.Ring →ₐ[Ab] T) :=
  P.homEquiv.trans ((Equiv.subtypeEquivRight (hasMap_iff_of_map φ hf hg hT)).trans
    Pb.homEquiv.symm)

lemma homEquivOfMap_apply_X (hf : P.f.map φ = Pb.f) (hg : P.g.map φ = Pb.g ^ (k + 1))
    {T : Type*} [CommRing T] [Algebra A T] [Algebra Ab T]
    (hT : algebraMap A T = (algebraMap Ab T).comp φ) (u : P.Ring →ₐ[A] T) :
    homEquivOfMap φ hf hg hT u Pb.X = u P.X := by
  simp [homEquivOfMap]

/-- **Local lifting of étale algebras along surjections** (ring form of Stacks 04D1). If `S` is
étale over `Ā` and `Q` is a prime of `S`, there are `h ∉ Q`, a standard étale `Ā`-presentation
`S_h ≃ₐ P̄.Ring`, and a standard étale pair `P` over `A` lifting `P̄` in the sense of
`exists_lift` (so `P̄.Ring` is the base change of `P.Ring`, `homEquivOfMap`). -/
theorem exists_localization_lift (hφ : Function.Surjective φ) {S : Type*} [CommRing S]
    [Algebra Ab S] [Algebra.Etale Ab S] (Q : Ideal S) [Q.IsPrime] :
    ∃ h : S, h ∉ Q ∧ ∃ (Pb : _root_.StandardEtalePair Ab) (P : _root_.StandardEtalePair A) (k : ℕ),
      Nonempty (Localization.Away h ≃ₐ[Ab] Pb.Ring) ∧ P.f.map φ = Pb.f ∧
        P.g.map φ = Pb.g ^ (k + 1) := by
  have : Algebra.IsEtaleAt Ab Q := by
    have : Algebra.FormallyEtale S (Localization.AtPrime Q) :=
      .of_isLocalization Q.primeCompl
    exact Algebra.FormallyEtale.comp Ab S _
  obtain ⟨h, hQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := Ab) Q
  obtain ⟨Pp⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨P, k, hf, hg⟩ := exists_lift φ hφ Pp.P
  exact ⟨h, hQ, Pp.P, P, k, ⟨Pp.equivRing⟩, hf, hg⟩

end StandardEtalePair

end StableAdams.EtaleHomotopyType
