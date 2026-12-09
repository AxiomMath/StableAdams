module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u v

theorem basis_presentation_whole_r1
    (K : Type u) (E : Type v) [Field K] [Field E] [Algebra K E] :
    ∃ (B : Type v) (t : B → E),
      IsTranscendenceBasis K t ∧ AlgebraicIndependent K t ∧
      ∃ (eP : MvPolynomial B K ≃ₐ[K] Algebra.adjoin K (Set.range t))
        (e : FractionRing (MvPolynomial B K) ≃ₐ[K] IntermediateField.adjoin K (Set.range t)),
        (∀ p, (eP p : E) = MvPolynomial.aeval t p) ∧
        (∀ c, (eP (MvPolynomial.C c) : E) = algebraMap K E c) ∧
        (∀ b, (eP (MvPolynomial.X b) : E) = t b) ∧
        (∀ p, (e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) p) : E) = MvPolynomial.aeval t p) ∧
        (∀ c, (e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (MvPolynomial.C c)) : E) = algebraMap K E c) ∧
        (∀ b, (e (algebraMap (MvPolynomial B K) (FractionRing (MvPolynomial B K)) (MvPolynomial.X b)) : E) = t b) ∧
        Algebra.IsAlgebraic (Algebra.adjoin K (Set.range t)) E ∧
        Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range t)) E := by
  obtain ⟨B, t, ht⟩ := exists_isTranscendenceBasis' K E
  refine ⟨B, t, ht, ht.1, ht.1.aevalEquiv, ht.1.aevalEquivField, ?_, ?_, ?_, ?_, ?_, ?_,
    ht.isAlgebraic, ht.isAlgebraic_field⟩
  · exact ht.1.algebraMap_aevalEquiv
  · intro c
    exact (ht.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_C _ _)
  · intro b
    exact (ht.1.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _)
  · exact ht.1.aevalEquivField_algebraMap_apply_coe
  · intro c
    rw [ht.1.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_C]
  · intro b
    rw [ht.1.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
