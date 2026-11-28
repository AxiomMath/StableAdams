module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import StableAdams.FieldTheory.IsAlgClosed.TranscendenceBasisPresentation

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem complex_extension_construction_r1 (K : Subfield ℂ) (σ : K ≃+* K) :
    ∃ (B : Type) (t : B → ℂ), IsTranscendenceBasis K t ∧
      let P := MvPolynomial B K
      let J := IntermediateField.adjoin K (Set.range t)
      ∃ (e : FractionRing P ≃ₐ[K] J) (σP : P ≃+* P)
        (σF : FractionRing P ≃+* FractionRing P) (τ : J ≃+* J) (ψ : ℂ ≃+* ℂ),
        (∀ p, (e (algebraMap P (FractionRing P) p) : ℂ) = MvPolynomial.aeval t p) ∧
        σP = MvPolynomial.mapEquiv B σ ∧
        (∀ (d : B →₀ ℕ) p, (σP p).coeff d = σ (p.coeff d)) ∧
        (∀ c, σP (MvPolynomial.C c) = MvPolynomial.C (σ c)) ∧
        (∀ b, σP (MvPolynomial.X b) = MvPolynomial.X b) ∧
        σF = IsFractionRing.ringEquivOfRingEquiv σP ∧
        σF.toRingHom.comp (algebraMap P (FractionRing P)) =
          (algebraMap P (FractionRing P)).comp σP.toRingHom ∧
        τ = e.toRingEquiv.symm.trans (σF.trans e.toRingEquiv) ∧
        τ.toRingHom.comp (algebraMap K J) = (algebraMap K J).comp σ.toRingHom ∧
        (∀ b, (τ (e (algebraMap P (FractionRing P) (MvPolynomial.X b))) : ℂ) = t b) ∧
        Algebra.IsAlgebraic J ℂ ∧ IsAlgClosure J ℂ ∧
        ψ.toRingHom.comp (algebraMap J ℂ) = (algebraMap J ℂ).comp τ.toRingHom ∧
        ψ.toRingHom.comp K.subtype = K.subtype.comp σ.toRingHom ∧
        (∀ k : K, ψ (k : ℂ) = (σ k : ℂ)) ∧ (∀ b, ψ (t b) = t b) := by
  obtain ⟨B, t, ht, _, _, e, _, _, _, he, heC, heX, _, haJ⟩ :=
    basis_presentation_whole_r1 K ℂ
  let P := MvPolynomial B K
  let J := IntermediateField.adjoin K (Set.range t)
  let σP : P ≃+* P := MvPolynomial.mapEquiv B σ
  let σF : FractionRing P ≃+* FractionRing P := IsFractionRing.ringEquivOfRingEquiv σP
  let τ : J ≃+* J := e.toRingEquiv.symm.trans (σF.trans e.toRingEquiv)
  have hσPC (c : K) : σP (MvPolynomial.C c) = MvPolynomial.C (σ c) :=
    MvPolynomial.map_C σ.toRingHom c
  have hσPX (b : B) : σP (MvPolynomial.X b) = MvPolynomial.X b :=
    MvPolynomial.map_X σ.toRingHom b
  have heCJ (c : K) : e (algebraMap P (FractionRing P) (MvPolynomial.C c)) =
      algebraMap K J c := Subtype.ext (heC c)
  have hτp (p : P) : τ (e (algebraMap P (FractionRing P) p)) =
      e (algebraMap P (FractionRing P) (σP p)) := by
    change e (σF (e.symm (e (algebraMap P (FractionRing P) p)))) = _
    rw [e.symm_apply_apply]
    exact congrArg e (IsFractionRing.ringEquivOfRingEquiv_algebraMap σP p)
  have hτC (c : K) : τ (algebraMap K J c) = algebraMap K J (σ c) := by
    rw [← heCJ c, hτp, hσPC, heCJ]
  have hτX (b : B) : (τ (e (algebraMap P (FractionRing P) (MvPolynomial.X b))) : ℂ) =
      t b := by
    rw [hτp, hσPX]
    exact heX b
  have hc : IsAlgClosure J ℂ := (isAlgClosure_iff J ℂ).mpr ⟨Complex.isAlgClosed, haJ⟩
  let ψ : ℂ ≃+* ℂ := IsAlgClosure.equivOfEquiv ℂ ℂ τ
  have hψJ : ψ.toRingHom.comp (algebraMap J ℂ) =
      (algebraMap J ℂ).comp τ.toRingHom :=
    IsAlgClosure.equivOfEquiv_comp_algebraMap ℂ ℂ τ
  have hψK (k : K) : ψ (k : ℂ) = (σ k : ℂ) := by
    have h := RingHom.congr_fun hψJ (algebraMap K J k)
    change ψ (k : ℂ) = (τ (algebraMap K J k) : ℂ) at h
    exact h.trans (congrArg (fun j : J ↦ (j : ℂ)) (hτC k))
  have hψt (b : B) : ψ (t b) = t b := by
    have h := RingHom.congr_fun hψJ (e (algebraMap P (FractionRing P) (MvPolynomial.X b)))
    change ψ (e (algebraMap P (FractionRing P) (MvPolynomial.X b)) : ℂ) = _ at h
    rw [heX] at h
    exact h.trans (hτX b)
  refine ⟨B, t, ht, e, σP, σF, τ, ψ, he, rfl, ?_, hσPC, hσPX, rfl, ?_, rfl,
    RingHom.ext hτC, hτX, haJ, hc, hψJ, RingHom.ext hψK, hψK, hψt⟩
  · intro d p
    exact MvPolynomial.coeff_map σ.toRingHom p d
  · exact RingHom.ext (IsFractionRing.ringEquivOfRingEquiv_algebraMap σP)

theorem complex_subfield_automorphism_extension_whole_r1 (K : Subfield ℂ) (σ : K ≃+* K) :
    ∃ ψ : ℂ ≃+* ℂ, ψ.toRingHom.comp K.subtype = K.subtype.comp σ.toRingHom ∧
      ∀ k : K, ψ (k : ℂ) = (σ k : ℂ) := by
  obtain ⟨_, _, _, _, _, _, _, ψ, _, _, _, _, _, _, _, _, _, _, _, _, _, hψ, hK, _⟩ :=
    complex_extension_construction_r1 K σ
  exact ⟨ψ, hψ, hK⟩
