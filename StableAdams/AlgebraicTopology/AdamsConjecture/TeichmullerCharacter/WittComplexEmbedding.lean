module

public import Mathlib.RingTheory.WittVector.Frobenius
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.Matroid.Init
import Mathlib.MeasureTheory.Covering.Besicovitch
import StableAdams.FieldTheory.IsAlgClosed.ComplexAutomorphismExtension
import StableAdams.RingTheory.Localization.FractionRingExtension
import StableAdams.RingTheory.WittVector.Domain
import StableAdams.RingTheory.WittVector.ComplexEmbedding

@[expose] public section

/-!
# Witt vectors of `\overline{𝔽}_q`, Witt Frobenius and its complex extension
-/

namespace StableAdams.ArithmeticFractureSquare

variable (q : ℕ) [Fact q.Prime]

/-- The residue field `\overline{𝔽}_q`. -/
abbrev Fqbar : Type := AlgebraicClosure (ZMod q)

/-- The ring `W = W_q(\overline{𝔽}_q)` of `q`-typical Witt vectors. -/
abbrev Witt : Type := WittVector q (Fqbar q)

instance : PerfectRing (Fqbar q) q := IsAlgClosed.perfectRing _ q

instance : IsDomain (Witt q) := StableAdams.witt_integral_domain q (Fqbar q)

/-- Witt Frobenius `F : W ≃+* W`, lifting the `q`-power Frobenius of `\overline{𝔽}_q`. -/
noncomputable def wittFrobenius : Witt q ≃+* Witt q := WittVector.frobeniusEquiv q (Fqbar q)

theorem wittFrobenius_apply (w : Witt q) : wittFrobenius q w = WittVector.frobenius w := rfl

theorem wittFrobenius_symm_coeff (w : Witt q) (n : ℕ) :
    ((wittFrobenius q).symm w).coeff n = (frobeniusEquiv (Fqbar q) q).symm (w.coeff n) := by
  rfl

/-- `witt-embedding-frobenius-extension`: for every injective unital ring map `ι : W → ℂ` there is
a field automorphism `ψ` of `ℂ` with `ψ ∘ ι = ι ∘ F`. -/
theorem witt_embedding_frobenius_extension (ι : Witt q →+* ℂ) (hι : Function.Injective ι) :
    ∃ ψ : ℂ ≃+* ℂ, ψ.toRingHom.comp ι = ι.comp (wittFrobenius q).toRingHom := by
  obtain ⟨ιh, hιh, hcomp, -⟩ := fraction_map_extension_whole_r1.{0, 0}.1 (Witt q) ℂ ι hι
  obtain ⟨Fh, hFh, -⟩ :=
    fraction_map_extension_whole_r1.{0, 0, 0}.2 (Witt q) (Witt q) (wittFrobenius q)
  let K : Subfield ℂ := ιh.fieldRange
  let e : FractionRing (Witt q) ≃+* K := ιh.rangeRestrictFieldEquiv
  have he : ∀ x, (e x : ℂ) = ιh x := fun _ => rfl
  let σ : K ≃+* K := e.symm.trans (Fh.trans e)
  obtain ⟨ψ, -, hψ⟩ := complex_subfield_automorphism_extension_whole_r1 K σ
  refine ⟨ψ, RingHom.ext fun w => ?_⟩
  have hw : ι w = (e (algebraMap _ _ w) : ℂ) := by
    rw [he, ← RingHom.comp_apply, hcomp]
  have hFw : ι (wittFrobenius q w) = (e (algebraMap _ _ (wittFrobenius q w)) : ℂ) := by
    rw [he, ← RingHom.comp_apply, hcomp]
  have hFh' : Fh (algebraMap _ (FractionRing (Witt q)) w) =
      algebraMap _ _ (wittFrobenius q w) := by
    simpa using congrArg (fun f => f w) hFh
  simp only [RingHom.coe_comp, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_apply]
  rw [hw, hψ, hFw]
  simp [σ, hFh']

/-- `fracture-complex-embedding`: a chosen injective ring map `ι : W → ℂ` together with a Galois
symmetry `ψ` of `ℂ` extending the Witt Frobenius. -/
structure ComplexEmbedding where
  /-- the embedding `ι : W ⊂ ℂ` -/
  ι : Witt q →+* ℂ
  injective : Function.Injective ι
  /-- the Galois symmetry `ψ` -/
  ψ : ℂ ≃+* ℂ
  compat : ψ.toRingHom.comp ι = ι.comp (wittFrobenius q).toRingHom

/-- A complex embedding with Frobenius-extending symmetry exists. -/
theorem wittComplexEmbedding_nonempty : Nonempty (ComplexEmbedding q) := by
  obtain ⟨ι, hι⟩ := witt_complex_embedding_whole_r1 q
  obtain ⟨ψ, hψ⟩ := witt_embedding_frobenius_extension q ι hι
  exact ⟨⟨ι, hι, ψ, hψ⟩⟩

/-- The fixed choice of `ι` and `ψ` used throughout the fracture-square section. -/
noncomputable def wittComplexEmbedding : ComplexEmbedding q := (wittComplexEmbedding_nonempty q).some

namespace ComplexEmbedding

variable {q} (E : ComplexEmbedding q)

theorem ψ_ι (w : Witt q) : E.ψ (E.ι w) = E.ι (wittFrobenius q w) :=
  congrArg (fun f => f w) E.compat

end ComplexEmbedding

end StableAdams.ArithmeticFractureSquare
