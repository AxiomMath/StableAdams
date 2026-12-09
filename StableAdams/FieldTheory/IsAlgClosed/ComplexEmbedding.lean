module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Fields of at most continuum cardinality embed into `ℂ`

`nonempty_ringHom_complex_of_card_le`: every field of characteristic zero with `#K ≤ #ℂ` admits a
ring homomorphism (necessarily injective, in general not `ℂ`-linear) into `ℂ`. Proof: adjoin `#ℂ`
independent transcendentals to `K` and take the algebraic closure `L`; then `L` is an algebraically
closed field of characteristic zero with `#L = #ℂ = 𝔠 > ℵ₀`, hence `L ≃+* ℂ` (Steinitz,
`IsAlgClosed.ringEquiv_of_equiv_of_charZero`).
-/

open Cardinal

namespace StableAdams.AlgebraicPermutativeCategories

universe u

theorem nonempty_ringHom_complex_of_card_le (K : Type) [Field K] [CharZero K] (hK : #K ≤ #ℂ) :
    Nonempty (K →+* ℂ) := by
  let R := MvPolynomial ℂ K
  let F := FractionRing R
  let L := AlgebraicClosure F
  let i : K →+* L := (algebraMap F L).comp ((algebraMap R F).comp (algebraMap K R))
  have : CharZero L := RingHom.charZero_iff (i.injective) |>.1 inferInstance
  have hinj : Function.Injective fun c : ℂ => algebraMap F L (algebraMap R F (MvPolynomial.X c)) :=
    (algebraMap F L).injective.comp ((IsFractionRing.injective R F).comp (MvPolynomial.X_injective))
  have hle : #ℂ ≤ #L := Cardinal.mk_le_of_injective hinj
  have hR : #R ≤ #ℂ := by
    refine (MvPolynomial.cardinalMk_le_max).trans ?_
    have h0 : ℵ₀ ≤ #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_le_continuum
    exact max_le (max_le hK le_rfl) h0
  have hF : #F ≤ #ℂ := (IsLocalization.cardinalMk_le (L := F) (nonZeroDivisors R)).trans hR
  have hLle : #L ≤ #ℂ := by
    refine (Algebra.IsAlgebraic.cardinalMk_le_max F L).trans (max_le hF ?_)
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_le_continuum
  have heq : #L = #ℂ := le_antisymm hLle hle
  have hL0 : ℵ₀ < #L := by rw [heq, Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ) hL0 (Cardinal.eq.1 heq)
  exact ⟨e.toRingHom.comp i⟩

/-! ### Residue fields of complex schemes locally of finite type -/

section scheme

open AlgebraicGeometry CategoryTheory

lemma card_le_of_finiteType {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (h : φ.FiniteType)
    (hR : ℵ₀ ≤ #R) : #A ≤ #R := by
  let := φ.toAlgebra
  obtain ⟨n, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 h
  refine (Cardinal.mk_le_of_surjective hg).trans ((MvPolynomial.cardinalMk_le_max).trans ?_)
  refine max_le (max_le le_rfl ((Cardinal.mk_fintype _).trans_le ?_)) hR
  exact (Cardinal.natCast_lt_aleph0).le.trans hR

/-- Residue fields of a scheme locally of finite type over `ℂ` have at most continuum cardinality. -/
theorem card_residueField_le {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f] (z : X) :
    #(X.residueField z) ≤ #ℂ := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  have h0 : ℵ₀ ≤ #ℂ := by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_le_continuum
  have hΓ : #Γ(Spec (.of ℂ), ⊤) = #ℂ :=
    Cardinal.mk_congr (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.toEquiv
  have hFT := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hA : #Γ(X, U) ≤ #ℂ := (card_le_of_finiteType _ hFT (hΓ ▸ h0)).trans hΓ.le
  let := X.presheaf.algebra_section_stalk ⟨z, hzU⟩
  have := hU.isLocalization_stalk ⟨z, hzU⟩
  have hS : #(X.presheaf.stalk z) ≤ #Γ(X, U) :=
    IsLocalization.cardinalMk_le (L := X.presheaf.stalk z) (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl
  exact (Cardinal.mk_le_of_surjective (IsLocalRing.residue_surjective (R := X.presheaf.stalk z))).trans (hS.trans hA)

/-- Residue fields of a scheme over `ℂ` have characteristic zero. -/
theorem charZero_residueField {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) (z : X) : CharZero (X.residueField z) := by
  let φ : ℂ →+* X.residueField z :=
    ((X.evaluation ⊤ z trivial).hom.comp f.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom
  exact (RingHom.charZero_iff φ.injective).1 inferInstance

/-- **The retained convention, with `Ω = ℂ`**: every residue field of every scheme locally of finite
type over `ℂ` admits a ring homomorphism into `ℂ` (no `ℂ`-linearity). -/
theorem nonempty_residueField_hom_complex {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [LocallyOfFiniteType f]
    (z : X) : Nonempty (X.residueField z ⟶ CommRingCat.of ℂ) := by
  have := charZero_residueField f z
  obtain ⟨φ⟩ := nonempty_ringHom_complex_of_card_le (X.residueField z) (card_residueField_le f z)
  exact ⟨CommRingCat.ofHom φ⟩

end scheme

end StableAdams.AlgebraicPermutativeCategories
