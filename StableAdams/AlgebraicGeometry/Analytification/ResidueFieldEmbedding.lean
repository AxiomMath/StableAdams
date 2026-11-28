module

public import Mathlib.AlgebraicGeometry.ResidueField
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Atlas
import Mathlib.Algebra.MvPolynomial.Cardinal
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.Localization.Cardinality
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.Analytification.Connected.PathComponents
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Residue fields of complex schemes locally of finite type embed into `ℂ`

* **`residueField_hom_complex`**: for `s : X ⟶ Spec ℂ` locally of finite type, every residue field
  `κ(z)` admits a ring map to `ℂ`. It has cardinality `#ℂ`: it is a quotient of a localization of a
  finitely generated `ℂ`-algebra and contains `ℂ`. Its algebraic closure is therefore an uncountable
  algebraically closed field of characteristic zero of cardinality `#ℂ`, hence isomorphic to `ℂ`
  (Steinitz, `IsAlgClosed.ringEquiv_of_equiv_of_charZero`). The map is not `ℂ`-linear at
  non-closed points.
* `hres_of_lft`: the residue premise used throughout the comparison theorems, for every complex
  scheme locally of finite type.
* `exists_complexPoint`: a nonempty complex scheme locally of finite type has a complex point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial Cardinal

namespace StableAdams.EtaleHomotopyType

namespace Generality

open StableAdams.AlgebraicPermutativeCategories

/-- **Every residue field of a complex scheme locally of finite type admits a map to `ℂ`.** -/
theorem residueField_hom_complex {X : Scheme.{0}} (s : X ⟶ SpecC) [LocallyOfFiniteType s] (z : X) :
    Nonempty (X.residueField z ⟶ CommRingCat.of ℂ) := by
  obtain ⟨U, hU, hzU, -⟩ := exists_isAffineOpen_mem_and_subset (show z ∈ (⊤ : X.Opens) from trivial)
  have haleph : ℵ₀ ≤ #ℂ := (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum).le
  let _ := secAlg s U
  have hft : Algebra.FiniteType ℂ Γ(X, U) := finiteType_chart s hU
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 hft
  have h1 : #Γ(X, U) ≤ #ℂ := by
    refine (Cardinal.mk_le_of_surjective hf).trans (MvPolynomial.cardinalMk_le_max.trans ?_)
    refine max_le (max_le le_rfl ?_) haleph
    exact Cardinal.mk_le_aleph0.trans haleph
  let _ := X.presheaf.algebra_section_stalk (⟨z, hzU⟩ : U)
  have := hU.isLocalization_stalk ⟨z, hzU⟩
  have h2 : #(X.presheaf.stalk ((⟨z, hzU⟩ : U) : X)) ≤ #Γ(X, U) :=
    IsLocalization.cardinalMk_le (hU.primeIdealOf ⟨z, hzU⟩).asIdeal.primeCompl
  have h3 : #(X.residueField z) ≤ #(X.presheaf.stalk z) :=
    Cardinal.mk_le_of_surjective (X.residue_surjective z)
  let φ : ℂ →+* X.residueField z := (coef s U ≫ X.presheaf.germ U z hzU ≫ X.residue z).hom
  have hφ : Function.Injective φ := φ.injective
  have h4 : #ℂ ≤ #(X.residueField z) := Cardinal.mk_le_of_injective hφ
  letI : Algebra ℂ (X.residueField z) := φ.toAlgebra
  haveI : CharZero (X.residueField z) := charZero_of_injective_algebraMap hφ
  have hκ : #(X.residueField z) = #ℂ := le_antisymm (h3.trans (h2.trans h1)) h4
  let L := AlgebraicClosure (X.residueField z)
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap (X.residueField z) L).injective
  have h5 : #L ≤ max #(X.residueField z) ℵ₀ := Algebra.IsAlgebraic.cardinalMk_le_max (X.residueField z) L
  have h6 : #(X.residueField z) ≤ #L := Cardinal.mk_le_of_injective (algebraMap (X.residueField z) L).injective
  have hL : #L = #ℂ := le_antisymm (h5.trans (max_le hκ.le haleph)) (hκ ▸ h6)
  have hLa : ℵ₀ < #L := hL ▸ (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := L) (L := ℂ) hLa (Cardinal.eq.1 hL)
  exact ⟨CommRingCat.ofHom ((e : L →+* ℂ).comp (algebraMap (X.residueField z) L))⟩

/-- The residue premise for a complex scheme locally of finite type. -/
theorem hres_of_lft (Y : Over SpecC) [LocallyOfFiniteType Y.hom] :
    ∀ z : Y.left, Nonempty (Y.left.residueField z ⟶ CommRingCat.of ℂ) :=
  residueField_hom_complex Y.hom

/-- **A complex point of a nonempty complex scheme locally of finite type.** -/
theorem exists_complexPoint (Y : Over SpecC) [LocallyOfFiniteType Y.hom] [Nonempty Y.left] :
    ∃ x : SpecC ⟶ Y.left, x ≫ Y.hom = 𝟙 _ := by
  obtain ⟨x, -⟩ := exists_pt_mem_of_isLocallyClosed Y.hom (Z := Set.univ) Set.univ_nonempty
    isClosed_univ.isLocallyClosed
  exact ⟨x.1, x.2⟩

end Generality

end StableAdams.EtaleHomotopyType
