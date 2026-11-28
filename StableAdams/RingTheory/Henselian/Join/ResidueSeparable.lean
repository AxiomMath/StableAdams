module

public import Mathlib.FieldTheory.IsSepClosed
public import StableAdams.RingTheory.Henselian.Join.EtaleImage
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.Join.LocalIntegralDichotomy
import StableAdams.RingTheory.Henselian.Join.FiniteFamily
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Separability of residue extensions (HS 6.4 (2), "separable algebraic")

`residueField_isSeparable_of_indEtImg`: let `D ⊆ Ω` be a local subring which is a union of étale
`A`-images, and `H ≤ D` a local subring containing `A` with `H → D` local.  Then the residue
field of `D` is separable over that of `H`: every residue class comes from the residue field of an
étale `A`-algebra at a prime over `p = 𝔪_H ∩ A`, which is separable over `κ(p)`.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing Localization.AtPrime

universe u

section LiftLoc

variable {R S : Type*} [CommRing R] [CommRing S] [IsLocalRing S] (g : R →+* S)

/-- The map `R_P → S` for `P = g⁻¹(𝔪_S)`. -/
noncomputable def liftLoc : Localization.AtPrime ((maximalIdeal S).comap g) →+* S :=
  IsLocalization.lift (M := ((maximalIdeal S).comap g).primeCompl) (g := g) fun s => by
    have := s.2
    by_contra h
    exact this ((mem_maximalIdeal _).2 h)

theorem liftLoc_algebraMap (r : R) :
    liftLoc g (algebraMap R (Localization.AtPrime ((maximalIdeal S).comap g)) r) = g r :=
  IsLocalization.lift_eq _ _

instance liftLoc_isLocalHom : IsLocalHom (liftLoc g) := by
  set P := (maximalIdeal S).comap g
  refine ⟨fun y hy => ?_⟩
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
  rw [IsLocalization.mk'_eq_mul_mk'_one] at hy ⊢
  rw [map_mul] at hy
  have hs : IsUnit (IsLocalization.mk' (Localization.AtPrime P) (1 : R) s) :=
    IsUnit.of_mul_eq_one (algebraMap R (Localization.AtPrime P) s)
      (by rw [IsLocalization.mk'_spec, map_one])
  refine IsUnit.mul ?_ hs
  have ha : IsUnit (liftLoc g (algebraMap R _ a)) := (IsUnit.mul_iff.1 hy).1
  rw [liftLoc_algebraMap] at ha
  have : a ∈ P.primeCompl := fun h => (mem_maximalIdeal _).1 h ha
  exact IsLocalization.map_units _ (⟨a, this⟩ : P.primeCompl)

end LiftLoc

variable {Ω : Type u} [Field Ω] {A : Subring Ω}

/-- **Residue fields of unions of étale images are separable over local subrings.** -/
theorem residueField_isSeparable_of_indEtImg {D H : Subring Ω} [IsLocalRing D] [IsLocalRing H]
    (eD : IndEtImg A D) (hHD : H ≤ D) (hA : A ≤ H) [IsLocalHom (Subring.inclusion hHD)] :
    letI := (ResidueField.map (Subring.inclusion hHD)).toAlgebra
    Algebra.IsSeparable (ResidueField H) (ResidueField D) := by
  letI alg := (ResidueField.map (Subring.inclusion hHD)).toAlgebra
  set gA : A →+* H := Subring.inclusion hA
  set p := (maximalIdeal H).comap gA
  set φ₁ := liftLoc gA
  set φD := (Subring.inclusion hHD).comp φ₁
  refine ⟨fun x => ?_⟩
  obtain ⟨d, rfl⟩ := residue_surjective x
  obtain ⟨E, _, _, _, ψ, hdψ, hψD⟩ := eD {(d : Ω)} (by simpa using d.2)
  obtain ⟨z, hz⟩ := hdψ (Finset.mem_coe.2 (Finset.mem_singleton_self (d : Ω)))
  let ρ : E →+* D :=
    { toFun := fun w => ⟨ψ w, hψD ⟨w, rfl⟩⟩
      map_one' := Subtype.ext ψ.map_one
      map_mul' := fun a b => Subtype.ext (ψ.map_mul a b)
      map_zero' := Subtype.ext ψ.map_zero
      map_add' := fun a b => Subtype.ext (ψ.map_add a b) }
  set Q := (maximalIdeal D).comap ρ
  -- `Q` lies over `p`
  have hρA : ρ.comp (algebraMap A E) = (Subring.inclusion hHD).comp gA := by
    ext a; exact congrArg Subtype.val (Subtype.ext (ψ.commutes a))
  have hQp : p = Q.comap (algebraMap A E) := by
    rw [Ideal.comap_comap, hρA, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap]
  haveI : Q.LiesOver p := ⟨hQp⟩
  letI := algebraOfLiesOver p Q
  haveI hsep : Algebra.IsSeparable p.ResidueField Q.ResidueField := inferInstance
  -- the residue map of `E_Q → D`
  have hQ' : Q = (maximalIdeal D).comap ρ := rfl
  let ρQ : Localization.AtPrime Q →+* D := liftLoc ρ
  haveI : IsLocalHom ρQ := liftLoc_isLocalHom ρ
  let σ : Q.ResidueField →+* ResidueField D := ResidueField.map ρQ
  set zbar : Q.ResidueField := residue _ (algebraMap E (Localization.AtPrime Q) z)
  have hσz : σ zbar = residue D d := by
    simp only [σ, zbar, ResidueField.map_residue]
    congr 1
    rw [show ρQ = liftLoc ρ from rfl, liftLoc_algebraMap]
    exact Subtype.ext hz
  -- compatibility of the base maps
  have hφ : ρQ.comp (algebraMap (Localization.AtPrime p) (Localization.AtPrime Q)) = φD := by
    apply IsLocalization.ringHom_ext p.primeCompl
    ext a
    simp only [RingHom.comp_apply, IsLiesOverAlgebra.algebraMap_eq,
      Localization.localRingHom_to_map]
    rw [show ρQ = liftLoc ρ from rfl, liftLoc_algebraMap, show φD = (Subring.inclusion hHD).comp φ₁
      from rfl, RingHom.comp_apply, show φ₁ = liftLoc gA from rfl, liftLoc_algebraMap]
    exact congrArg Subtype.val (congrArg (fun f : A →+* D => f a) hρA)
  have hcomp : σ.comp (algebraMap p.ResidueField Q.ResidueField) = ResidueField.map φD := by
    refine RingHom.ext fun y => ?_
    obtain ⟨y, rfl⟩ := residue_surjective y
    simp only [RingHom.comp_apply, σ, ResidueField.algebraMap_residue, ResidueField.map_residue]
    rw [← RingHom.comp_apply ρQ, hφ]
    exact (ResidueField.map_residue φD y).symm
  -- the separable minimal polynomial of `zbar`
  have hzsep := Algebra.IsSeparable.isSeparable p.ResidueField zbar
  set g := minpoly p.ResidueField zbar
  have hg1 : (g.map (ResidueField.map φ₁)).Separable := Polynomial.Separable.map hzsep
  have hroot : aeval (residue D d) (g.map (ResidueField.map φ₁)) = 0 := by
    rw [aeval_def, eval₂_map]
    have : (algebraMap (ResidueField H) (ResidueField D)).comp (ResidueField.map φ₁) =
        σ.comp (algebraMap p.ResidueField Q.ResidueField) := by
      rw [hcomp]
      exact (ResidueField.map_comp φ₁ (Subring.inclusion hHD)).symm
    rw [this, ← hσz, ← Polynomial.hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  exact hg1.of_dvd (minpoly.dvd _ _ hroot)

variable [IsAlgClosed Ω] [IsDomain A] [IsIntegrallyClosed A]

/-- **HS 6.4 at the join level, with separability**: in case (2) the residue field of the join is
a separable algebraic extension of that of some `Hᵢ`. -/
theorem hs64_join_sep (s : Finset (Subring Ω)) (hs : s.Nonempty)
    (hH : ∀ H ∈ s, HenselianLocalRing H) (he : ∀ H ∈ s, IndEtImg A H) :
    ∃ hD : HenselianLocalRing ↥(s.sup id), IndEtImg A (s.sup id) ∧
      (letI := hD; IsSepClosed (ResidueField ↥(s.sup id)) ∨
        ∃ H, ∃ hmem : H ∈ s, ∃ hle : H ≤ s.sup id, (∀ x ∈ s.sup id, IsIntegral H x) ∧
          ∃ _ : IsLocalHom (Subring.inclusion hle),
            letI := hH H hmem
            letI := (ResidueField.map (Subring.inclusion hle)).toAlgebra
            Algebra.IsIntegral (ResidueField H) (ResidueField ↥(s.sup id)) ∧
              Algebra.IsSeparable (ResidueField H) (ResidueField ↥(s.sup id))) := by
  obtain ⟨hD, eD, hcase⟩ := hs64_join s hs hH he
  refine ⟨hD, eD, ?_⟩
  letI := hD
  rcases hcase with h | ⟨H, hmem, hle, hint, hloc⟩
  · exact Or.inl h
  · right
    refine ⟨H, hmem, hle, hint, hloc, ?_⟩
    letI := hH H hmem
    letI := (ResidueField.map (Subring.inclusion hle)).toAlgebra
    exact ⟨⟨residueField_map_isIntegral _ (inclusion_isIntegral _ hint)⟩,
      residueField_isSeparable_of_indEtImg eD hle (he H hmem).le⟩

end StableAdams.HenselianJoin
