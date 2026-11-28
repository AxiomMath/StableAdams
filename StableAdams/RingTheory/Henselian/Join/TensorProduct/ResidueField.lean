module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import StableAdams.RingTheory.Henselian.Join.TensorProduct.FiniteFamily
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Residue-field bookkeeping for HS 6.4

* `resEquivSurj`: along a surjection, residue fields at a maximal ideal and its contraction agree
  (`Ideal.ResidueField`).
* `residueEquivIdeal`: for a local ring, `IsLocalRing.ResidueField L ≃ (maximalIdeal L).ResidueField`.
* `isSeparable_transport`: separability of an induced residue extension transports along residue
  isomorphisms compatible with surjective residue maps.
* `hs64_two`: the two-factor form of `hs64_abstract`.
-/

namespace StableAdams.HenselianJoin

open IsLocalRing
open scoped TensorProduct

universe u

/-- The residue map `S → I.ResidueField` is surjective for maximal `I`. -/
theorem algebraMap_residueField_surjective {S : Type*} [CommRing S] (I : Ideal S) [I.IsMaximal] :
    Function.Surjective (algebraMap S I.ResidueField) := by
  rw [IsScalarTower.algebraMap_eq S (S ⧸ I) I.ResidueField]
  exact (Ideal.bijective_algebraMap_quotient_residueField I).2.comp Ideal.Quotient.mk_surjective

/-- Residue fields at maximal ideals are unchanged along surjections. -/
noncomputable def resEquivSurj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (I' : Ideal R) [I'.IsPrime] (I : Ideal S) [I.IsMaximal]
    (h : I' = I.comap f) : I'.ResidueField ≃+* I.ResidueField :=
  RingEquiv.ofBijective (Ideal.ResidueField.map I' I f h)
    ⟨(Ideal.ResidueField.map I' I f h).injective, fun z => by
      obtain ⟨s, rfl⟩ := algebraMap_residueField_surjective I z
      obtain ⟨r, rfl⟩ := hf s
      exact ⟨algebraMap R I'.ResidueField r, Ideal.ResidueField.map_algebraMap _ _ _ _ r⟩⟩

theorem resEquivSurj_algebraMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) (I' : Ideal R) [I'.IsPrime] (I : Ideal S) [I.IsMaximal]
    (h : I' = I.comap f) (r : R) :
    resEquivSurj f hf I' I h (algebraMap R I'.ResidueField r) = algebraMap S I.ResidueField (f r) :=
  Ideal.ResidueField.map_algebraMap _ _ _ _ r

theorem isMaximal_of_comap_surj {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {I : Ideal S} [I.IsPrime] (h : (I.comap f).IsMaximal) :
    I.IsMaximal := by
  have := Ideal.map_comap_of_surjective f hf I
  rcases Ideal.map_eq_top_or_isMaximal_of_surjective f hf h with h1 | h1
  · exact absurd (this ▸ h1) (Ideal.IsPrime.ne_top ‹_›)
  · rwa [this] at h1

/-- For a local ring, the two residue fields agree. -/
noncomputable def residueEquivIdeal (L : Type*) [CommRing L] [IsLocalRing L] :
    ResidueField L ≃+* (maximalIdeal L).ResidueField :=
  RingEquiv.ofBijective (Ideal.Quotient.lift (maximalIdeal L)
      (algebraMap L (maximalIdeal L).ResidueField) fun x hx => by
        rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]; exact hx)
    ⟨RingHom.injective _, fun z => by
      obtain ⟨x, rfl⟩ := algebraMap_residueField_surjective (maximalIdeal L) z
      exact ⟨residue L x, Ideal.Quotient.lift_mk _ _ _⟩⟩

theorem residueEquivIdeal_residue (L : Type*) [CommRing L] [IsLocalRing L] (x : L) :
    residueEquivIdeal L (residue L x) = algebraMap L (maximalIdeal L).ResidueField x :=
  rfl

/-- **Transport of separability.** -/
theorem isSeparable_transport {R S kR kS kR' kS' : Type*} [CommRing R] [CommRing S] [Field kR]
    [Field kS] [Field kR'] [Field kS'] (g : R →+* S) (πR : R →+* kR) (πS : S →+* kS)
    (πR' : R →+* kR') (πS' : S →+* kS') (hπR : Function.Surjective πR) (i : kR →+* kS)
    (i' : kR' →+* kS') (hi : i.comp πR = πS.comp g) (hi' : i'.comp πR' = πS'.comp g)
    (eR : kR ≃+* kR') (eS : kS ≃+* kS') (heR : (eR : kR →+* kR').comp πR = πR')
    (heS : (eS : kS →+* kS').comp πS = πS') :
    (letI := i.toAlgebra; Algebra.IsSeparable kR kS) →
      (letI := i'.toAlgebra; Algebra.IsSeparable kR' kS') := by
  letI := i.toAlgebra
  letI := i'.toAlgebra
  intro h
  refine Algebra.IsSeparable.of_equiv_equiv eR eS ?_
  refine RingHom.ext fun x => ?_
  obtain ⟨r, rfl⟩ := hπR x
  change i' (eR (πR r)) = eS (i (πR r))
  have h1 := RingHom.congr_fun heR r
  have h2 := RingHom.congr_fun heS (g r)
  have h3 := RingHom.congr_fun hi r
  have h4 := RingHom.congr_fun hi' r
  simp only [RingHom.comp_apply, RingHom.coe_coe] at h1 h2 h3 h4
  rw [h1, h4, h3, h2]


section Side

/-- One side of the HS 6.4 trichotomy at a maximal ideal `m` of `S`, for a map `φ : R → S`: the
contraction is maximal and the residue extension is separable. -/
def SideSep {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (m : Ideal S) [m.IsMaximal] :
    Prop :=
  (m.comap φ).IsMaximal ∧
    letI := (Ideal.ResidueField.map _ m φ rfl).toAlgebra
    Algebra.IsSeparable (m.comap φ).ResidueField m.ResidueField

/-- **Transfer of a side along a square of surjections.** -/
theorem sideSep_transfer {R S R' S' : Type*} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (φ : R →+* S) (φ' : R' →+* S') (p : R →+* R') (q : S →+* S') (hp : Function.Surjective p)
    (hq : Function.Surjective q) (hsq : q.comp φ = φ'.comp p) (m' : Ideal S') [m'.IsMaximal] :
    haveI : (m'.comap q).IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
    SideSep φ (m'.comap q) ↔ SideSep φ' m' := by
  haveI hm : (m'.comap q).IsMaximal := Ideal.comap_isMaximal_of_surjective q hq
  set m := m'.comap q
  set n' := m'.comap φ'
  have hn : m.comap φ = n'.comap p := by
    rw [Ideal.comap_comap, Ideal.comap_comap, hsq]
  have hmax : (m.comap φ).IsMaximal ↔ n'.IsMaximal := by
    rw [hn]
    constructor
    · intro h; exact isMaximal_of_comap_surj p hp h
    · intro h; exact Ideal.comap_isMaximal_of_surjective p hp
  have hsq' : ∀ r, q (φ r) = φ' (p r) := fun r => RingHom.congr_fun hsq r
  constructor
  · rintro ⟨h1, h2⟩
    haveI := h1
    haveI : n'.IsMaximal := hmax.1 h1
    refine ⟨this, ?_⟩
    refine isSeparable_transport φ (algebraMap R (m.comap φ).ResidueField)
      (algebraMap S m.ResidueField) ((algebraMap R' n'.ResidueField).comp p)
      ((algebraMap S' m'.ResidueField).comp q) (algebraMap_residueField_surjective _)
      (Ideal.ResidueField.map _ m φ rfl) (Ideal.ResidueField.map _ m' φ' rfl) ?_ ?_
      (resEquivSurj p hp _ n' hn) (resEquivSurj q hq m m' rfl) ?_ ?_ h2
    · ext r; exact Ideal.ResidueField.map_algebraMap _ _ _ _ r
    · ext r
      simp only [RingHom.comp_apply]
      rw [Ideal.ResidueField.map_algebraMap, hsq']
    · ext r; exact resEquivSurj_algebraMap p hp _ n' hn r
    · ext s; exact resEquivSurj_algebraMap q hq m m' rfl s
  · rintro ⟨h1, h2⟩
    haveI := h1
    haveI : (m.comap φ).IsMaximal := hmax.2 h1
    refine ⟨this, ?_⟩
    refine isSeparable_transport φ ((algebraMap R' n'.ResidueField).comp p)
      ((algebraMap S' m'.ResidueField).comp q) (algebraMap R (m.comap φ).ResidueField)
      (algebraMap S m.ResidueField)
      ((algebraMap_residueField_surjective _).comp hp)
      (Ideal.ResidueField.map _ m' φ' rfl) (Ideal.ResidueField.map _ m φ rfl) ?_ ?_
      (resEquivSurj p hp _ n' hn).symm (resEquivSurj q hq m m' rfl).symm ?_ ?_ h2
    · ext r
      simp only [RingHom.comp_apply]
      rw [Ideal.ResidueField.map_algebraMap, hsq']
    · ext r; exact Ideal.ResidueField.map_algebraMap _ _ _ _ r
    · ext r
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [← resEquivSurj_algebraMap p hp _ n' hn, RingEquiv.symm_apply_apply]
    · ext s
      simp only [RingHom.comp_apply, RingHom.coe_coe]
      rw [← resEquivSurj_algebraMap q hq m m' rfl, RingEquiv.symm_apply_apply]

/-- For a local homomorphism `g : H → L` of local rings, the contraction of the maximal ideal is the
maximal ideal. -/
theorem comap_maximalIdeal_of_isLocalHom {H L : Type*} [CommRing H] [CommRing L] [IsLocalRing H]
    [IsLocalRing L] (g : H →+* L) [IsLocalHom g] : (maximalIdeal L).comap g = maximalIdeal H := by
  ext x
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff,
    isUnit_map_iff]

/-- **From the local-ring form to the ideal form** of a side. -/
theorem sideSep_of_local {H L : Type*} [CommRing H] [CommRing L] [IsLocalRing H] [IsLocalRing L]
    (g : H →+* L) [IsLocalHom g]
    (hsep : letI := (ResidueField.map g).toAlgebra
      Algebra.IsSeparable (ResidueField H) (ResidueField L)) :
    SideSep g (maximalIdeal L) := by
  have hc := comap_maximalIdeal_of_isLocalHom g
  haveI : ((maximalIdeal L).comap g).IsMaximal := by rw [hc]; infer_instance
  refine ⟨this, ?_⟩
  refine isSeparable_transport g (residue H) (residue L)
    (algebraMap H ((maximalIdeal L).comap g).ResidueField)
    (algebraMap L (maximalIdeal L).ResidueField) residue_surjective (ResidueField.map g)
    (Ideal.ResidueField.map _ _ g rfl) ?_ ?_
    ((residueEquivIdeal H).trans (resEquivSurj (RingHom.id H) Function.surjective_id _ _
      (by rw [hc]; rfl)))
    (residueEquivIdeal L) ?_ ?_ hsep
  · ext x; exact ResidueField.map_residue g x
  · ext x; exact Ideal.ResidueField.map_algebraMap _ _ _ _ x
  · ext x
    simp only [RingHom.comp_apply, RingHom.coe_coe, RingEquiv.trans_apply,
      residueEquivIdeal_residue]
    exact resEquivSurj_algebraMap (RingHom.id H) Function.surjective_id _ _ (by rw [hc]; rfl) x
  · ext x; exact residueEquivIdeal_residue L x

end Side

section Two

variable {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
  {H₁ H₂ : Type u} [CommRing H₁] [CommRing H₂] [IsDomain H₁] [IsDomain H₂] [Algebra A H₁]
  [Algebra A H₂] [HenselianLocalRing H₁] [HenselianLocalRing H₂]
  {T : Type u} [CommRing T] [Algebra A T]

/-- The "local, integral, separable residue extension" alternative. -/
def LocIntSep {H : Type u} [CommRing H] [Algebra A H] [HenselianLocalRing H] (Q : Ideal T) [Q.IsPrime]
    (hT : HenselianLocalRing (T ⧸ Q)) (f : H →ₐ[A] T) : Prop :=
  ((Ideal.Quotient.mk Q).comp (f : H →+* T)).IsIntegral ∧
    ∃ _ : IsLocalHom ((Ideal.Quotient.mk Q).comp (f : H →+* T)),
      letI := hT
      letI := (ResidueField.map ((Ideal.Quotient.mk Q).comp (f : H →+* T))).toAlgebra
      Algebra.IsSeparable (ResidueField H) (ResidueField (T ⧸ Q))

/-- **Two-factor HS 6.4 (abstract form).** -/
theorem hs64_two (h₁ : IsIndEtale A H₁) (h₂ : IsIndEtale A H₂) (f₁ : H₁ →ₐ[A] T)
    (f₂ : H₂ →ₐ[A] T) (hgen : f₁.range ⊔ f₂.range = ⊤) (Q : Ideal T) [Q.IsPrime]
    (hQ : Q.comap (algebraMap A T) = ⊥) :
    ∃ hT : HenselianLocalRing (T ⧸ Q),
      (letI := hT; IsSepClosed (ResidueField (T ⧸ Q))) ∨ LocIntSep Q hT f₁ ∨ LocIntSep Q hT f₂ := by
  let B : Bool → Type u := fun b => cond b H₁ H₂
  letI iR : ∀ b, CommRing (B b) := fun b => by
    cases b; exacts [(inferInstance : CommRing H₂), (inferInstance : CommRing H₁)]
  letI iD : ∀ b, IsDomain (B b) := fun b => by
    cases b; exacts [(inferInstance : IsDomain H₂), (inferInstance : IsDomain H₁)]
  letI iA : ∀ b, Algebra A (B b) := fun b => by
    cases b; exacts [(inferInstance : Algebra A H₂), (inferInstance : Algebra A H₁)]
  letI iH : ∀ b, HenselianLocalRing (B b) := fun b => by
    cases b; exacts [(inferInstance : HenselianLocalRing H₂),
      (inferInstance : HenselianLocalRing H₁)]
  have hB : ∀ b, IsIndEtale A (B b) := fun b => by cases b; exacts [h₂, h₁]
  let f : ∀ b, B b →ₐ[A] T := fun b => by cases b; exacts [f₂, f₁]
  have hgen' : ⨆ b, (f b).range = ⊤ := by
    rw [iSup_bool_eq]; exact hgen
  obtain ⟨hT, hcase⟩ := hs64_abstract B hB f hgen' Q hQ
  refine ⟨hT, ?_⟩
  rcases hcase with h | ⟨i, hi⟩
  · exact Or.inl h
  · cases i
    · exact Or.inr (Or.inr hi)
    · exact Or.inr (Or.inl hi)

end Two

end StableAdams.HenselianJoin
