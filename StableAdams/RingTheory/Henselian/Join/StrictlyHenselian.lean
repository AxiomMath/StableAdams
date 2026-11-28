module

public import Mathlib.FieldTheory.IsSepClosed
public import StableAdams.RingTheory.Henselian.Join.Approximation
public import StableAdams.RingTheory.Henselian.Join.HenselianLocalRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.RingTheory.Henselian.Join.LocalIntegralDichotomy
import StableAdams.RingTheory.Henselian.Join.SeparablyClosedCriterion
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Artin's strictness theorem for joins (HS 6.1, second clause): the data form

`isSepClosed_residueField_of_data`: let `Ω` be algebraically closed, `D ⊆ C` local subrings of `Ω`
with `C` integral over `D`, `C₁, C₂ ⊆ C` local subrings, and `A ⊆ Hᵢ ⊆ D ∩ Cᵢ` subrings with `Cᵢ`
integral over `Hᵢ`. Assume that monic polynomials of positive degree have roots in `C`, `C₁` and
`C₂`, that `C` contains every element of `Ω` integral over `A`, that every element of `C` is
`a / (s₁ s₂)` with `a, sᵢ` integral over `A` and `sᵢ⁻¹ ∈ Cᵢ`, and that some `m ∈ D` lies in the
maximal ideal of `C₁` with `1 - m` in the maximal ideal of `C₂`. Then the residue field of `D` is
separably closed.

The proof instantiates `isSepClosed_of_core` with `κ` the residue field of `C`, and `A₀, Rᵢ, Lᵢ`
the images of `A, Hᵢ, Cᵢ` in `κ`. For a join `D = [H₁, H₂]`, the elements of the integral closure
of `D` are fractions `a / (s₁ s₂)` with `a, sᵢ ∈ Ā` and `sᵢ ∉ p̄ᵢ` (`intClosure_join_rep`).
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u v

/-- **Roots lift from root-closed rings**: if every monic polynomial of positive degree over `R`
has a root in `R`, then every root in a field `K` of the image of a monic `f` comes from `R`. -/
theorem exists_eq_of_root {R : Type u} [CommRing R] [Nontrivial R] (hR : ∀ n, 0 < n → HasRootsOfDegree n R)
    {K : Type v} [Field K] (φ : R →+* K) :
    ∀ (n : ℕ) (f : R[X]), f.Monic → f.natDegree = n → ∀ x : K, (f.map φ).eval x = 0 →
      ∃ r, φ r = x := by
  intro n
  induction n with
  | zero =>
    intro f hf hd x hx
    rw [eq_one_of_monic_natDegree_zero hf hd, Polynomial.map_one, eval_one] at hx
    exact absurd hx one_ne_zero
  | succ n ih =>
    intro f hf hd x hx
    obtain ⟨r₀, hr₀⟩ := hR (n + 1) (Nat.succ_pos n) f hf hd
    have hfac := (mul_divByMonic_eq_iff_isRoot (p := f) (a := r₀)).2 hr₀
    set g := f /ₘ (X - C r₀)
    have hg : g.Monic := (monic_X_sub_C r₀).of_mul_monic_left (by rw [hfac]; exact hf)
    have hgd : g.natDegree = n := by
      rw [natDegree_divByMonic f (monic_X_sub_C r₀), hd, natDegree_X_sub_C]; rfl
    rw [← hfac, Polynomial.map_mul, eval_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · refine ⟨r₀, ?_⟩
      simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at h
      exact (sub_eq_zero.1 h).symm
    · exact ih g hg hgd x h

/-- Separable closedness transfers along ring isomorphisms. -/
theorem IsSepClosed.of_ringEquiv' {K K' : Type*} [Field K] [Field K'] (e : K ≃+* K')
    [IsSepClosed K] : IsSepClosed K' := by
  refine IsSepClosed.of_exists_root _ fun p hpm hpi hps => ?_
  set q := p.map (e.symm : K' →+* K)
  have hq : q.Separable := hps.map
  have hqd : q.degree ≠ 0 := by
    rw [degree_map]; exact (degree_pos_of_irreducible hpi).ne'
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root q hqd hq
  refine ⟨e x, ?_⟩
  have : (q.map (e : K →+* K')) = p := by
    rw [Polynomial.map_map]
    simp [q]
  rw [← this, eval_map]
  change eval₂ (e : K →+* K') ((e : K →+* K') x) q = 0
  rw [eval₂_at_apply, hx.eq_zero, map_zero]

section Data

variable {Ω : Type u} [Field Ω]

/-- The image in the residue field of `C` of a subring `S ≤ C`. -/
noncomputable abbrev img (C : Subring Ω) [IsLocalRing C] {S : Subring Ω} (h : S ≤ C) : Subring (ResidueField C) :=
  ((residue C).comp (Subring.inclusion h)).range

theorem mem_img {C : Subring Ω} [IsLocalRing C] {S : Subring Ω} (h : S ≤ C) {y : ResidueField C} :
    y ∈ img C h ↔ ∃ x, ∃ hx : x ∈ S, residue C ⟨x, h hx⟩ = y := by
  constructor
  · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

theorem img_mono {C : Subring Ω} [IsLocalRing C] {S T : Subring Ω} (hS : S ≤ C) (hT : T ≤ C)
    (h : S ≤ T) : img C hS ≤ img C hT := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_img hS).1 hy
  exact (mem_img hT).2 ⟨x, h hx, rfl⟩

instance img_isLocalRing (C : Subring Ω) [IsLocalRing C] {S : Subring Ω} [IsLocalRing S]
    (h : S ≤ C) : IsLocalRing (img C h) := by
  haveI : Nontrivial (img C h) := ⟨⟨0, 1, fun e => zero_ne_one (congrArg Subtype.val e)⟩⟩
  exact IsLocalRing.of_surjective' _ ((residue C).comp (Subring.inclusion h)).rangeRestrict_surjective

/-- Integrality transfers to images. -/
theorem img_isIntegral (C : Subring Ω) [IsLocalRing C] {S T : Subring Ω} (hS : S ≤ C) (hT : T ≤ C)
    (hint : ∀ x ∈ T, IsIntegral S x) : ∀ y ∈ img C hT, IsIntegral (img C hS) y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (mem_img hT).1 hy
  obtain ⟨p, hpm, hp⟩ := hint x hx
  let φ : S →+* img C hS := ((residue C).comp (Subring.inclusion hS)).rangeRestrict
  refine ⟨p.map φ, hpm.map _, ?_⟩
  rw [eval₂_map]
  have hcomp : (algebraMap (img C hS) (ResidueField C)).comp φ =
      (residue C).comp (Subring.inclusion hS) := by
    ext; rfl
  have hp' : eval₂ (Subring.inclusion hS) (⟨x, hT hx⟩ : C) p = 0 := by
    apply Subtype.val_injective
    rw [ZeroMemClass.coe_zero, ← hp]
    exact (Polynomial.hom_eval₂ p (Subring.inclusion hS) C.subtype ⟨x, hT hx⟩)
  rw [hcomp]
  have := Polynomial.hom_eval₂ p (Subring.inclusion hS) (residue C) ⟨x, hT hx⟩
  rw [hp', map_zero] at this
  exact this.symm

/-- Images of root-closed local subrings are integrally closed in the residue field. -/
theorem img_integrallyClosed (C : Subring Ω) [IsLocalRing C] {S : Subring Ω} (h : S ≤ C)
    (hroot : ∀ n, 0 < n → HasRootsOfDegree n S) {y : ResidueField C}
    (hy : IsIntegral (img C h) y) : y ∈ img C h := by
  haveI : Nontrivial S := ⟨⟨0, 1, fun e => zero_ne_one (congrArg Subtype.val e)⟩⟩
  obtain ⟨f, hfm, hf⟩ := hy
  let φ : S →+* img C h := ((residue C).comp (Subring.inclusion h)).rangeRestrict
  obtain ⟨F, hF, hFd, hFm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective ((residue C).comp (Subring.inclusion h)).rangeRestrict_surjective f)
    hfm
  obtain ⟨r, hr⟩ := exists_eq_of_root hroot ((residue C).comp (Subring.inclusion h)) _ F hFm rfl y
    (by
      have : F.map ((residue C).comp (Subring.inclusion h)) = f.map (algebraMap (img C h) _) := by
        rw [← hF, Polynomial.map_map]; rfl
      rw [this, eval_map, ← aeval_def]; exact hf)
  exact ⟨r, hr⟩

/-- Integrality of one element transfers to its residue. -/
theorem img_isIntegral_elem (C : Subring Ω) [IsLocalRing C] {S : Subring Ω} (hS : S ≤ C) {x : Ω}
    (hx : x ∈ C) (hint : IsIntegral S x) : IsIntegral (img C hS) (residue C ⟨x, hx⟩) := by
  obtain ⟨p, hpm, hp⟩ := hint
  let φ : S →+* img C hS := ((residue C).comp (Subring.inclusion hS)).rangeRestrict
  refine ⟨p.map φ, hpm.map _, ?_⟩
  rw [eval₂_map]
  have hcomp : (algebraMap (img C hS) (ResidueField C)).comp φ =
      (residue C).comp (Subring.inclusion hS) := by
    ext; rfl
  have hp' : eval₂ (Subring.inclusion hS) (⟨x, hx⟩ : C) p = 0 := by
    apply Subtype.val_injective
    rw [ZeroMemClass.coe_zero, ← hp]
    exact (Polynomial.hom_eval₂ p (Subring.inclusion hS) C.subtype ⟨x, hx⟩)
  rw [hcomp]
  have := Polynomial.hom_eval₂ p (Subring.inclusion hS) (residue C) ⟨x, hx⟩
  rw [hp', map_zero] at this
  exact this.symm

/-- Nonunits of a local subring `S ≤ C` give elements of the maximal ideal of the image. -/
theorem isMax_img (C : Subring Ω) [IsLocalRing C] {S : Subring Ω} [IsLocalRing S] (hS : S ≤ C)
    {m : Ω} (hm : m ∈ S) (hnu : ∀ y ∈ S, m * y ≠ 1) :
    IsMax (img C hS) (residue C ⟨m, hS hm⟩) := by
  refine ⟨(mem_img hS).2 ⟨m, hm, rfl⟩, (mem_maximalIdeal _).2 fun hu => ?_⟩
  obtain ⟨⟨z, hz⟩, hz1⟩ := isUnit_iff_exists_inv.1 hu
  obtain ⟨y, hy, rfl⟩ := (mem_img hS).1 hz
  have h1 : residue C (⟨m, hS hm⟩ * ⟨y, hS hy⟩) = 1 := congrArg Subtype.val hz1
  -- `m y` is a nonunit of `S`, so `1 - m y` is a unit of `S`, hence of `C`
  have hnon : (⟨m * y, S.mul_mem hm hy⟩ : S) ∈ nonunits S := fun hu' => by
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu'
    exact hnu (y * w) (S.mul_mem hy w.2) (by
      have := congrArg Subtype.val hw; simp only [Subring.coe_mul, Subring.coe_one] at this
      rw [← mul_assoc]; exact this)
  have hu1 := isUnit_one_sub_self_of_mem_nonunits _ hnon
  have hu2 : IsUnit (Subring.inclusion hS (1 - ⟨m * y, S.mul_mem hm hy⟩)) := hu1.map _
  have : residue C (Subring.inclusion hS (1 - ⟨m * y, S.mul_mem hm hy⟩)) = 0 := by
    rw [map_sub, map_one, map_sub, map_one]
    have e : Subring.inclusion hS ⟨m * y, S.mul_mem hm hy⟩ = ⟨m, hS hm⟩ * ⟨y, hS hy⟩ := rfl
    rw [e, h1, sub_self]
  exact (residue_ne_zero_iff_isUnit _).2 hu2 this

/-- The residue field of a local ring all of whose monic polynomials have roots is
algebraically closed. -/
theorem isAlgClosed_residueField (C : Type u) [CommRing C] [IsLocalRing C]
    (hroot : ∀ n, 0 < n → HasRootsOfDegree n C) : IsAlgClosed (ResidueField C) := by
  refine IsAlgClosed.of_exists_root _ fun p hpm hpi => ?_
  obtain ⟨q, hq, hqd, hqm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective IsLocalRing.residue_surjective p) hpm
  have hpd : 0 < p.natDegree := natDegree_pos_iff_degree_pos.2 (degree_pos_of_irreducible hpi)
  obtain ⟨r, hr⟩ := hroot _ (hqd ▸ hpd) q hqm rfl
  refine ⟨residue C r, ?_⟩
  rw [← hq, eval_map, eval₂_at_apply, hr.eq_zero, map_zero]

variable [IsAlgClosed Ω]

/-- **The strictness theorem, data form.** -/
theorem isSepClosed_residueField_of_data (A D C C₁ C₂ H₁ H₂ : Subring Ω) [IsLocalRing D]
    [IsLocalRing C] [IsLocalRing C₁] [IsLocalRing C₂]
    (hDC : D ≤ C) (hC₁ : C₁ ≤ C) (hC₂ : C₂ ≤ C) (hH₁ : H₁ ≤ C₁) (hH₂ : H₂ ≤ C₂)
    (hHD₁ : H₁ ≤ D) (hHD₂ : H₂ ≤ D) (hA₁ : A ≤ H₁) (hA₂ : A ≤ H₂)
    (hroot : ∀ n, 0 < n → HasRootsOfDegree n C) (hroot₁ : ∀ n, 0 < n → HasRootsOfDegree n C₁)
    (hroot₂ : ∀ n, 0 < n → HasRootsOfDegree n C₂)
    (hint₁ : ∀ x ∈ C₁, IsIntegral H₁ x) (hint₂ : ∀ x ∈ C₂, IsIntegral H₂ x)
    (hintD : ∀ x ∈ C, IsIntegral D x) (hĀC : ∀ a : Ω, IsIntegral A a → a ∈ C)
    (hRep : ∀ c ∈ C, ∃ a s₁ s₂ : Ω, IsIntegral A a ∧ IsIntegral A s₁ ∧ IsIntegral A s₂ ∧
      s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁⁻¹ ∈ C₁ ∧ s₂⁻¹ ∈ C₂ ∧ c = a / (s₁ * s₂))
    {m : Ω} (hmD : m ∈ D) (hm₁ : m ∈ C₁) (hm₁' : ∀ y ∈ C₁, m * y ≠ 1) (hm₂ : 1 - m ∈ C₂)
    (hm₂' : ∀ y ∈ C₂, (1 - m) * y ≠ 1) : IsSepClosed (ResidueField D) := by
  haveI := isAlgClosed_residueField C hroot
  have hAC : A ≤ C := hA₁.trans (hH₁.trans hC₁)
  set A₀ := img C hAC
  set L₁ := img C hC₁
  set L₂ := img C hC₂
  set R₁ := img C (hH₁.trans hC₁)
  set R₂ := img C (hH₂.trans hC₂)
  have hLic₁ : ∀ x, IsIntegral L₁ x → x ∈ L₁ := fun x hx => img_integrallyClosed C hC₁ hroot₁ hx
  have hLic₂ : ∀ x, IsIntegral L₂ x → x ∈ L₂ := fun x hx => img_integrallyClosed C hC₂ hroot₂ hx
  have hA₀L₁ : A₀ ≤ L₁ := img_mono _ _ (hA₁.trans hH₁)
  have hA₀L₂ : A₀ ≤ L₂ := img_mono _ _ (hA₂.trans hH₂)
  have hBL₁ : ∀ b ∈ intClosure A₀, b ∈ L₁ := fun b hb => hLic₁ _ (isIntegral_mono hA₀L₁ hb)
  have hBL₂ : ∀ b ∈ intClosure A₀, b ∈ L₂ := fun b hb => hLic₂ _ (isIntegral_mono hA₀L₂ hb)
  have hRL₁ := img_isIntegral C (hH₁.trans hC₁) hC₁ hint₁
  have hRL₂ := img_isIntegral C (hH₂.trans hC₂) hC₂ hint₂
  have hRle₁ : R₁ ≤ L₁ := img_mono _ _ hH₁
  have hRle₂ : R₂ ≤ L₂ := img_mono _ _ hH₂
  -- `D → C` is local
  have hloc : IsLocalHom (Subring.inclusion hDC) :=
    (inclusion_isIntegral hDC hintD).isLocalHom (Subring.inclusion_injective _)
  -- the subfield `k = image of D`
  let k : Subfield (ResidueField C) :=
    { img C hDC with
      inv_mem' := by
        intro y hy
        obtain ⟨d, hd, rfl⟩ := (mem_img hDC).1 hy
        by_cases h0 : residue C ⟨d, hDC hd⟩ = 0
        · rw [h0, inv_zero]; exact (img C hDC).zero_mem
        · have hu : IsUnit (Subring.inclusion hDC ⟨d, hd⟩) := (residue_ne_zero_iff_isUnit _).1 h0
          have hu' : IsUnit (⟨d, hd⟩ : D) := isUnit_of_map_unit _ _ hu
          obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu'
          refine (mem_img hDC).2 ⟨w, w.2, ?_⟩
          symm
          apply inv_eq_of_mul_eq_one_right
          rw [← map_mul]
          have : (⟨d, hDC hd⟩ : C) * ⟨w, hDC w.2⟩ = 1 := by
            apply Subtype.ext
            have := congrArg (fun z : D => (z : Ω)) hw
            simpa using this
          rw [this, map_one] }
  have hkmem : ∀ {y}, y ∈ img C hDC → y ∈ k := fun h => h
  have hAk : ∀ a ∈ A₀, a ∈ k := fun a ha => hkmem (img_mono _ _ (hA₁.trans hHD₁) ha)
  have hRk₁ : ∀ r ∈ R₁, r ∈ k := fun r hr => hkmem (img_mono _ _ hHD₁ hr)
  have hRk₂ : ∀ r ∈ R₂, r ∈ k := fun r hr => hkmem (img_mono _ _ hHD₂ hr)
  -- (C1)
  have hC1 : ∀ x : ResidueField C, ∃ b σ₁ σ₂ : ResidueField C, b ∈ intClosure A₀ ∧
      σ₁ ∈ intClosure A₀ ∧ σ₂ ∈ intClosure A₀ ∧ σ₁ ≠ 0 ∧ σ₂ ≠ 0 ∧ σ₁⁻¹ ∈ L₁ ∧ σ₂⁻¹ ∈ L₂ ∧
        x = b / (σ₁ * σ₂) := by
    intro x
    obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective x
    obtain ⟨a, s₁, s₂, ha, hs₁, hs₂, h₁0, h₂0, h₁i, h₂i, hc⟩ := hRep c c.2
    have haC := hĀC a ha
    have h₁C := hĀC s₁ hs₁
    have h₂C := hĀC s₂ hs₂
    have hinv : ∀ {s : Ω} (hsC : s ∈ C) (hs0 : s ≠ 0) (hsi : s⁻¹ ∈ C),
        residue C ⟨s, hsC⟩ * residue C ⟨s⁻¹, hsi⟩ = 1 := fun hsC hs0 hsi => by
      rw [← map_mul]
      have : (⟨_, hsC⟩ : C) * ⟨_, hsi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hs0)
      rw [this, map_one]
    have e₁ := hinv h₁C h₁0 (hC₁ h₁i)
    have e₂ := hinv h₂C h₂0 (hC₂ h₂i)
    refine ⟨residue C ⟨a, haC⟩, residue C ⟨s₁, h₁C⟩, residue C ⟨s₂, h₂C⟩,
      img_isIntegral_elem C hAC haC ha, img_isIntegral_elem C hAC h₁C hs₁,
      img_isIntegral_elem C hAC h₂C hs₂, left_ne_zero_of_mul_eq_one e₁,
      left_ne_zero_of_mul_eq_one e₂, ?_, ?_, ?_⟩
    · rw [inv_eq_of_mul_eq_one_right e₁]; exact (mem_img hC₁).2 ⟨_, h₁i, rfl⟩
    · rw [inv_eq_of_mul_eq_one_right e₂]; exact (mem_img hC₂).2 ⟨_, h₂i, rfl⟩
    · have hcs : c * (⟨s₁, h₁C⟩ * ⟨s₂, h₂C⟩) = ⟨a, haC⟩ := by
        apply Subtype.ext
        simp only [Subring.coe_mul]
        rw [hc]; field_simp
      have := congrArg (residue C) hcs
      rw [map_mul, map_mul] at this
      rw [← this]
      field_simp [left_ne_zero_of_mul_eq_one e₁, left_ne_zero_of_mul_eq_one e₂]
  -- `μ`
  have hμ₁ := isMax_img C hC₁ hm₁ hm₁'
  have hμ₂ := isMax_img C hC₂ hm₂ hm₂'
  have hμeq : residue C ⟨1 - m, hC₂ hm₂⟩ = 1 - residue C ⟨m, hC₁ hm₁⟩ := by
    rw [← map_one (residue C), ← map_sub]; rfl
  rw [hμeq] at hμ₂
  have hμk : residue C ⟨m, hC₁ hm₁⟩ ∈ k := hkmem ((mem_img hDC).2 ⟨m, hmD, rfl⟩)
  haveI : IsSepClosed k := isSepClosed_of_core L₁ L₂ hLic₁ hLic₂ hBL₁ hBL₂ R₁ R₂ hRL₁ hRL₂
    hRle₁ hRle₂ hC1 k hAk hRk₁ hRk₂ hμk hμ₁ hμ₂
  -- transfer to the residue field of `D`
  let f : ResidueField D →+* ResidueField C := ResidueField.map (Subring.inclusion hDC)
  have hfk : ∀ y, f y ∈ k := by
    intro y
    obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective y
    exact hkmem ((mem_img hDC).2 ⟨d, d.2, by simp [f, ResidueField.map_residue]; rfl⟩)
  let g : ResidueField D →+* k := f.codRestrict k hfk
  have hg : Function.Bijective g := by
    refine ⟨fun x y h => f.injective (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨d, hd, hdy⟩ := (mem_img hDC).1 y.2
    refine ⟨residue D ⟨d, hd⟩, Subtype.ext ?_⟩
    simp only [g, RingHom.codRestrict_apply, f, ResidueField.map_residue]
    exact hdy
  exact IsSepClosed.of_ringEquiv' (RingEquiv.ofBijective g hg).symm

end Data

section Join

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]

variable (A H₁ H₂ : Subring Ω) [HenselianLocalRing H₁] [HenselianLocalRing H₂] (h₁ : A ≤ H₁)
  (h₂ : A ≤ H₂) (hl₁ : H₁ ≤ locAt (intClosure A) (contrPrime H₁ h₁))
  (hl₂ : H₂ ≤ locAt (intClosure A) (contrPrime H₂ h₂))

include hl₁ hl₂ in
/-- Elements of the integral closure of the join are fractions `a / (s₁ s₂)` with `a, sᵢ ∈ Ā`,
`sᵢ ∉ p̄ᵢ`. -/
theorem intClosure_join_rep {c : Ω} (hc : c ∈ intClosure (H₁ ⊔ H₂)) :
    ∃ a s₁ s₂ : intClosure A, s₁ ∉ contrPrime H₁ h₁ ∧ s₂ ∉ contrPrime H₂ h₂ ∧
      c = a * ((s₁ : Ω) * s₂)⁻¹ := by
  obtain ⟨P, hPd⟩ : ∃ P : Bool → Ideal (intClosure A),
      P = fun b => Bool.rec (contrPrime H₂ h₂) (contrPrime H₁ h₁) b := ⟨_, rfl⟩
  have hP : ∀ b, (P b).IsPrime := fun b => by subst hPd; cases b <;> exact contrPrime.isPrime _ _
  haveI : ∀ b, (P b).IsPrime := hP
  have hPt : P true = contrPrime H₁ h₁ := by rw [hPd]
  have hPf : P false = contrPrime H₂ h₂ := by rw [hPd]
  have h0 := complSup_ne_zero (intClosure A) P
  have hDL : H₁ ⊔ H₂ ≤ locSub (intClosure A) (complSup P) := sup_le
    (hl₁.trans ((locAt_congr _ hPt).symm.le.trans (locAt_le_locSub (intClosure A) P true)))
    (hl₂.trans ((locAt_congr _ hPf).symm.le.trans (locAt_le_locSub (intClosure A) P false)))
  have hcL : c ∈ locSub (intClosure A) (complSup P) :=
    mem_locSub_of_isIntegral A _ h0 (isIntegral_mono hDL hc)
  obtain ⟨a, s, hs, rfl⟩ := (mem_locSub_iff _ h0 c).1 hcL
  have hs' : s ∈ (P true).primeCompl ⊔ (P false).primeCompl := by
    have : complSup P = (P true).primeCompl ⊔ (P false).primeCompl := by
      rw [complSup, iSup_bool_eq]
    rw [← this]; exact hs
  obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Submonoid.mem_sup.1 hs'
  refine ⟨a, s₁, s₂, ?_, ?_, by simp⟩
  · rw [← hPt]; exact hs₁
  · rw [← hPf]; exact hs₂

end Join

end StableAdams.HenselianJoin
