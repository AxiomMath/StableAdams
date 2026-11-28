module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.Unramified.LocalStructure
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Factorization lifting over henselian local rings

* `StandardEtalePair.exists_hasMap_residue_eq`, `Algebra.Etale.exists_algHom_residue_comp`:
  Hensel lifting of points of standard étale and étale algebras that is compatible with the given
  residue-field point.
* **`HenselianLocalRing.exists_factorization`**: over a henselian local ring, coprime monic
  factorizations over the residue field lift to coprime monic factorizations. The étale algebra
  realizing the factorization (Mathlib's `UniversalFactorizationRing`, Stacks 00UH) has a section
  through the residue point.
-/

noncomputable section

universe u

open Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

/-- Hensel lifting of points of standard étale pairs, compatible with the residue point. -/
theorem StandardEtalePair.exists_hasMap_residue_eq (P : StandardEtalePair R)
    (y : ResidueField R) (hy : P.HasMap y) : ∃ x : R, P.HasMap x ∧ residue R x = y := by
  have hev : ∀ (a : R) (q : R[X]), aeval (residue R a) q = residue R (eval a q) := fun a q =>
    aeval_algebraMap_apply_eq_algebraMap_eval (A := ResidueField R) a q
  have hU : ∀ r : R, IsUnit (residue R r) → IsUnit r := fun r h =>
    (residue_ne_zero_iff_isUnit r).mp h.ne_zero
  have hself : ∀ (a : R) (q : R[X]), aeval a q = eval a q := fun a q => by
    rw [aeval_def, Algebra.algebraMap_self, eval₂_id]
  obtain ⟨a₀, rfl⟩ := residue_surjective y
  have h0 : eval a₀ P.f ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← hev]; exact hy.1
  have h1 : IsUnit (eval a₀ (derivative P.f)) := by
    have := hy.isUnit_derivative_f
    rw [hev] at this
    exact hU _ this
  obtain ⟨a, ha, haa₀⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₀ h0 h1
  have e : residue R a = residue R a₀ := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]; exact haa₀
  refine ⟨a, ⟨(hself a P.f).trans ha, ?_⟩, e⟩
  have hu := hy.2
  rw [← e, hev] at hu
  rw [hself]
  exact hU _ hu

/-- **Sections of étale algebras through a residue point.** -/
theorem Algebra.Etale.exists_algHom_residue_comp {S : Type u} [CommRing S] [Algebra R S]
    [Algebra.Etale R S] (φ : S →ₐ[R] ResidueField R) :
    ∃ σ : S →ₐ[R] R, (Algebra.ofId R (ResidueField R)).comp σ = φ := by
  let Q := RingHom.ker φ.toRingHom
  have : Q.IsPrime := RingHom.ker_isPrime _
  obtain ⟨f, hfQ, hst⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) Q
  have hfu : IsUnit (φ f) := by
    rw [isUnit_iff_ne_zero]
    exact fun h => hfQ h
  let φf : Localization.Away f →ₐ[R] ResidueField R :=
    { IsLocalization.Away.lift f hfu with
      commutes' := fun r => by
        change (IsLocalization.Away.lift f hfu) (algebraMap R (Localization.Away f) r) = _
        rw [IsScalarTower.algebraMap_apply R S (Localization.Away f), IsLocalization.Away.lift_eq]
        exact φ.commutes r }
  have hφf : φf.comp (IsScalarTower.toAlgHom R S (Localization.Away f)) = φ := by
    ext s
    change IsLocalization.Away.lift f hfu (algebraMap S (Localization.Away f) s) = φ s
    rw [IsLocalization.Away.lift_eq]; rfl
  obtain ⟨P⟩ := hst.nonempty_standardEtalePresentation
  obtain ⟨x, hx, hxr⟩ := StandardEtalePair.exists_hasMap_residue_eq P.P _ (P.hasMap.map φf)
  refine ⟨((P.P.lift x hx).comp P.equivRing.toAlgHom).comp
    (IsScalarTower.toAlgHom R S (Localization.Away f)), ?_⟩
  rw [← hφf, ← AlgHom.comp_assoc]
  congr 1
  apply P.hom_ext
  change residue R (P.P.lift x hx (P.equivRing P.x)) = φf P.x
  rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X, hxr]

/-- The residue field of a local ring is the residue field of its maximal ideal. -/
def residueFieldEquiv (R : Type u) [CommRing R] [IsLocalRing R] :
    ResidueField R ≃+* (maximalIdeal R).ResidueField :=
  RingEquiv.ofBijective (algebraMap (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField)
    (Ideal.bijective_algebraMap_quotient_residueField (maximalIdeal R))

omit [HenselianLocalRing R] in
lemma residueFieldEquiv_residue [IsLocalRing R] (r : R) :
    residueFieldEquiv R (residue R r) = algebraMap R (maximalIdeal R).ResidueField r := by
  rw [IsScalarTower.algebraMap_apply R (R ⧸ maximalIdeal R) (maximalIdeal R).ResidueField]
  rfl

/-- **Lifting coprime factorizations over henselian local rings.** -/
theorem HenselianLocalRing.exists_factorization (p : R[X]) (hp : p.Monic)
    (f g : (ResidueField R)[X]) (hf : f.Monic) (hg : g.Monic) (H : p.map (residue R) = f * g)
    (hfg : IsCoprime f g) :
    ∃ f' g' : R[X], f'.Monic ∧ g'.Monic ∧ p = f' * g' ∧ IsCoprime f' g' ∧
      f'.map (residue R) = f ∧ g'.map (residue R) = g := by
  let m := maximalIdeal R
  let e₀ := residueFieldEquiv R
  have hmap : (algebraMap R m.ResidueField) = e₀.toRingHom.comp (residue R) := by
    ext r; exact (residueFieldEquiv_residue r).symm
  have H₁ : p.map (algebraMap R m.ResidueField) = f.map e₀.toRingHom * g.map e₀.toRingHom := by
    rw [hmap, ← Polynomial.map_map, H, Polynomial.map_mul]
  have hcop₁ : IsCoprime (f.map e₀.toRingHom) (g.map e₀.toRingHom) :=
    hfg.map (Polynomial.mapRingHom e₀.toRingHom)
  have hfm : (f.map e₀.toRingHom).Monic := hf.map _
  have hgm : (g.map e₀.toRingHom).Monic := hg.map _
  obtain ⟨R', _, _, _, Q, _, _, f₁, g₁, hbij, hf₁, hg₁, hfac, hcop, hff, hgg⟩ :=
    Algebra.exists_etale_bijective_residueFieldMap_and_map_eq_mul_and_isCoprime m p
      (f.map e₀.toRingHom) (g.map e₀.toRingHom) hp hfm hgm H₁ hcop₁
  set ρ := Ideal.ResidueField.mapₐ m Q (Algebra.ofId R R') (Ideal.over_def Q m)
  let ρe : m.ResidueField ≃+* Q.ResidueField := RingEquiv.ofBijective ρ.toRingHom hbij
  let χ : R' →ₐ[R] ResidueField R :=
    { toRingHom := (e₀.symm.toRingHom.comp ρe.symm.toRingHom).comp (algebraMap R' Q.ResidueField)
      commutes' := fun r => by
        change e₀.symm (ρe.symm (algebraMap R' Q.ResidueField (algebraMap R R' r))) =
          algebraMap R (ResidueField R) r
        have h1 : algebraMap R' Q.ResidueField (algebraMap R R' r) =
            ρe (algebraMap R m.ResidueField r) := by
          change _ = ρ (algebraMap R m.ResidueField r)
          rw [ρ.commutes]; exact (IsScalarTower.algebraMap_apply R R' _ r).symm
        rw [h1, RingEquiv.symm_apply_apply, ← residueFieldEquiv_residue,
          RingEquiv.symm_apply_apply]
        rfl }
  obtain ⟨σ, hσ⟩ := Algebra.Etale.exists_algHom_residue_comp χ
  have hσr : (residue R).comp σ.toRingHom =
      (e₀.symm.toRingHom.comp ρe.symm.toRingHom).comp (algebraMap R' Q.ResidueField) :=
    congrArg AlgHom.toRingHom hσ
  have hred : ∀ (q : R'[X]) (q₀ : (ResidueField R)[X]),
      (q₀.map e₀.toRingHom).map ρ.toRingHom = q.map (algebraMap R' Q.ResidueField) →
      (q.map σ.toRingHom).map (residue R) = q₀ := by
    intro q q₀ hq
    rw [Polynomial.map_map, hσr, ← Polynomial.map_map, ← hq, Polynomial.map_map,
      Polynomial.map_map]
    convert Polynomial.map_id
    ext a
    change e₀.symm (ρe.symm (ρe (e₀ a))) = a
    simp
  refine ⟨f₁.map σ.toRingHom, g₁.map σ.toRingHom, hf₁.map _, hg₁.map _, ?_,
    hcop.map (Polynomial.mapRingHom σ.toRingHom),
    hred f₁ f hff, hred g₁ g hgg⟩
  have : (p.map (algebraMap R R')).map σ.toRingHom = p := by
    have hid : σ.toRingHom.comp (algebraMap R R') = RingHom.id R := RingHom.ext σ.commutes
    rw [Polynomial.map_map, hid, Polynomial.map_id]
  rw [← this, hfac, Polynomial.map_mul]

end StableAdams.EtaleHomotopyType

/-! ### Lifting idempotents in integral algebras -/

namespace StableAdams.EtaleHomotopyType

/-- Polynomials at an idempotent are determined by their values at `0` and `1`. -/
lemma eval_of_isIdempotentElem {B : Type*} [CommRing B] {e : B} (he : IsIdempotentElem e)
    (Q : B[X]) : Q.eval e = Q.eval 1 * e + Q.eval 0 * (1 - e) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => rw [eval_add, eval_add, eval_add, hp, hq]; ring
  | monomial n a =>
    rcases n with _ | n
    · simp; ring
    · simp only [eval_monomial, one_pow, mul_one, ne_eq, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero]
      rw [he.pow_succ_eq]

variable {R : Type u} [CommRing R] [HenselianLocalRing R]

/-- **Idempotents lift along `S ⟶ S ⧸ I` for integral algebras over henselian local rings**,
for any ideal `I ⊇ mS`. -/
theorem HenselianLocalRing.exists_isIdempotentElem_lift {S : Type*} [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] (I : Ideal S) (hI : (maximalIdeal R).map (algebraMap R S) ≤ I)
    (ē : S ⧸ I) (he : IsIdempotentElem ē) :
    ∃ e : S, IsIdempotentElem e ∧ Ideal.Quotient.mk I e = ē := by
  by_cases h0 : ē = 0
  · exact ⟨0, .zero, by rw [h0, map_zero]⟩
  by_cases h1 : ē = 1
  · exact ⟨1, .one, by rw [h1, map_one]⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective ē
  let P := minpoly R x
  have hPm : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have hPx : aeval x P = 0 := minpoly.aeval R x
  have hm : ∀ r ∈ maximalIdeal R, algebraMap R (S ⧸ I) r = 0 := fun r hr => by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
    exact hI (Ideal.mem_map_of_mem _ hr)
  -- `P(x̄) = 0` gives `P(1) ē + P(0) (1 - ē) = 0`
  have hev : ∀ Q : R[X], Ideal.Quotient.mk I (aeval x Q) =
      algebraMap R (S ⧸ I) (Q.eval 1) * Ideal.Quotient.mk I x +
        algebraMap R (S ⧸ I) (Q.eval 0) * (1 - Ideal.Quotient.mk I x) := fun Q => by
    rw [← Ideal.Quotient.mkₐ_eq_mk R, ← aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk R,
      aeval_def, ← eval_map, eval_of_isIdempotentElem he, ← map_one (algebraMap R (S ⧸ I)),
      eval_map_apply, ← map_zero (algebraMap R (S ⧸ I)), eval_map_apply]
  have hP := hev P
  rw [hPx, map_zero] at hP
  have hunit : ∀ r : R, IsUnit r → ∀ z : S ⧸ I, algebraMap R (S ⧸ I) r * z = 0 → z = 0 :=
    fun r hr z hz => by
      obtain ⟨s, hs⟩ := hr.exists_left_inv
      have := congrArg (algebraMap R (S ⧸ I) s * ·) hz
      simp only [mul_zero, ← mul_assoc, ← map_mul, hs, map_one, one_mul] at this
      exact this
  have hP1 : P.eval 1 ∈ maximalIdeal R := by
    by_contra hn
    refine h0 (hunit _ ((mem_maximalIdeal _).not.mp hn |> not_not.mp) _ ?_)
    have he' : Ideal.Quotient.mk I x * Ideal.Quotient.mk I x = Ideal.Quotient.mk I x := he.eq
    linear_combination (-(Ideal.Quotient.mk I x)) * hP -
      (algebraMap R (S ⧸ I) (P.eval 1) - algebraMap R (S ⧸ I) (P.eval 0)) * he'
  have hP0 : P.eval 0 ∈ maximalIdeal R := by
    by_contra hn
    refine (sub_ne_zero.mpr (Ne.symm h1)) (hunit _ ((mem_maximalIdeal _).not.mp hn |> not_not.mp)
      _ ?_)
    have he' : Ideal.Quotient.mk I x * Ideal.Quotient.mk I x = Ideal.Quotient.mk I x := he.eq
    linear_combination (-(1 - Ideal.Quotient.mk I x)) * hP +
      (algebraMap R (S ⧸ I) (P.eval 1) - algebraMap R (S ⧸ I) (P.eval 0)) * he'
  -- factor `P̄ = X^a · V`
  set Pb := P.map (residue R)
  have hPb : Pb.Monic := hPm.map _
  have hPb0 : Pb.eval 0 = 0 := by
    conv_lhs => rw [← map_zero (residue R)]
    rw [eval_map_apply, residue_eq_zero_iff]; exact hP0
  have hPb1 : Pb.eval 1 = 0 := by
    conv_lhs => rw [← map_one (residue R)]
    rw [eval_map_apply, residue_eq_zero_iff]; exact hP1
  obtain ⟨V, hV, hXV⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Pb hPb.ne_zero 0
  set a := rootMultiplicity 0 Pb
  have ha : 0 < a := (rootMultiplicity_pos hPb.ne_zero).mpr hPb0
  simp only [map_zero, sub_zero] at hV hXV
  have hVm : V.Monic := (monic_X_pow a).of_mul_monic_left (hV ▸ hPb)
  have hV1 : V.eval 1 = 0 := by
    have := congrArg (eval 1) hV
    rwa [eval_mul, eval_pow, eval_X, one_pow, one_mul, hPb1, eq_comm] at this
  have hcop : IsCoprime (X ^ a) V :=
    (irreducible_X.coprime_iff_not_dvd.mpr hXV).pow_left
  obtain ⟨U', V', hU'm, hV'm, hfac, hcop', hU', hV'⟩ :=
    HenselianLocalRing.exists_factorization P hPm (X ^ a) V (monic_X_pow a) hVm hV hcop
  obtain ⟨α, β, hαβ⟩ := hcop'
  -- the idempotent `β V'` and its reduction `1 - ē`
  let e₁ := aeval x (β * V')
  have he₁ : IsIdempotentElem e₁ := by
    change e₁ * e₁ = e₁
    have key : (β * V') * (β * V') = β * V' - α * β * P := by
      rw [hfac]; linear_combination (β * V') * hαβ
    rw [← map_mul, key, map_sub, map_mul (aeval x) (α * β) P, hPx, mul_zero, sub_zero]
  have hU'0 : U'.eval 0 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← eval_map_apply, map_zero, hU', eval_pow, eval_X,
      zero_pow ha.ne']
  have hV'1 : V'.eval 1 ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff, ← eval_map_apply, map_one, hV', hV1]
  have hβV0 : algebraMap R (S ⧸ I) ((β * V').eval 0) = 1 := by
    have h := congrArg (fun q => algebraMap R (S ⧸ I) (q.eval 0)) hαβ
    simp only [eval_add, eval_mul, eval_one, map_add, map_mul, map_one] at h
    rw [hm _ hU'0, mul_zero, zero_add] at h
    rw [eval_mul, map_mul]; exact h
  have hβV1 : algebraMap R (S ⧸ I) ((β * V').eval 1) = 0 := by
    rw [eval_mul, map_mul, hm _ hV'1, mul_zero]
  have hred : Ideal.Quotient.mk I e₁ = 1 - Ideal.Quotient.mk I x := by
    have := hev (β * V')
    rw [hβV0, hβV1, zero_mul, zero_add, one_mul] at this
    exact this
  refine ⟨1 - e₁, he₁.one_sub, ?_⟩
  rw [map_sub, map_one, hred, sub_sub_cancel]

end StableAdams.EtaleHomotopyType
