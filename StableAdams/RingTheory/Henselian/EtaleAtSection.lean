module

public import Mathlib.RingTheory.Etale.Locus
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.Unramified.LocalStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Henselian local rings: étale sections, factorization lifting, integral domains

The definition of `HenselianLocalRing` in Mathlib is the lifting of simple roots of monic
polynomials.  Here we derive (Stacks 04GG):

* `HenselianLocalRing.exists_section_of_isEtaleAt`: an `H`-algebra `S` of finite presentation, étale
  at a prime `Q` over `𝔪` with `κ(𝔪) ≅ κ(Q)`, has an `H`-algebra section `S → H` inducing that
  isomorphism.  (Mathlib's local structure theorem `IsEtaleAt.exists_isStandardEtale`, Stacks 00UE,
  plus root lifting.)
* `HenselianLocalRing.exists_factorization`: coprime monic factorizations over `κ(𝔪)` lift to
  coprime monic factorizations over `H` (Mathlib's universal coprime factorization, Stacks 00UH).
* `HenselianLocalRing.isLocalRing_of_isIntegral`: an integral domain integral over a henselian local
  ring is local.
-/

namespace StableAdams.HenselianJoin

open Polynomial IsLocalRing

universe u v

variable {H : Type u} [CommRing H] [HenselianLocalRing H]

/-- **Sections of étale algebras at residually trivial points.** -/
theorem HenselianLocalRing.exists_section_of_isEtaleAt {S : Type v} [CommRing S] [Algebra H S]
    [Algebra.FinitePresentation H S] (Q : Ideal S) [Q.IsPrime] [Algebra.IsEtaleAt H Q]
    [Q.LiesOver (maximalIdeal H)]
    (hbij : Function.Bijective (Ideal.ResidueField.mapₐ (maximalIdeal H) Q (Algebra.ofId H S)
      (Ideal.over_def Q (maximalIdeal H)))) :
    ∃ σ : S →ₐ[H] H, ∀ s, (Ideal.ResidueField.mapₐ (maximalIdeal H) Q (Algebra.ofId H S)
      (Ideal.over_def Q (maximalIdeal H))) (algebraMap H (maximalIdeal H).ResidueField (σ s)) =
        algebraMap S Q.ResidueField s := by
  set κ := (maximalIdeal H).ResidueField
  set e : κ ≃ₐ[H] Q.ResidueField := AlgEquiv.ofBijective _ hbij
  obtain ⟨f, hfQ, hf⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := H) Q
  let Sf := Localization.Away f
  let φ : S →ₐ[H] Q.ResidueField := IsScalarTower.toAlgHom H S Q.ResidueField
  have hφf : IsUnit (φ f) := by
    rw [isUnit_iff_ne_zero]
    change algebraMap S Q.ResidueField f ≠ 0
    rwa [Ne, Ideal.algebraMap_residueField_eq_zero]
  let φf : Sf →ₐ[H] Q.ResidueField := IsLocalization.Away.liftAlgHom (f := φ) f hφf
  let ψ : Sf →ₐ[H] κ := e.symm.toAlgHom.comp φf
  obtain ⟨P⟩ := (inferInstance : Algebra.IsStandardEtale H Sf).nonempty_standardEtalePresentation
  obtain ⟨a₀, ha₀⟩ := Ideal.algebraMap_residueField_surjective (maximalIdeal H) (ψ P.x)
  have hres : ∀ p : H[X], algebraMap H κ (aeval a₀ p) = ψ (aeval P.x p) := fun p => by
    rw [← Polynomial.aeval_algebraMap_apply, ha₀, Polynomial.aeval_algHom_apply]
  have hκ : ∀ y : H, y ∈ maximalIdeal H ↔ algebraMap H κ y = 0 := fun y =>
    Ideal.algebraMap_residueField_eq_zero.symm
  have hu : ∀ y : H, algebraMap H κ y ≠ 0 → IsUnit y := fun y hy => by
    by_contra h
    exact hy ((hκ y).1 ((mem_maximalIdeal y).2 h))
  have hf0 : aeval a₀ P.f ∈ maximalIdeal H := by
    rw [hκ, hres, P.hasMap.1, map_zero]
  have hf1 : IsUnit (aeval a₀ (derivative P.f)) := by
    refine hu _ ?_
    rw [hres]
    exact (P.hasMap.isUnit_derivative_f.map ψ).ne_zero
  obtain ⟨a, ha, haa⟩ := HenselianLocalRing.is_henselian P.f P.monic_f a₀
    (by simpa [aeval_def] using hf0) (by simpa [aeval_def] using hf1)
  have ha' : algebraMap H κ a = algebraMap H κ a₀ := by
    rw [← sub_eq_zero, ← map_sub]; exact (hκ _).1 haa
  have hresa : ∀ p : H[X], algebraMap H κ (aeval a p) = ψ (aeval P.x p) := fun p => by
    rw [← hres, ← Polynomial.aeval_algebraMap_apply, ha', Polynomial.aeval_algebraMap_apply]
  have hmap : P.HasMap a := ⟨by simpa [aeval_def, IsRoot] using ha, hu _ (by
    rw [hresa]; exact (P.hasMap.2.map ψ).ne_zero)⟩
  let σf : Sf →ₐ[H] H := (P.lift a hmap).comp P.equivRing.toAlgHom
  have hσ : (Algebra.ofId H κ).comp σf = ψ := by
    refine P.hom_ext ?_
    change algebraMap H κ (P.lift a hmap (P.equivRing P.x)) = ψ P.x
    rw [StandardEtalePresentation.equivRing_x, StandardEtalePair.lift_X, ha', ha₀]
  refine ⟨σf.comp (IsScalarTower.toAlgHom H S Sf), fun s => ?_⟩
  have h1 := congrArg (fun F : Sf →ₐ[H] κ => F (algebraMap S Sf s)) hσ
  simp only [AlgHom.comp_apply, Algebra.ofId_apply] at h1
  change e (algebraMap H κ (σf (algebraMap S Sf s))) = _
  rw [h1]
  change e (e.symm (φf (algebraMap S Sf s))) = _
  rw [AlgEquiv.apply_symm_apply, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

/-- **Hensel's lemma for coprime factorizations** (Stacks 04GG (1) ⇒ (2)). -/
theorem HenselianLocalRing.exists_factorization (p : H[X]) (hp : p.Monic)
    (f g : (maximalIdeal H).ResidueField[X]) (hf : f.Monic) (hg : g.Monic)
    (hpfg : p.map (algebraMap H _) = f * g) (hcop : IsCoprime f g) :
    ∃ f' g' : H[X], f'.Monic ∧ g'.Monic ∧ p = f' * g' ∧ IsCoprime f' g' ∧
      f'.map (algebraMap H _) = f ∧ g'.map (algebraMap H _) = g := by
  obtain ⟨R', _, _, _, Q, _, _, f₁, g₁, hbij, hf₁, hg₁, hp₁, hcop₁, hff, hgg⟩ :=
    Algebra.exists_etale_bijective_residueFieldMap_and_map_eq_mul_and_isCoprime
      (maximalIdeal H) p f g hp hf hg hpfg hcop
  obtain ⟨σ, hσ⟩ := HenselianLocalRing.exists_section_of_isEtaleAt (S := R') Q hbij
  generalize Ideal.ResidueField.mapₐ (maximalIdeal H) Q (Algebra.ofId H R')
    (Ideal.over_def Q (maximalIdeal H)) = ι at hσ hff hgg
  have hσH : σ.toRingHom.comp (algebraMap H R') = RingHom.id H :=
    RingHom.ext fun x => σ.commutes x
  have hcomp : (ι.toRingHom.comp (algebraMap H (maximalIdeal H).ResidueField)).comp σ.toRingHom =
      algebraMap R' Q.ResidueField := RingHom.ext fun x => hσ x
  have hι : Function.Injective ι.toRingHom := ι.toRingHom.injective
  have hcop' : IsCoprime (f₁.map σ.toRingHom) (g₁.map σ.toRingHom) :=
    hcop₁.map (Polynomial.mapRingHom σ.toRingHom)
  refine ⟨f₁.map σ.toRingHom, g₁.map σ.toRingHom, hf₁.map _, hg₁.map _, ?_, hcop', ?_, ?_⟩
  · rw [← Polynomial.map_mul, ← hp₁, Polynomial.map_map, hσH, Polynomial.map_id]
  · refine Polynomial.map_injective _ hι ?_
    rw [Polynomial.map_map, Polynomial.map_map, hcomp, ← hff]
  · refine Polynomial.map_injective _ hι ?_
    rw [Polynomial.map_map, Polynomial.map_map, hcomp, ← hgg]

/-- In an `H`-algebra, `p(c) ≡ p(b) mod (c - b)`, read in an ideal containing `c - b`. -/
theorem aeval_sub_mem {B : Type v} [CommRing B] [Algebra H B] (M : Ideal B) (p : H[X]) {b c : B}
    (hbc : c - b ∈ M) (hb : aeval b p = 0) : aeval c p ∈ M := by
  have h := Polynomial.sub_dvd_eval_sub c b (p.map (algebraMap H B))
  rw [eval_map_algebraMap, eval_map_algebraMap, hb, sub_zero] at h
  obtain ⟨d, hd⟩ := h
  rw [hd]; exact M.mul_mem_right _ hbc

/-- **Integral domains integral over a henselian local ring are local.** -/
theorem HenselianLocalRing.isLocalRing_of_isIntegral {B : Type v} [CommRing B] [IsDomain B]
    [Algebra H B] [Algebra.IsIntegral H B] : IsLocalRing B := by
  refine IsLocalRing.of_unique_max_ideal ?_
  obtain ⟨M, hM⟩ := Ideal.exists_maximal B
  refine ⟨M, hM, fun N hN => ?_⟩
  by_contra hNM
  -- `b ∈ N`, `1 - b ∈ M`
  have hcop : N ⊔ M = ⊤ := by
    by_contra h
    obtain ⟨L, hL, hNL⟩ := Ideal.exists_le_maximal _ h
    exact hNM ((hN.eq_of_le hL.ne_top (le_sup_left.trans hNL)).trans
      (hM.eq_of_le hL.ne_top (le_sup_right.trans hNL)).symm)
  obtain ⟨b, hb, y, hy, hby⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hcop)
  -- contractions are the maximal ideal of `H`
  have hcomap : ∀ L : Ideal B, L.IsMaximal → L.comap (algebraMap H B) = maximalIdeal H := fun L hL =>
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := H) L)
  set κ := (maximalIdeal H).ResidueField
  have hmem : ∀ L : Ideal B, L.IsMaximal → ∀ h : H, algebraMap H B h ∈ L →
      algebraMap H κ h = 0 := fun L hL h hh => by
    rw [Ideal.algebraMap_residueField_eq_zero, ← hcomap L hL]; exact hh
  obtain ⟨g, hgm, hgb⟩ := Algebra.IsIntegral.isIntegral (R := H) b
  have hgb' : aeval b g = 0 := by rwa [aeval_def]
  -- `gbar = X^a w` with `w(0) ≠ 0`
  set gbar := g.map (algebraMap H κ)
  have hgbar : gbar.Monic := hgm.map _
  obtain ⟨w, hw, hwX⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd gbar hgbar.ne_zero 0
  simp only [map_zero, sub_zero] at hw hwX
  set a := gbar.rootMultiplicity 0
  have hwm : w.Monic := ((monic_X).pow a).of_mul_monic_left (by rw [← hw]; exact hgbar)
  have hcopX : IsCoprime ((X : κ[X]) ^ a) w :=
    (((Polynomial.irreducible_X).coprime_iff_not_dvd).2 hwX).pow_left
  obtain ⟨u, v, hum, hvm, hguv, -, hu, hv⟩ := HenselianLocalRing.exists_factorization g hgm _ _
    ((monic_X).pow a) hwm hw hcopX
  have h0 : aeval b u * aeval b v = 0 := by rw [← map_mul, ← hguv, hgb']
  rcases mul_eq_zero.1 h0 with hub | hvb
  · -- `u(1) ∈ M`, but `ū(1) = 1`
    have hy' : (1 : B) - b ∈ M := by rw [← hby, add_sub_cancel_left]; exact hy
    have h1 := aeval_sub_mem M u hy' hub
    rw [← map_one (algebraMap H B), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h1
    have h2 := hmem M hM _ h1
    rw [← Polynomial.eval_one_map, hu] at h2
    simp at h2
  · -- `v(0) ∈ N`, but `v̄(0) = w(0) ≠ 0`
    have hb' : (0 : B) - b ∈ N := by rw [zero_sub]; exact N.neg_mem hb
    have h1 := aeval_sub_mem N v hb' hvb
    rw [← map_zero (algebraMap H B), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval] at h1
    have h2 := hmem N hN (v.eval 0) h1
    rw [← Polynomial.eval_zero_map, hv, ← coeff_zero_eq_eval_zero] at h2
    exact hwX (Polynomial.X_dvd_iff.2 h2)

end StableAdams.HenselianJoin
