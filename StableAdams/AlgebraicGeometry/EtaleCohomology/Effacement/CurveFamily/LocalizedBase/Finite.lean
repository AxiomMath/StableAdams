/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.NoetherPosition
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Normalization.BranchSeparation
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.Proper
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# A family killed by a hypersurface is finite over the base localized at its leading coefficient

Let `G : ℂ[x₀, y] → S` be finite with `G H = 0` for some `H ∈ ℂ[x₀, y]` with `x₀`-leading coefficient `c ∈ ℂ[y]`.
The base map `ℂ[y] → S` need not be finite: points of `S` can escape to `x₀ = ∞` over `{c = 0}`. After inverting `c`
on the base it is finite:

* `locBaseMap G c : ℂ[y][1/c] → S[1/G c]`, the localization of the base map;
* `locBaseMap_algebraMap`: compatibility with the localization maps;
* **`locBaseMap_finite`**: if `G` is finite, `G H = 0` and `lc_{x₀}(H) = c`, then `locBaseMap G c` is finite.

The base `ℂ[y][1/c]` is a domain, so generic étaleness `exists_etale_away` applies to it. This is the input
for the low-dimensional components of the restricted algebra, which are killed by a hypersurface that is not in
Noether position.

Proof: integral plus finite type. The image of `x₀` satisfies `H` over `ℂ[y]`, so `c · x₀` is integral
(`isIntegral_leadingCoeff_smul`), and `c` is invertible. The images of the base variables come from the base. Hence
the image of `ℂ[x₀, y]` is integral, `S` is integral over it, and the inverse of `G c` comes from the base.
-/

noncomputable section

open MvPolynomial Polynomial

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m' : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] S)
  (c : MvPolynomial (Fin m') ℂ)

/-- The base map `ℂ[y] → S`. -/
abbrev baseHomG : MvPolynomial (Fin m') ℂ →+* S :=
  (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S).comp (MvPolynomial.rename (R := ℂ) (Fin.succ : Fin m' → Fin (m' + 1))).toRingHom

/-- **The localized base map** `ℂ[y][1/c] → S[1/G c]`. -/
def locBaseMap : Localization.Away c →+* Localization.Away (baseHomG G c) :=
  IsLocalization.Away.map (Localization.Away c) (Localization.Away (baseHomG G c)) (baseHomG G) c

lemma locBaseMap_algebraMap (r : MvPolynomial (Fin m') ℂ) :
    locBaseMap G c (algebraMap _ (Localization.Away c) r) =
      algebraMap S (Localization.Away (baseHomG G c)) (baseHomG G r) := by
  unfold locBaseMap IsLocalization.Away.map
  exact IsLocalization.map_eq (S := Localization.Away c) (Q := Localization.Away (baseHomG G c)) _ r

/-- **A finite family killed by `H` is finite over the base localized at the leading coefficient of `H`.** -/
theorem locBaseMap_finite (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S).Finite)
    {H : MvPolynomial (Fin (m' + 1)) ℂ} (hGH : G H = 0) (hc : lcX H = c) :
    (locBaseMap G c).Finite := by
  classical
  set P := Localization.Away c
  set S' := Localization.Away (baseHomG G c)
  set φ := locBaseMap G c with hφdef
  set ι := algebraMap S S'
  let : Algebra P S' := φ.toAlgebra
  let : Algebra (MvPolynomial (Fin m') ℂ) S' := (φ.comp (algebraMap _ P)).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin m') ℂ) P S' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hφ : ∀ r, algebraMap (MvPolynomial (Fin m') ℂ) S' r = ι (G (rename Fin.succ r)) := fun r =>
    locBaseMap_algebraMap G c r
  -- the image of `x₀` is integral
  have hX0 : IsIntegral P (ι (G (X 0))) := by
    have haeval : Polynomial.aeval (ι (G (X 0))) (MvPolynomial.finSuccEquiv ℂ m' H) = 0 := by
      have hring : algebraMap (MvPolynomial (Fin m') ℂ) S' =
          (ι.comp (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S)).comp
            (rename (R := ℂ) (Fin.succ : Fin m' → Fin (m' + 1))).toRingHom := RingHom.ext hφ
      rw [Polynomial.aeval_def, hring]
      have := StableAdams.AlgebraicPermutativeCategories.HigherKilling.eval₂_finSucc (ι.comp (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S)) H
      rw [show ι (G (X 0)) = (ι.comp (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S)) (X 0) from rfl, this]
      change ι (G H) = 0
      rw [hGH, map_zero]
    have h1 := isIntegral_leadingCoeff_smul (MvPolynomial.finSuccEquiv ℂ m' H) (ι (G (X 0))) haeval
    have h2 : IsIntegral P ((MvPolynomial.finSuccEquiv ℂ m' H).leadingCoeff • ι (G (X 0))) := h1.tower_top
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := P) c
    have hlc : (MvPolynomial.finSuccEquiv ℂ m' H).leadingCoeff = c := hc
    rw [hlc, ← IsScalarTower.algebraMap_smul P c (ι (G (X 0))), ← hu] at h2
    have h3 : ι (G (X 0)) = (↑u⁻¹ : P) • ((↑u : P) • ι (G (X 0))) := by
      rw [smul_smul, Units.inv_mul, one_smul]
    rw [h3]
    exact h2.smul _
  -- the image of `ℂ[x₀, y]` is integral
  have hgen : ∀ p : MvPolynomial (Fin (m' + 1)) ℂ, IsIntegral P (ι (G p)) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : ι (G (C a)) = algebraMap (MvPolynomial (Fin m') ℂ) S' (C a) := by rw [hφ, rename_C]
      rw [this, IsScalarTower.algebraMap_apply (MvPolynomial (Fin m') ℂ) P S']
      exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine hp.mul ?_
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hX0
      · have : ι (G (X j.succ)) = algebraMap (MvPolynomial (Fin m') ℂ) S' (X j) := by rw [hφ, rename_X]
        rw [this, IsScalarTower.algebraMap_apply (MvPolynomial (Fin m') ℂ) P S']
        exact isIntegral_algebraMap
  -- elements of `S` are integral
  have hS : ∀ s : S, IsIntegral P (ι s) := by
    intro s
    obtain ⟨p, hpm, hp⟩ := hG.to_isIntegral s
    let T := integralClosure P S'
    let ψ : MvPolynomial (Fin (m' + 1)) ℂ →+* T :=
      (ι.comp (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S)).codRestrict T.toSubring fun q => hgen q
    have hT : IsIntegral T (ι s) := by
      refine ⟨p.map ψ, hpm.map ψ, ?_⟩
      rw [Polynomial.eval₂_map]
      have hcomp : (algebraMap T S').comp ψ = ι.comp (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S) := rfl
      rw [hcomp, ← Polynomial.hom_eval₂, hp, map_zero]
    exact isIntegral_trans (R := P) (A := T) (ι s) hT
  -- all elements of `S'`
  have hall : Algebra.IsIntegral P S' := by
    refine ⟨fun z => ?_⟩
    obtain ⟨⟨s, ⟨_, n, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (baseHomG G c)) z
    obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := P) c
    have hz : IsLocalization.mk' S' s (⟨baseHomG G c ^ n, n, rfl⟩ : Submonoid.powers (baseHomG G c)) =
        ι s * algebraMap P S' (↑u⁻¹ ^ n) := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, map_pow]
      have hcu : ι (baseHomG G c) = algebraMap P S' ↑u := by
        rw [hu]
        exact (locBaseMap_algebraMap G c c).symm
      change ι s = ι s * (algebraMap P S' ↑u⁻¹ ^ n * ι (baseHomG G c ^ n))
      rw [map_pow, hcu, ← mul_pow, ← map_mul, Units.inv_mul, map_one, one_pow, mul_one]
    change IsIntegral P (IsLocalization.mk' S' s
      (⟨baseHomG G c ^ n, n, rfl⟩ : Submonoid.powers (baseHomG G c)))
    rw [hz]
    exact (hS s).mul isIntegral_algebraMap
  -- finite type
  have hfin : φ.FiniteType := by
    have : Algebra.FiniteType ℂ S := StableAdams.AlgebraicPermutativeCategories.HigherKilling.finiteType_of_finite hG
    have hft : (algebraMap ℂ S').FiniteType := by
      have h1 : (algebraMap ℂ S').FiniteType :=
        RingHom.finiteType_algebraMap.2 inferInstance
      exact h1
    have heq : φ.comp (algebraMap ℂ P) = algebraMap ℂ S' := by
      ext a
      change φ (algebraMap (MvPolynomial (Fin m') ℂ) P (C a)) = _
      rw [locBaseMap_algebraMap]
      change ι (G (rename Fin.succ (C a))) = _
      rw [rename_C]
      change ι (G (algebraMap ℂ _ a)) = _
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
    exact RingHom.FiniteType.of_comp_finiteType (heq ▸ hft)
  exact RingHom.finite_iff_isIntegral_and_finiteType.2 ⟨fun z => hall.isIntegral z, hfin⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
