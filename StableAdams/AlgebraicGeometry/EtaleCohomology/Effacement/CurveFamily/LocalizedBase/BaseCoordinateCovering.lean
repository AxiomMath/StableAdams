/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.LocalizedBase.Covering
public import StableAdams.AlgebraicGeometry.Analytification.EuclideanChart
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Generic covering of a family killed by a hypersurface, in base coordinates

`exists_locBase_cover` gives a covering of the points of `S[1/G c]` over an open set of the points of
`ℂ[y][1/c]`. This file transports it to the original base map `x ↦ (x(G y_i))_i` from the points of `S` to `ℂ^{m'}`.

* `IsCoveringMapOn.of_restrictPreimage_isOpen`: a covering of the restriction of `f` over an open `R` is a covering
  of `f` over the image;
* **`IsCoveringMapOn.of_isOpenEmbedding`**: a covering on `U'` transports along open embeddings `eX`, `eY` with
  `f ∘ eX = eY ∘ f'` and `range eX = f⁻¹' range eY`, to a covering of `f` on `eY '' U'`;
* `polyPtHomeo_eval`: evaluation at the coordinates of a point of `ℂ[y]`, for Artin `polyPtHomeo`;
* **`exists_base_cover`**: let `S` be reduced, `G : ℂ[x₀, y] → S` finite, `G H = 0` and `c = lc_{x₀}(H) ≠ 0`. Then
  there is `a ≠ 0` in `ℂ[y]` such that the base map `x ↦ (coordMap G x i.succ)_i` is a covering over
  `{a · c ≠ 0}`.

The base map and `x₀` are the original ones.
-/

noncomputable section

open MvPolynomial Topology StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

/-- **A covering of the restriction of `f` over an open `R` is a covering of `f` over the image.** -/
theorem IsCoveringMapOn.of_restrictPreimage_isOpen {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} {R : Set X} (hR : IsOpen R) (hfR : IsOpen (f ⁻¹' R)) {t : Set R}
    (h : IsCoveringMapOn (R.restrictPreimage f) t) : IsCoveringMapOn f (Subtype.val '' t) := by
  rintro _ ⟨x, hx, rfl⟩
  exact ((IsEvenlyCovered.subtypeVal_comp R hR (h x hx)).comp_subtypeVal R hR hfR x.2).to_isEvenlyCovered_preimage

/-- **Transport of a covering along open embeddings.** -/
theorem IsCoveringMapOn.of_isOpenEmbedding {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {f : X → Y} (hf : Continuous f) {f' : X' → Y'}
    {eX : X' → X} {eY : Y' → Y} (heX : IsOpenEmbedding eX) (heY : IsOpenEmbedding eY)
    (hrange : Set.range eX = f ⁻¹' Set.range eY) (hcomm : ∀ x, f (eX x) = eY (f' x)) {U' : Set Y'}
    (h : IsCoveringMapOn f' U') : IsCoveringMapOn f (eY '' U') := by
  set R := Set.range eY
  have hR : IsOpen R := heY.isOpen_range
  have hfR : IsOpen (f ⁻¹' R) := hR.preimage hf
  let gY : Y' ≃ₜ R := heY.isEmbedding.toHomeomorph
  let gX : X' ≃ₜ f ⁻¹' R := heX.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have h1 : IsCoveringMapOn ((gY ∘ f') ∘ gX.symm) (gY.symm ⁻¹' U') := (h.homeomorph_comp gY).comp_homeomorph _
  have hfun : (gY ∘ f') ∘ gX.symm = R.restrictPreimage f := by
    funext e
    obtain ⟨x, rfl⟩ := gX.surjective e
    apply Subtype.ext
    simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    exact (hcomm x).symm
  rw [hfun] at h1
  have h2 := IsCoveringMapOn.of_restrictPreimage_isOpen hR hfR h1
  have hset : Subtype.val '' (gY.symm ⁻¹' U') = eY '' U' := by
    ext y
    constructor
    · rintro ⟨r, hr, rfl⟩
      refine ⟨gY.symm r, hr, ?_⟩
      change (gY (gY.symm r)).1 = r.1
      rw [Homeomorph.apply_symm_apply]
    · rintro ⟨y', hy', rfl⟩
      refine ⟨gY y', ?_, rfl⟩
      change gY.symm (gY y') ∈ U'
      rwa [Homeomorph.symm_apply_apply]
  rwa [hset] at h2

/-- Evaluation at the coordinates of a point of `ℂ[y]` (Artin `polyPtHomeo`). -/
lemma polyPtHomeo_eval {n : ℕ} (x : AffPt (MvPolynomial (Fin n) ℂ)) (p : MvPolynomial (Fin n) ℂ) :
    MvPolynomial.eval (Artin.polyPtHomeo n x) p = x p :=
  (apply_q_eq_eval (AlgHom.id ℂ _) x p).symm

variable {m' : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] (G : MvPolynomial (Fin (m' + 1)) ℂ →ₐ[ℂ] S)

/-- **Base-coordinate form of a covering of the localized base map.** If the points of `S[1/G c]` cover
`{h ≠ 0}` in the points of `ℂ[y][1/c]`, then the original base map is a covering over `{a · c ≠ 0}` for some `a ≠ 0`. -/
theorem base_cover_of_locBase (c : MvPolynomial (Fin m') ℂ) {h : Localization.Away c} (hh0 : h ≠ 0)
    (hcov : IsCoveringMapOn (AffPt.comap (locBaseAlg G c)) {x | x h ≠ 0}) :
    ∃ a : MvPolynomial (Fin m') ℂ, a ≠ 0 ∧
      IsCoveringMapOn (fun x : AffPt S => fun i : Fin m' => coordMap G x i.succ)
        {y | MvPolynomial.eval y (a * c) ≠ 0} := by
  classical
  set f : AffPt S → (Fin m' → ℂ) := fun x i => coordMap G x i.succ with hfdef
  set eY : AffPt (Localization.Away c) → (Fin m' → ℂ) := Artin.polyPtHomeo m' ∘ restrictAway c with heYdef
  have hf : Continuous f := continuous_pi fun i => AffPt.continuous_apply (G (X i.succ))
  have heY : IsOpenEmbedding eY :=
    (Artin.polyPtHomeo m').isOpenEmbedding.comp (isOpenEmbedding_restrictAway c).1
  have hev : ∀ (x' : AffPt (Localization.Away c)) (p : MvPolynomial (Fin m') ℂ), x' (algebraMap (MvPolynomial (Fin m') ℂ) (Localization.Away c) p) = MvPolynomial.eval (eY x') p := fun x' p =>
    (polyPtHomeo_eval (restrictAway c x') p).symm
  have hfev : ∀ (x : AffPt S) (p : MvPolynomial (Fin m') ℂ), x (G (rename Fin.succ p)) = MvPolynomial.eval (f x) p := fun x p => by
    rw [apply_q_eq_eval G x, MvPolynomial.eval_rename]
    rfl
  have hrY : ∀ y, y ∈ Set.range eY ↔ MvPolynomial.eval y c ≠ 0 := fun y => by
    constructor
    · rintro ⟨x', rfl⟩
      rw [← hev]
      exact restrictAway_ne_zero c x'
    · intro hy
      have hx : (Artin.polyPtHomeo m').symm y c ≠ 0 := by
        rw [← polyPtHomeo_eval, Homeomorph.apply_symm_apply]
        exact hy
      refine ⟨extendAway c _ hx, ?_⟩
      change Artin.polyPtHomeo m' (restrictAway c (extendAway c _ hx)) = y
      rw [restrictAway_extendAway, Homeomorph.apply_symm_apply]
  have hrange : Set.range (restrictAway (baseHomG G c)) = f ⁻¹' Set.range eY := by
    rw [range_restrictAway]
    ext x
    change x (G (rename Fin.succ c)) ≠ 0 ↔ f x ∈ Set.range eY
    rw [hrY, hfev]
  have hcomm : ∀ x', f (restrictAway (baseHomG G c) x') = eY (AffPt.comap (locBaseAlg G c) x') := by
    intro x'
    funext i
    have h1 := hev (AffPt.comap (locBaseAlg G c) x') (X i)
    rw [MvPolynomial.eval_X] at h1
    rw [← h1]
    change x' (algebraMap S _ (G (X i.succ))) = x' (locBaseMap G c (algebraMap (MvPolynomial (Fin m') ℂ) (Localization.Away c) (X i)))
    rw [locBaseMap_algebraMap]
    change x' (algebraMap S _ (G (X i.succ))) = x' (algebraMap S _ (G (rename Fin.succ (X i))))
    rw [rename_X]
  have hT := IsCoveringMapOn.of_isOpenEmbedding hf (isOpenEmbedding_restrictAway (baseHomG G c)).1 heY hrange
    hcomm hcov
  obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers c) h
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hh0 (IsLocalization.mk'_zero _)
  have hspec : ∀ x' : AffPt (Localization.Away c), x' (IsLocalization.mk' (Localization.Away c) a (⟨c ^ k, k, rfl⟩ : Submonoid.powers c)) *
      MvPolynomial.eval (eY x') c ^ k = MvPolynomial.eval (eY x') a := fun x' => by
    rw [← hev, ← hev, ← map_pow, ← map_mul, ← map_pow]
    congr 1
    exact IsLocalization.mk'_spec (Localization.Away c) a (⟨c ^ k, k, rfl⟩ : Submonoid.powers c)
  refine ⟨a, ha0, ?_⟩
  have hset : eY '' {x' : AffPt (Localization.Away c) | x' (IsLocalization.mk' (Localization.Away c) a (⟨c ^ k, k, rfl⟩ : Submonoid.powers c)) ≠ 0} =
      {y | MvPolynomial.eval y (a * c) ≠ 0} := by
    ext y
    constructor
    · rintro ⟨x', hx', rfl⟩
      have hc' : MvPolynomial.eval (eY x') c ≠ 0 := (hrY _).1 ⟨x', rfl⟩
      change MvPolynomial.eval (eY x') (a * c) ≠ 0
      rw [map_mul, ← hspec]
      exact mul_ne_zero (mul_ne_zero hx' (pow_ne_zero _ hc')) hc'
    · intro hy
      change MvPolynomial.eval y (a * c) ≠ 0 at hy
      rw [map_mul] at hy
      obtain ⟨x', rfl⟩ := (hrY y).2 (right_ne_zero_of_mul hy)
      refine ⟨x', fun h0 => left_ne_zero_of_mul hy ?_, rfl⟩
      rw [← hspec, h0, zero_mul]
  rw [hset] at hT
  exact hT

/-- **Generic covering of a finite family killed by a hypersurface, for the original base map.** -/
theorem exists_base_cover [IsReduced S] (hG : (G : MvPolynomial (Fin (m' + 1)) ℂ →+* S).Finite)
    {H : MvPolynomial (Fin (m' + 1)) ℂ} (hGH : G H = 0) (hc0 : lcX H ≠ 0) :
    ∃ a : MvPolynomial (Fin m') ℂ, a ≠ 0 ∧
      IsCoveringMapOn (fun x : AffPt S => fun i : Fin m' => coordMap G x i.succ)
        {y | MvPolynomial.eval y (a * lcX H) ≠ 0} := by
  obtain ⟨h, hh0, hcov⟩ := exists_locBase_cover G hG hGH hc0
  exact base_cover_of_locBase G (lcX H) hh0 hcov

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
