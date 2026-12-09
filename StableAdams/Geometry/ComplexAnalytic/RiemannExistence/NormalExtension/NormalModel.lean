module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.Analytification.FiniteMap
import StableAdams.RingTheory.Etale.FiberCount.GenericEtaleDomain
import StableAdams.RingTheory.IntegralClosure.NormalizationFinite
import StableAdams.AlgebraicGeometry.Analytification.ZariskiDense
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normal models of finite algebras over basic opens

Let `B` be a domain of finite type over `ℂ`, `h ∈ B` nonzero, `B_h = B[1/h]`, and `D` a domain,
finite over `B_h` with injective structure map.

* `isOpenEmbedding_comap_away`: if `R'` is a localization of `R` away from `f`, then
  `AffPt R' → AffPt R` is an open embedding onto `{x f ≠ 0}`.
* `exists_finite_model`: there is a `B`-subalgebra `S ⊆ D`, finite over `B`, with `D = S[1/h]`.
* `exists_conductor`: the normalization `C` of a domain `S` of finite type over `ℂ` satisfies
  `c C ⊆ S` for some nonzero `c ∈ S`.
* **`exists_normal_model`**: there are an integrally closed domain `C`, finite over `B`, and a map
  `ρ : {w ∈ AffPt C | w h ≠ 0} → AffPt D` with the following properties. `ρ` is continuous, closed
  and surjective, and compatible with the maps to `AffPt B`. It is injective over `{b₀ ≠ 0}` for some
  nonzero `b₀ ∈ B`.
-/

noncomputable section

open Set Topology Filter Polynomial StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

namespace Artin

attribute [local instance] FractionRing.liftAlgebra

/-- **Points of a localization away from `f`.** -/
theorem isOpenEmbedding_comap_away {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R']
    [Algebra ℂ R'] [Algebra R R'] [IsScalarTower ℂ R R'] (f : R) [IsLocalization.Away f R'] :
    IsOpenEmbedding (AffPt.comap (IsScalarTower.toAlgHom ℂ R R')) ∧
      Set.range (AffPt.comap (IsScalarTower.toAlgHom ℂ R R')) = {x | x f ≠ 0} := by
  let e : Localization.Away f ≃ₐ[R] R' :=
    IsLocalization.algEquiv (Submonoid.powers f) (Localization.Away f) R'
  let e' : Localization.Away f ≃ₐ[ℂ] R' := e.restrictScalars ℂ
  have hfac : AffPt.comap (IsScalarTower.toAlgHom ℂ R R') =
      AffPt.restrictAway f ∘ AffPt.homeomorphOfAlgEquiv e' := by
    funext y
    ext a
    change y (algebraMap R R' a) = y (e (algebraMap R (Localization.Away f) a))
    rw [AlgEquiv.commutes]
  obtain ⟨h1, h2⟩ := AffPt.isOpenEmbedding_restrictAway f
  rw [hfac]
  refine ⟨h1.comp (AffPt.homeomorphOfAlgEquiv e').isOpenEmbedding, ?_⟩
  rw [Set.range_comp, (AffPt.homeomorphOfAlgEquiv e').range_coe, Set.image_univ, h2]

section model

variable {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (h : B)
  {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra B D] [IsScalarTower ℂ B D]
  [Algebra (Localization.Away h) D] [IsScalarTower B (Localization.Away h) D]
  [Module.Finite (Localization.Away h) D]

omit [IsDomain B] [Algebra.FiniteType ℂ B] [IsDomain D] [IsScalarTower ℂ B D] [Algebra ℂ B] [Algebra ℂ D] in
/-- **A finite model over `B`.** -/
theorem exists_finite_model :
    ∃ S : Subalgebra B D, Module.Finite B S ∧ ∀ d : D, ∃ n : ℕ, algebraMap B D h ^ n * d ∈ S := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := Localization.Away h) (M := D)
  have hint : ∀ x : D, ∃ m : Submonoid.powers h, IsIntegral B (m • x) := fun x =>
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers h) x
      (Algebra.IsIntegral.isIntegral (R := Localization.Away h) x)
  choose m hm using hint
  let T : Set D := (fun x => (m x : B) • x) '' (s : Set D)
  let S := Algebra.adjoin B T
  have hTfin : T.Finite := (s.finite_toSet).image _
  have hfg : S.toSubmodule.FG := fg_adjoin_of_finite hTfin (by
    rintro _ ⟨x, -, rfl⟩; exact hm x)
  refine ⟨S, ?_, fun d => ?_⟩
  · exact Module.Finite.iff_fg.2 hfg
  · have hmem : d ∈ Submodule.span (Localization.Away h) (s : Set D) := by rw [hs]; trivial
    refine Submodule.span_induction (p := fun d _ => ∃ n : ℕ, algebraMap B D h ^ n * d ∈ S)
      ?_ ?_ ?_ ?_ hmem
    · intro x hx
      obtain ⟨k, hk⟩ := (m x).2
      refine ⟨k, Algebra.subset_adjoin ⟨x, hx, ?_⟩⟩
      change (m x : B) • x = _
      rw [← hk, Algebra.smul_def, map_pow]
    · exact ⟨0, by rw [mul_zero]; exact S.zero_mem⟩
    · rintro x y - - ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
      refine ⟨n₁ + n₂, ?_⟩
      have : algebraMap B D h ^ (n₁ + n₂) * (x + y) =
          algebraMap B D (h ^ n₂) * (algebraMap B D h ^ n₁ * x) +
            algebraMap B D (h ^ n₁) * (algebraMap B D h ^ n₂ * y) := by
        rw [map_pow, map_pow]; ring
      rw [this]
      exact S.add_mem (S.mul_mem (S.algebraMap_mem _) hn₁) (S.mul_mem (S.algebraMap_mem _) hn₂)
    · rintro c x - ⟨n, hn⟩
      obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers h) c
      obtain ⟨k, hk⟩ := s.2
      refine ⟨k + n, ?_⟩
      have hck : algebraMap (Localization.Away h) D (IsLocalization.mk' (Localization.Away h) b s) *
          algebraMap B D h ^ k = algebraMap B D b := by
        have hk' : h ^ k = (s : B) := hk
        rw [IsScalarTower.algebraMap_apply B (Localization.Away h) D h, ← map_pow, ← map_mul,
          ← map_pow, hk', IsLocalization.mk'_spec, ← IsScalarTower.algebraMap_apply]
      have : algebraMap B D h ^ (k + n) * (IsLocalization.mk' (Localization.Away h) b s • x) =
          algebraMap B D b * (algebraMap B D h ^ n * x) := by
        rw [Algebra.smul_def, ← hck]; ring
      change algebraMap B D h ^ (k + n) * (IsLocalization.mk' (Localization.Away h) b s • x) ∈ S
      rw [this]
      exact S.mul_mem (S.algebraMap_mem _) hn

end model

/-- Points of finite-type complex algebras form a locally compact Hausdorff space. -/
theorem locallyCompact_t2_affPt (A : Type*) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    T2Space (AffPt A) ∧ LocallyCompactSpace (AffPt A) := by
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType ℂ A›
  obtain ⟨-, -, -, h2, hlc⟩ := AffPt.finite_type_affine_point_closed_locus q hq
  exact ⟨h2, hlc⟩

/-- **The conductor of the normalization.** -/
theorem exists_conductor (S : Type) [CommRing S] [IsDomain S] [Algebra ℂ S] [Algebra.FiniteType ℂ S] :
    ∃ c : S, c ≠ 0 ∧ ∀ x : integralClosure S (FractionRing S), ∃ y : S,
      algebraMap S (integralClosure S (FractionRing S)) y = c • x := by
  classical
  set L := FractionRing S
  have : Module.Finite S (integralClosure S L) := finite_integralClosure_fractionRing ℂ S
  obtain ⟨g, hg⟩ := Module.Finite.fg_top (R := S) (M := integralClosure S L)
  choose n d hd hnd using fun x : integralClosure S L => IsFractionRing.div_surjective (A := S) (x : L)
  set c := ∏ x ∈ g, d x
  have hd0 : ∀ x, d x ≠ 0 := fun x => nonZeroDivisors.ne_zero (hd x)
  have hdL : ∀ x, algebraMap S L (d x) ≠ 0 := fun x => by
    rw [ne_eq, ← map_zero (algebraMap S L)]
    exact fun h => hd0 x (IsFractionRing.injective S L h)
  refine ⟨c, Finset.prod_ne_zero_iff.2 fun x _ => hd0 x, fun x => ?_⟩
  have hmem : x ∈ Submodule.span S (g : Set (integralClosure S L)) := by rw [hg]; trivial
  refine Submodule.span_induction (p := fun x _ => ∃ y : S, algebraMap S (integralClosure S L) y = c • x)
    ?_ ?_ ?_ ?_ hmem
  · intro x hx
    refine ⟨(∏ x' ∈ g.erase x, d x') * n x, Subtype.ext ?_⟩
    change algebraMap S L ((∏ x' ∈ g.erase x, d x') * n x) = c • (x : L)
    rw [Algebra.smul_def]
    rw [← hnd x, show c = d x * ∏ x' ∈ g.erase x, d x' from (Finset.mul_prod_erase g d hx).symm,
      map_mul, map_mul, div_eq_mul_inv]
    rw [show algebraMap S L (d x) * algebraMap S L (∏ x' ∈ g.erase x, d x') *
        (algebraMap S L (n x) * (algebraMap S L (d x))⁻¹) =
        algebraMap S L (∏ x' ∈ g.erase x, d x') * algebraMap S L (n x) *
          (algebraMap S L (d x) * (algebraMap S L (d x))⁻¹) by ring,
      mul_inv_cancel₀ (hdL x), mul_one]
  · exact ⟨0, by rw [map_zero, smul_zero]⟩
  · rintro x y - - ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, by rw [map_add, ha, hb, smul_add]⟩
  · rintro s x - ⟨a, ha⟩
    exact ⟨s * a, by rw [map_mul, ha, smul_comm, Algebra.smul_def s]⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **Normal models over basic opens.** -/
theorem exists_normal_model {B : Type} [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    {h : B} (hh : h ≠ 0)
    {D : Type} [CommRing D] [IsDomain D] [Algebra ℂ D] [Algebra B D] [IsScalarTower ℂ B D]
    [Algebra (Localization.Away h) D] [IsScalarTower B (Localization.Away h) D]
    [Module.Finite (Localization.Away h) D]
    (hinjD : Function.Injective (algebraMap (Localization.Away h) D)) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra ℂ C) (_ : Algebra B C)
      (_ : IsScalarTower ℂ B C) (_ : Module.Finite B C) (_ : IsIntegrallyClosed C)
      (_ : FaithfulSMul B C)
      (ρ : {w : AffPt C // w (algebraMap B C h) ≠ 0} → AffPt D),
      Continuous ρ ∧ IsClosedMap ρ ∧ Function.Surjective ρ ∧
      (∀ w, AffPt.comap (IsScalarTower.toAlgHom ℂ B D) (ρ w) =
        AffPt.comap (IsScalarTower.toAlgHom ℂ B C) w.1) ∧
      ∃ b₀ : B, b₀ ≠ 0 ∧ ∀ w w', ρ w = ρ w' → w.1 (algebraMap B C b₀) ≠ 0 → w = w' := by
  classical
  obtain ⟨S, hSfin, hSloc⟩ := exists_finite_model (D := D) h
  have hBD : Function.Injective (algebraMap B D) := by
    rw [IsScalarTower.algebraMap_eq B (Localization.Away h) D]
    exact hinjD.comp (IsLocalization.injective (Localization.Away h)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hh))
  have : Algebra.FiniteType ℂ S := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  set L := FractionRing S
  set C := integralClosure S L
  have hCfin : Module.Finite S C := finite_integralClosure_fractionRing ℂ S
  have : Module.Finite B C := Module.Finite.trans S C
  have : IsIntegrallyClosed C := integralClosure.isIntegrallyClosedOfFiniteExtension L
  have hSC : Function.Injective (algebraMap S C) := fun y z hyz =>
    IsFractionRing.injective S L (congrArg Subtype.val hyz)
  have hBS : Function.Injective (algebraMap B S) := fun y z hyz =>
    hBD (congrArg Subtype.val hyz)
  have hBC : Function.Injective (algebraMap B C) := by
    rw [IsScalarTower.algebraMap_eq B S C]; exact hSC.comp hBS
  have : FaithfulSMul B C := (faithfulSMul_iff_algebraMap_injective B C).2 hBC
  -- the conductor
  obtain ⟨c, hc, hcC⟩ := exists_conductor S
  have : Module.Finite B S := hSfin
  obtain ⟨t, b₀, hb₀, hct⟩ := exists_mul_eq_base hc (Algebra.IsIntegral.isIntegral (R := B) c)
  have hb₀C : ∀ x : C, ∃ y : S, algebraMap S C y = algebraMap B C b₀ * x := by
    intro x
    obtain ⟨y, hy⟩ := hcC x
    refine ⟨t * y, ?_⟩
    rw [map_mul, hy, IsScalarTower.algebraMap_apply B S C, ← hct, map_mul, Algebra.smul_def]
    ring
  -- `D` is `S[1/h]`
  have hloc : IsLocalization.Away (algebraMap B S h) D := by
    refine ⟨fun y => ?_, fun z => ?_, fun {a b} hab => ?_⟩
    · obtain ⟨n, hn⟩ := y.2
      rw [← hn, map_pow]
      change IsUnit (algebraMap B D h ^ n)
      rw [IsScalarTower.algebraMap_apply B (Localization.Away h) D]
      exact ((IsLocalization.Away.algebraMap_isUnit h).map _).pow n
    · obtain ⟨n, hn⟩ := hSloc z
      refine ⟨⟨⟨_, hn⟩, ⟨algebraMap B S h ^ n, n, rfl⟩⟩, ?_⟩
      change z * algebraMap B D h ^ n = algebraMap B D h ^ n * z
      ring
    · exact ⟨1, by rw [Subtype.ext (hab : (a : D) = b)]⟩
  obtain ⟨hσ, hσr⟩ := isOpenEmbedding_comap_away (R := S) (R' := D) (algebraMap B S h)
  set σ := AffPt.comap (IsScalarTower.toAlgHom ℂ S D)
  set π : AffPt C → AffPt S := AffPt.comap (IsScalarTower.toAlgHom ℂ S C)
  have : T2Space (AffPt S) := (locallyCompact_t2_affPt S).1
  have : LocallyCompactSpace (AffPt S) := (locallyCompact_t2_affPt S).2
  have hπprop : IsProperMap π := isProperMap_comap (φ := IsScalarTower.toAlgHom ℂ S C)
    (RingHom.finite_algebraMap.2 hCfin)
  have hπh : ∀ w : AffPt C, π w (algebraMap B S h) = w (algebraMap B C h) := fun w => by
    change w (algebraMap S C (algebraMap B S h)) = _
    rw [← IsScalarTower.algebraMap_apply]
  let eσ : AffPt D ≃ₜ Set.range σ := hσ.isEmbedding.toHomeomorph
  let ρ : {w : AffPt C // w (algebraMap B C h) ≠ 0} → AffPt D := fun w =>
    eσ.symm ⟨π w.1, by rw [hσr]; change π w.1 _ ≠ 0; rw [hπh]; exact w.2⟩
  have hσρ : ∀ w, σ (ρ w) = π w.1 := fun w =>
    congrArg Subtype.val (eσ.apply_symm_apply ⟨π w.1, _⟩)
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ρ, ?_, ?_, ?_, ?_, b₀, hb₀, ?_⟩
  · exact eσ.symm.continuous.comp ((hπprop.continuous.comp continuous_subtype_val).subtype_mk _)
  · -- closed: `π` restricted over the open set `range σ`
    have hcl := hπprop.isClosedMap.restrictPreimage (Set.range σ)
    have hset : {w : AffPt C | w (algebraMap B C h) ≠ 0} = π ⁻¹' Set.range σ := by
      ext w
      simp only [Set.mem_preimage, hσr, Set.mem_ofPred_eq, hπh]
    let k : {w : AffPt C // w (algebraMap B C h) ≠ 0} ≃ₜ π ⁻¹' Set.range σ := Homeomorph.setCongr hset
    have : ρ = eσ.symm ∘ (Set.range σ).restrictPreimage π ∘ k := by
      funext w; rfl
    rw [this]
    exact eσ.symm.isClosedMap.comp (hcl.comp k.isClosedMap)
  · intro u
    have : Algebra.FiniteType ℂ C := Algebra.FiniteType.trans (S := S) inferInstance inferInstance
    obtain ⟨w, hw⟩ := exists_affPt_lift hSC (σ u)
    have hwh : w (algebraMap B C h) ≠ 0 := by
      rw [← hπh, show π w = σ u from hw]
      have : σ u ∈ Set.range σ := ⟨u, rfl⟩
      rw [hσr] at this; exact this
    refine ⟨⟨w, hwh⟩, hσ.injective ?_⟩
    rw [hσρ]; exact hw
  · intro w
    ext b
    have := congrArg (fun y : AffPt S => y (algebraMap B S b)) (hσρ w)
    change (ρ w) (algebraMap S D (algebraMap B S b)) = w.1 (algebraMap S C (algebraMap B S b)) at this
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
    exact this
  · intro w w' hww' hb
    have hπ : π w.1 = π w'.1 := by rw [← hσρ, ← hσρ, hww']
    have hb' : w'.1 (algebraMap B C b₀) = w.1 (algebraMap B C b₀) := by
      have := congrArg (fun y : AffPt S => y (algebraMap B S b₀)) hπ
      change w.1 (algebraMap S C (algebraMap B S b₀)) = w'.1 (algebraMap S C (algebraMap B S b₀)) at this
      rw [← IsScalarTower.algebraMap_apply] at this
      exact this.symm
    apply Subtype.ext
    ext x
    obtain ⟨y, hy⟩ := hb₀C x
    have h1 := congrArg (fun z : AffPt S => z y) hπ
    change w.1 (algebraMap S C y) = w'.1 (algebraMap S C y) at h1
    rw [hy, map_mul, map_mul, hb'] at h1
    exact mul_left_cancel₀ (hb'.symm ▸ hb) h1

end Artin

end StableAdams.EtaleHomotopyType
