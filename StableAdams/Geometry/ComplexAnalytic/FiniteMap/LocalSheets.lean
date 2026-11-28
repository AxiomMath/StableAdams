module

public import Mathlib.FieldTheory.Separable
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Geometry.ComplexAnalytic.FiniteMap.LocalRoots

@[expose] public section

/-!
# Fibres, roots and local sheets of a finite map

Fix `π : E → ℂⁿ`, a function `c : E → ℂ`, a family `p : ℂⁿ → ℂ[X]` of monic polynomials and a set
`Z ⊆ ℂⁿ`. Assume that for `y ∉ Z`:
* `p y` is separable;
* `c` is injective on the fibre `π⁻¹ y` (finite);
* `c` maps the fibre onto the roots of `p y`.

Then:
* `eq_prod_fibre`: `p y = ∏_{z ∈ π⁻¹ y} (X - c z)` for `y ∉ Z`;
* `exists_local_root_fun`: if `(y, T) ↦ (p y).eval T` is analytic, each simple root of `p y₁`
  (`y₁ ∉ Z`) continues to a root function, continuous near `y₁` and complex differentiable at every
  point near `y₁` off `Z`.
-/

noncomputable section

open Filter Topology Polynomial

namespace StableAdams.EtaleHomotopyType

namespace AnalyticLocal

variable {n : ℕ} {E : Type*} {π : E → Fin n → ℂ} {c : E → ℂ} {p : (Fin n → ℂ) → ℂ[X]}
  {Z : Set (Fin n → ℂ)}

/-- **The fibrewise polynomial is the product over the fibre.** -/
theorem eq_prod_fibre (hmon : ∀ y, (p y).Monic) {y : Fin n → ℂ} (hsep : (p y).Separable)
    (hfin : (π ⁻¹' {y}).Finite) (hinj : Set.InjOn c (π ⁻¹' {y}))
    (hroot : ∀ t, (p y).IsRoot t ↔ ∃ z, π z = y ∧ c z = t) :
    p y = ∏ z ∈ hfin.toFinset, (X - C (c z)) := by
  classical
  have hspl := IsAlgClosed.splits (p y)
  rw [hspl.eq_prod_roots_of_monic (hmon y)]
  have hnd : (p y).roots.Nodup := nodup_roots hsep
  have hroots : (p y).roots = (hfin.toFinset.image c).val := by
    refine (Multiset.Nodup.ext hnd (Finset.nodup _)).2 fun t => ?_
    rw [mem_roots (hmon y).ne_zero, hroot]
    simp only [Finset.mem_val, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_preimage,
      Set.mem_singleton_iff]
  rw [hroots]
  change (Multiset.map (fun a => X - C a) (Finset.image c hfin.toFinset).val).prod = _
  rw [← Finset.prod_eq_multiset_prod, Finset.prod_image]
  intro z hz w hw hzw
  exact hinj ((Set.Finite.mem_toFinset _).1 hz) ((Set.Finite.mem_toFinset _).1 hw) hzw

/-- The `T`-derivative of `(y, T) ↦ (p y).eval T`. -/
lemma fderiv_snd_eq {y : Fin n → ℂ} {t : ℂ} {L : (Fin n → ℂ) × ℂ →L[ℂ] ℂ}
    (hL : HasFDerivAt (fun q : (Fin n → ℂ) × ℂ => (p q.1).eval q.2) L (y, t)) :
    L (0, 1) = (p y).derivative.eval t := by
  have h1 : HasDerivAt (fun s : ℂ => (y, s)) ((0 : Fin n → ℂ), (1 : ℂ)) t :=
    (hasDerivAt_const t y).prodMk (hasDerivAt_id t)
  have h2 : HasDerivAt (fun s => (p y).eval s) (L (0, 1)) t := hL.comp_hasDerivAt t h1
  exact h2.unique (Polynomial.hasDerivAt (p y) t)

/-- **Holomorphic local root functions.** -/
theorem exists_local_root_fun
    (hF : ∀ q : (Fin n → ℂ) × ℂ, AnalyticAt ℂ (fun q : (Fin n → ℂ) × ℂ => (p q.1).eval q.2) q)
    (hsep : ∀ y ∉ Z, (p y).Separable) {y₁ : Fin n → ℂ} {t₁ : ℂ} (hroot : (p y₁).IsRoot t₁)
    (hder : (p y₁).derivative.eval t₁ ≠ 0) :
    ∃ r : (Fin n → ℂ) → ℂ, r y₁ = t₁ ∧ (∀ᶠ y in 𝓝 y₁, ContinuousAt r y) ∧
      (∀ᶠ y in 𝓝 y₁, (p y).IsRoot (r y)) ∧ (∀ᶠ y in 𝓝 y₁, y ∉ Z → DifferentiableAt ℂ r y) := by
  set F : (Fin n → ℂ) × ℂ → ℂ := fun q => (p q.1).eval q.2
  have hS : ∀ q, HasStrictFDerivAt F (fderiv ℂ F q) q := fun q => (hF q).hasStrictFDerivAt
  have hL : fderiv ℂ F (y₁, t₁) (0, 1) ≠ 0 := by
    rw [fderiv_snd_eq (hS (y₁, t₁)).hasFDerivAt]; exact hder
  obtain ⟨r, hr0, hrc, hrF⟩ := exists_local_root (hS (y₁, t₁)) hL
  have hF0 : F (y₁, t₁) = 0 := hroot
  have hrF' : ∀ᶠ y in 𝓝 y₁, (p y).IsRoot (r y) := by
    filter_upwards [hrF] with y hy
    change F (y, r y) = 0
    rw [hy, hF0]
  refine ⟨r, hr0, hrc, hrF', ?_⟩
  filter_upwards [hrc.eventually_nhds, hrF'.eventually_nhds] with y hyc hyF hyZ
  have hroot' : (p y).IsRoot (r y) := hyF.self_of_nhds
  have hder' : (p y).derivative.eval (r y) ≠ 0 := by
    have := (hsep y hyZ).eval₂_derivative_ne_zero (RingHom.id ℂ) (x := r y) (by
      simpa [eval₂_id] using hroot')
    simpa [eval₂_id] using this
  have hL' : fderiv ℂ F (y, r y) (0, 1) ≠ 0 := by
    rw [fderiv_snd_eq (hS (y, r y)).hasFDerivAt]; exact hder'
  refine differentiableAt_of_implicit' (hS (y, r y)) hL' hyc.self_of_nhds rfl ?_
  filter_upwards [hyF] with y' hy'
  rw [show F (y', r y') = 0 from hy', show F (y, r y) = 0 from hroot']

end AnalyticLocal

end StableAdams.EtaleHomotopyType
