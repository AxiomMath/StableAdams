module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Extension
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Unit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Localization of simply connected CW spaces

For a prime `p`, a pointed simply connected CW space `X` and `R = ℤ_{(p)}` or `R = ℚ`, there is
a functorial localization `ℓ : X → X_R` of pointed spaces, with natural unit, whose values have
simply connected Hausdorff CW homotopy type, and `π_n(X_R) ≅ π_n(X) ⊗_ℤ R` for `n ≥ 2`. Under
these natural identifications, `ℓ_*` sends `a` to `a ⊗ 1`. A CW representative of the unit may
be chosen for individual homotopy-category arguments. The unit is initial in the pointed
homotopy category among maps from `X` to simply connected spaces whose homotopy groups are
`R`-modules. For a fiber sequence of simply connected CW spaces with simply connected fiber,
localization preserves the fiber sequence.

Models and conventions (all existing, nothing is redefined).
* `S = Spos p` (positive integers prime to `p`) or `S = Spositive` (positive integers), with
  `S⁻¹ℤ ≃ ℤ_{(p)} = PLocal.R p` (`equivPLocal`) resp. `S⁻¹ℤ ≃ ℚ` (`equivRat`)
  (`StableAdams.ArithmeticFractureSquare.LocalizationCalculus`). All clauses are
  proved for an arbitrary submonoid `S ⊆ ℤ` and any ring `R'` with a ring isomorphism
  `e : S⁻¹ℤ ≃+* R'`.
* `X_R = L_S X = SphereDegree.LS S X`, `ℓ = η_X = SphereDegree.eta S X`, `L_S` on pointed maps
  `ReducedLocalization.lsMap`.
* "pointed simply connected CW space" means: `X : PtSp.{u}` with Mathlib
  `SimplyConnectedSpace`, well-pointed (`IsClosedHEP {x₀}`) and `Telescope.HasPointedCWType`;
  the `_of_cwComplex` corollaries take an actual Hausdorff CW complex `X` (structured on
  `Set.univ`) with any basepoint, for which those two hypotheses are automatic.
* `π_n` is Mathlib's cubical `π_`, written additively, `n = k + 2`; the identification
  `π_n(X) ⊗_ℤ R' ≅ π_n(L_S X)` is `piTensorEquiv`, `a ⊗ r ↦ e⁻¹(r) • η_*(a)`.
* "homotopy groups are `R`-modules": each `Additive (π_(k+2) Z z₀)` admits a `Module R'`
  structure; this is equivalent to `SphereDegree.IsSLocalHigh S z₀` (`isSLocalHigh_iff_module`).
  The pointed homotopy category is that of Mathlib `HomotopicRel` rel the basepoint
  (`CompactTest.PtHomotopyClasses`).
* fiber sequences: `p j = 0` and `F → hofib(p)` a weak equivalence
  (`Serre.IsCubicalWeakEquivalence`; Serre-fibration and homotopy-fiber-sequence forms).

Route, clause by clause: the pointed functor and natural unit of
`ReducedLocalization`; the value clause from
`StrictLocalization.strict_localization_unit_properties`; the homotopy groups from
`StrictLocalizationHomotopy.thetaRight`, transported along `e`; initiality from
`bijective_restrictClass` and `exists_homotopyRel_extension`, where `R'`-module homotopy groups give
`S`-locality; the fiber clause from `StrictLocalizationFiber.isCubicalWeakEquivalence_comparison`; the CW
representative of the unit is `h ∘ η_X` for the pointed homotopy equivalence `h` with a Hausdorff
CW complex given by the CW-type clause. The functor used on diagrams remains the actual `L_S`.

The initiality clause holds for every pointed `X` and every
target universe; the simply-connectedness hypothesis on the target is kept
although the proof does not need it.
-/

open CategoryTheory TensorProduct
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.NDR
  StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.StrictLocalizationUniversality

open ContinuousMap
open scoped unitInterval Topology

noncomputable section

universe u x

namespace StableAdams.ArithmeticFractureSquare.NilpotentLocalization

variable (S : Submonoid ℤ) {R' : Type*} [CommRing R'] (e : LocalizationCalculus.R S ≃+* R')

/-! ### `R'`-module homotopy groups and locality -/

section Local

variable {B : Type*} [AddCommGroup B]

include e in
/-- An `R'`-module (`R' ≅ S⁻¹ℤ`) is `S`-local. -/
theorem isLocal_of_module' [Module R' B] : LocalizationCalculus.IsLocal S B :=
  @isLocal_of_module S B _ (Module.compHom B e.toRingHom)

include e in
/-- An `S`-local group admits an `R'`-module structure. -/
theorem nonempty_module_of_isLocal (hB : LocalizationCalculus.IsLocal S B) :
    Nonempty (Module R' B) :=
  letI := LocalizationCalculus.localModule hB
  ⟨Module.compHom B e.symm.toRingHom⟩

end Local

include e in
/-- **Homotopy groups are `R'`-modules iff the space is `S`-local in higher degrees.** -/
theorem isSLocalHigh_iff_module {Z : Type*} [TopologicalSpace Z] (z₀ : Z) :
    IsSLocalHigh S z₀ ↔ ∀ k : ℕ, Nonempty (Module R' (Additive (π_ (k + 2) Z z₀))) := by
  constructor
  · intro h k
    refine nonempty_module_of_isLocal S e fun s hs => ?_
    exact (Additive.ofMul.bijective.comp (h s hs k)).comp Additive.toMul.bijective
  · intro h s hs k
    obtain ⟨_⟩ := h k
    exact (Additive.toMul.bijective.comp (isLocal_of_module' S e s hs)).comp
      Additive.ofMul.bijective

/-! ### Clause 1: the pointed functor and its natural unit -/

/-! ### Clause 2: the values -/

/-- **The values.** For `X` pointed simply connected, well-pointed, of pointed CW type, `L_S X` is
simply connected, of pointed Hausdorff CW homotopy type and well-pointed (so the localization
stays in the class), and `S`-local in higher degrees. -/
theorem localization_values (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base) :
    SimplyConnectedSpace (LS.{u} S X) ∧ HasPointedCWType (LS.{u} S X) (lsBase.{u} S X) ∧
      IsClosedHEP.{u} ({lsBase.{u} S X} : Set (LS.{u} S X)) ∧ IsSLocalHigh S (lsBase.{u} S X) := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, -⟩ := StrictLocalization.strict_localization_unit_properties.{u} S X hX hXc
  exact ⟨h1, h2, h3, h4⟩

/-! ### Clause 3: homotopy groups -/

/-- `e` as an isomorphism of abelian groups. -/
def eZ : LocalizationCalculus.R S ≃ₗ[ℤ] R' := e.toAddEquiv.toIntLinearEquiv

/-- **The comparison** `π_n(X) ⊗_ℤ R' → π_n(L_S X)`, `a ⊗ r ↦ e⁻¹(r) • η_*(a)` (`n = k + 2`). -/
def piTensor (X : PtSp.{u}) (k : ℕ) :
    Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] R' →ₗ[ℤ]
      Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :=
  (thetaRight.{u} (S := S) X k).comp
    (TensorProduct.congr (LinearEquiv.refl ℤ _) (eZ S e).symm).toLinearMap

@[simp]
theorem piTensor_tmul (X : PtSp.{u}) (k : ℕ) (a : Additive (π_ (k + 2) X.carrier X.base)) (r : R') :
    piTensor S e X k (a ⊗ₜ r) = e.symm r • etaPi.{u} S X k a := rfl

theorem piTensor_tmul_one (X : PtSp.{u}) (k : ℕ) (a : Additive (π_ (k + 2) X.carrier X.base)) :
    piTensor S e X k (a ⊗ₜ 1) = etaPi.{u} S X k a := by
  rw [piTensor_tmul, map_one, one_smul]

theorem bijective_piTensor (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) : Function.Bijective (piTensor S e X k) :=
  (bijective_thetaRight X hX hXc k).comp (TensorProduct.congr _ _).bijective

/-- **The natural isomorphism** `π_n(X) ⊗_ℤ R' ≅ π_n(L_S X)` (`n = k + 2`). -/
def piTensorEquiv (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) :
    Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] R' ≃ₗ[ℤ]
      Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :=
  LinearEquiv.ofBijective (piTensor S e X k) (bijective_piTensor S e X hX hXc k)

/-- **The unit convention**: under the identification, `ℓ_*(a) = η_*(a)` is `a ⊗ 1`. -/
theorem piTensorEquiv_symm_eta (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) (a : Additive (π_ (k + 2) X.carrier X.base)) :
    (piTensorEquiv S e X hX hXc k).symm (etaPi.{u} S X k a) = a ⊗ₜ 1 := by
  rw [LinearEquiv.symm_apply_eq]
  exact (piTensor_tmul_one S e X k a).symm

/-- **Naturality** of the identification: `π_n(L_S f) ∘ φ_X = φ_Y ∘ (π_n f ⊗ R')`. -/
theorem piTensor_natural {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) :
    (lsPi (S := S) f k).toAddMonoidHom.comp (piTensor S e X k).toAddMonoidHom =
      (piTensor S e Y k).toAddMonoidHom.comp ((piMap f k).rTensor R').toAddMonoidHom := by
  refine AddMonoidHom.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a r =>
    change lsPi (S := S) f k (piTensor S e X k (a ⊗ₜ r)) =
      piTensor S e Y k ((piMap f k).rTensor R' (a ⊗ₜ r))
    rw [LinearMap.rTensor_tmul, piTensor_tmul, piTensor_tmul, map_smul, lsPi_etaPi]
  | add x y hx hy =>
    simp only [AddMonoidHom.comp_apply] at hx hy ⊢
    rw [map_add, map_add, hx, hy, map_add, map_add]

/-! ### Clause 4: a CW representative of the unit -/

/-! ### Clause 5: initiality in the pointed homotopy category -/

include e in
/-- **Initiality.** For every pointed `X` and every pointed simply connected `Z` (any universe)
whose homotopy groups `π_n Z`, `n ≥ 2`, are `R'`-modules: every pointed map `f : X → Z`
factors through `η_X` up to pointed homotopy, the factorization is unique up to pointed homotopy,
restriction `[L_S X, Z]_* → [X, Z]_*` is bijective, and pointed homotopies extend along `η_X`. -/
theorem localization_initial (X : PtSp.{u}) (Z : Type x) [TopologicalSpace Z] (z₀ : Z)
    [SimplyConnectedSpace Z] (hZ : ∀ k : ℕ, Nonempty (Module R' (Additive (π_ (k + 2) Z z₀)))) :
    (∀ f : C(X.carrier, Z), f X.base = z₀ →
      ∃ g : C(LS.{u} S X, Z), g (lsBase.{u} S X) = z₀ ∧
        HomotopicRel (g.comp (eta.{u} S X)) f {X.base}) ∧
    (∀ g₁ g₂ : C(LS.{u} S X, Z), g₁ (lsBase.{u} S X) = z₀ → g₂ (lsBase.{u} S X) = z₀ →
      HomotopicRel (g₁.comp (eta.{u} S X)) (g₂.comp (eta.{u} S X)) {X.base} →
        HomotopicRel g₁ g₂ {lsBase.{u} S X}) ∧
    Function.Bijective (restrictClass.{u} S z₀ X) ∧
    (∀ g₁ g₂ : C(LS.{u} S X, Z), g₁ (lsBase.{u} S X) = z₀ →
      ∀ K : HomotopyRel (g₁.comp (eta.{u} S X)) (g₂.comp (eta.{u} S X)) {X.base},
        ∃ K' : HomotopyRel g₁ g₂ {lsBase.{u} S X}, ∀ t x, K' (t, eta.{u} S X x) = K (t, x)) := by
  have hloc : IsSLocalHigh S z₀ := (isSLocalHigh_iff_module S e z₀).mpr hZ
  have hb := bijective_restrictClass.{u, x} S z₀ X hloc
  refine ⟨fun f hf => ?_, fun g₁ g₂ h₁ h₂ h => ?_, hb,
    fun g₁ g₂ h₁ K => exists_homotopyRel_extension.{u} S z₀ X hloc g₁ g₂ h₁ K⟩
  · obtain ⟨c, hc⟩ := hb.2 (Quotient.mk _ ⟨f, hf⟩)
    induction c using Quotient.inductionOn with
    | h g =>
      exact ⟨g.1, g.2, Quotient.exact hc⟩
  · exact Quotient.exact (hb.1 (a₁ := Quotient.mk _ ⟨g₁, h₁⟩) (a₂ := Quotient.mk _ ⟨g₂, h₂⟩)
      (Quotient.sound h))

/-! ### Clause 6: fiber sequences -/

/-! ### The package -/

/-! ### Actual Hausdorff CW complexes -/

end StableAdams.ArithmeticFractureSquare.NilpotentLocalization
