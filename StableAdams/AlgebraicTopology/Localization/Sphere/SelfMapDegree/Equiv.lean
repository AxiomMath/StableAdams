module

public import StableAdams.AlgebraicTopology.Localization.Sphere.SelfMapDegree.EuclideanSphere
public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Existence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree of homotopy classes of self-maps of the localized sphere

> Let `p` be prime, `d ≥ 2`, `A = ℤ_{(p)}`, and `ℓ : S^d → Y` be the simply connected CW
> localization. There is a bijection `deg : [Y, Y]_* → A` with `deg(id) = 1` and
> `deg(gf) = deg(g) deg(f)`. Its invertible classes are exactly the classes with unit degree.

Models and conventions (nothing is redefined).
* `d = k + 2`; `S^d` is the Euclidean unit sphere `USphere d` (coordinates `ULift (Fin (d + 1))`,
  universe `u`), pointed at the image of the north pole, with its Tau Ceti CW structure
  (`spherePt`).
* `A = ℤ_{(p)} = PLocal.R p` (`Localization.AtPrime`),
  via `equivPLocal p : (Spos p)⁻¹ℤ ≃ ℤ_{(p)}`.
* `Y = L_S S^d = SphereDegree.LS (Spos p) (spherePt d)`, `ℓ = η = SphereDegree.eta`, the
  localization (simply connected, pointed Hausdorff CW type: `localization_values`).
* `[Y, Y]_* = PtEnd y₀ = CompactTest.PtHomotopyClasses y₀ y₀` (Mathlib `HomotopicRel` rel the
  basepoint), a monoid under composition; "invertible classes" are its units, equivalently classes
  with a pointed homotopy inverse, equivalently classes of based homotopy self-equivalences.
* `π_d` is Mathlib's cubical `π_`, written additively.

Route: `θ : π_d(S^d) ≅ ℤ` with `θ(u) = 1` for the tautological class `u`;
the coordinate `c : π_d(Y) ≅ π_d(S^d) ⊗ A ≅ ℤ ⊗ A ≅ A`
(the localization isomorphism on homotopy groups, `θ ⊗ id`, `TensorProduct.lid`) has `c(ℓ_* u) = 1`; the degree is
`deg [f] = c(f_*(ℓ_* u))`, equal to `c ∘ ([S^d, Y]_* ≅ π_d Y) ∘ ([Y, Y]_* ≅ [S^d, Y]_*)`, a
composite of bijections (spherical–cubical representability and the local-target universal
property `bijective_restrictClass`); `g_*` is multiplication by `deg g` in the coordinate
(additive endomorphisms of `A` are multiplications), whence multiplicativity; units via the monoid
isomorphism. The abstract argument also applies
to any pointed `ℓ : S^d → Y` with those two inputs.

`d ≥ 2` is written `d = k + 2`.
-/

open StableAdams.ArithmeticFractureSquare.CompactTest TensorProduct
open scoped Topology Topology.Homotopy unitInterval

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree

/-! ### The abstract package for any pointed `ℓ : S^d → Y` -/

/-! ### The `p`-local sphere -/

variable (p : ℕ) [Fact p.Prime] (k : ℕ)

/-- `Y = L_{(p)} S^d`, `d = k + 2`. -/
abbrev Yloc : Type u :=
  SphereDegree.LS.{u} (LocalizationCalculus.Spos p) (spherePt.{u} (k + 2))

/-- The basepoint of `Y`. -/
abbrev yBase : Yloc.{u} p k :=
  SphereDegree.lsBase.{u} (LocalizationCalculus.Spos p) (spherePt.{u} (k + 2))

/-- The localization `ℓ = η : S^d → Y`. -/
abbrev ell : C(USphere.{u} (k + 2), Yloc.{u} p k) :=
  SphereDegree.eta.{u} (LocalizationCalculus.Spos p) (spherePt.{u} (k + 2))

theorem ell_base : ell.{u} p k (uBase.{u} (k + 2)) = yBase.{u} p k :=
  SphereDegree.eta_base.{u} _ _

/-- The ring isomorphism `(Spos p)⁻¹ℤ ≃+* ℤ_{(p)}`. -/
abbrev ringEquiv : LocalizationCalculus.R (LocalizationCalculus.Spos p) ≃+* PLocal.R p :=
  (LocalizationCalculus.equivPLocal p).toRingEquiv

/-- A chosen normalization `θ : π_d(S^d) ≃+ ℤ`, `θ(u) = 1`. -/
def theta : Additive (π_ (k + 2) (USphere.{u} (k + 2)) (uBase.{u} (k + 2))) ≃+ ℤ :=
  Classical.choose (exists_addEquiv_int_uClass.{u} k)

theorem theta_uClass : theta.{u} k (Additive.ofMul (uClass.{u} k)) = 1 :=
  Classical.choose_spec (exists_addEquiv_int_uClass.{u} k)

/-- The localization isomorphism `π_d(S^d) ⊗ ℤ_{(p)} ≅ π_d(Y)`. -/
def piTensorY :
    Additive (π_ (k + 2) (USphere.{u} (k + 2)) (uBase.{u} (k + 2))) ⊗[ℤ] PLocal.R p ≃ₗ[ℤ]
      Additive (π_ (k + 2) (Yloc.{u} p k) (yBase.{u} p k)) :=
  NilpotentLocalization.piTensorEquiv (LocalizationCalculus.Spos p) (ringEquiv p)
    (spherePt.{u} (k + 2)) (isClosedHEP_base.{u, u} (k + 2)) (hasPointedCWType_base.{u} (k + 2)) k

/-- **The normalized coordinate** `c : π_d(Y) ≅ π_d(S^d) ⊗ A ≅ ℤ ⊗ A ≅ A`. -/
def coord : Additive (π_ (k + 2) (Yloc.{u} p k) (yBase.{u} p k)) ≃+ PLocal.R p :=
  (piTensorY.{u} p k).symm.toAddEquiv.trans
    ((TensorProduct.congr (theta.{u} k).toIntLinearEquiv (LinearEquiv.refl ℤ (PLocal.R p))).toAddEquiv.trans
      (TensorProduct.lid ℤ (PLocal.R p)).toAddEquiv)

/-- The coordinate of `e = ℓ_*(u)` is `1`. -/
theorem coord_ell_uClass :
    coord.{u} p k (Additive.ofMul (HomotopyGroup.map (ell.{u} p k) (ell_base.{u} p k)
      (uClass.{u} k))) = 1 := by
  have h1 : (piTensorY.{u} p k).symm (Additive.ofMul (HomotopyGroup.map (ell.{u} p k)
      (ell_base.{u} p k) (uClass.{u} k))) = Additive.ofMul (uClass.{u} k) ⊗ₜ 1 :=
    NilpotentLocalization.piTensorEquiv_symm_eta (LocalizationCalculus.Spos p) (ringEquiv p)
      (spherePt.{u} (k + 2)) _ _ k (Additive.ofMul (uClass.{u} k))
  change TensorProduct.lid ℤ (PLocal.R p) (TensorProduct.congr (theta.{u} k).toIntLinearEquiv
    (LinearEquiv.refl ℤ (PLocal.R p)) ((piTensorY.{u} p k).symm _)) = 1
  rw [h1, TensorProduct.congr_tmul, LinearEquiv.refl_apply, AddEquiv.coe_toIntLinearEquiv,
    theta_uClass, TensorProduct.lid_tmul, one_smul]

/-- Restriction along `ℓ` is the restriction `restrictClass`. -/
theorem restrictAlong_eq :
    restrictAlong (ell.{u} p k) (ell_base.{u} p k) (yBase.{u} p k) =
      StrictLocalizationUniversality.restrictClass.{u} (LocalizationCalculus.Spos p)
        (yBase.{u} p k) (spherePt.{u} (k + 2)) := by
  funext a
  induction a using Quotient.inductionOn with
  | h g => rfl

/-- **Local-target universal property**: `[Y, Y]_* → [S^d, Y]_*` is bijective. -/
theorem bijective_restrictAlong :
    Function.Bijective (restrictAlong (ell.{u} p k) (ell_base.{u} p k) (yBase.{u} p k)) := by
  rw [restrictAlong_eq]
  obtain ⟨-, -, -, hloc⟩ := NilpotentLocalization.localization_values.{u}
    (LocalizationCalculus.Spos p) (spherePt.{u} (k + 2)) (isClosedHEP_base.{u, u} (k + 2))
    (hasPointedCWType_base.{u} (k + 2))
  exact StrictLocalizationUniversality.bijective_restrictClass.{u, u} _ _ _ hloc

/-- **The degree** `deg : [Y, Y]_* → ℤ_{(p)}`, `deg [f] = c(f_*(ℓ_* u))`. -/
def degree : PtEnd (yBase.{u} p k) → PLocal.R p :=
  deg (uClass.{u} k) (ell.{u} p k) (ell_base.{u} p k) (coord.{u} p k)

/-- The degree as a monoid isomorphism `[Y, Y]_* ≃* ℤ_{(p)}`. -/
def degreeEquiv : PtEnd (yBase.{u} p k) ≃* PLocal.R p :=
  degEquiv (addMonoidHom_apply_eq_mul (ringEquiv p)) (coord_ell_uClass.{u} p k)
    (bijective_restrictAlong.{u} p k) (bijective_evalClass.{u} k _)

theorem degreeEquiv_apply (a : PtEnd (yBase.{u} p k)) : degreeEquiv.{u} p k a = degree.{u} p k a :=
  rfl

end StableAdams.ArithmeticFractureSquare.LocalizedSphereDegree
