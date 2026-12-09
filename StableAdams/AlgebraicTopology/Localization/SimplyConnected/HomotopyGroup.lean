module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Functor
public import StableAdams.RingTheory.Localization.Int.PositiveSubmonoid
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Topology.Homotopy.HomotopyGroup.Map
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.SourceSimplyConnected
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Unit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of the strict localization `L_S X`

For pointed simply connected CW-type `X` and `n ≥ 2`, the formula
`θ_{X,n} : π_nX ⊗_ℤ R → π_n(L_S X)`, `a ⊗ r ↦ r η_{X*}(a)`, defines a natural `R`-linear
isomorphism. Its inverse identifies `η_{X*}(a)` with `a ⊗ 1`. The strict `L_S` sends weak
equivalences between these spaces to weak equivalences.

Models and conventions (all existing, nothing is redefined).
* `L_S`, `η`, the basepoint `lsBase` and `L_S` on pointed maps (`lsMap`) are those of
  `StableAdams.ArithmeticFractureSquare.SphereDegree` and `StableAdams.ArithmeticFractureSquare.ReducedLocalization`.
* "pointed simply connected CW type" means: `X : PtSp.{u}`, Mathlib `SimplyConnectedSpace`, well-pointed
  (`IsClosedHEP {x₀}`) and `Telescope.HasPointedCWType`.
* `R = S⁻¹ℤ = LocalizationCalculus.R S`; `n = k + 2`; `π_n` is Mathlib's cubical `π_`, written
  additively; homology is singular homology with coefficients `ULift R`.
* the `R`-module structure on `π_n(L_S X)` is `LocalizationCalculus.localModule` of its
  `S`-locality (`isLocal_pi`).
* weak equivalence = `Serre.IsCubicalWeakEquivalence` (bijective on `π₀` and on every `π_n` at
  every basepoint; equivalent to Mathlib-style `IsWeakHomotopyEquivalence` by
  `SingularCounitTriad.isCubicalWeakEquivalence_iff`).

Route: `π_n(L_S X)` is `S`-local by the generator lifting theorem
(`isSLocalHigh_LS`), hence an `R`-module; `θ` is the universal scalar extension
`LinearMap.liftBaseChange` of `η_*`; as `ℤ`-linear map it is `μ ∘ (R ⊗ η_*)` where
`μ : R ⊗ B ≅ B` for the local `B = π_n(L_S X)` (`bijective_mu`); `R ⊗ η_*` is bijective by
`simply_connected_r_homology_homotopy_comparison` applied to `η_X` (an `R`-homology equivalence
of simply connected CW-type spaces by `strict_localization_unit_properties`). Naturality is checked on `r ⊗ a` from naturality
of `η`; preservation of weak equivalences follows from the natural square and, for `π₀`, `π₁` and
other basepoints, from simple connectivity and basepoint change (`Serre.basepointChange`).

The tensor product is written `R ⊗[ℤ] π_nX` (the order
carrying Mathlib's `R`-module structure); the `π_nX ⊗_ℤ R` form is
`thetaRight = θ ∘ (π_nX ⊗ R ≅ R ⊗ π_nX)` with `thetaRight_tmul : a ⊗ r ↦ r • η_*(a)`; the inverse
of `θ` sends `η_*(a)` to `1 ⊗ a` (`thetaEquiv_symm_eta`).
-/

open CategoryTheory TensorProduct AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.SphereDegree StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope
open StableAdams.ArithmeticFractureSquare.ReducedLocalization
open scoped Topology Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy

/-! ### Generic lemmas -/

section Generic

/-- The root (`TauCeti` port) and `StableAdams.CubicalRelativeHomotopy` induced maps agree; bijectivity transfers from the
`rfl`-based `StableAdams.CubicalRelativeHomotopy` form to any basepoint equation. -/
theorem bijective_map_of_bijective_sffc01 {N : Type*} {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (g : C(A, B)) {a : A} {b : B} (hg : g a = b)
    (h : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g (rfl : g a = g a))) :
    Function.Bijective (HomotopyGroup.map (N := N) g hg) := by
  subst hg
  have : (HomotopyGroup.map (N := N) g (rfl : g a = g a)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g rfl :=
    funext (SimplyConnectedRComparison.map_eq_sffc01 g rfl)
  rw [this]
  exact h

theorem bijective_sffc01_of_bijective_map {N : Type*} {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (g : C(A, B)) {a : A} {b : B} (hg : g a = b)
    (h : Function.Bijective (HomotopyGroup.map (N := N) g hg)) :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g (rfl : g a = g a)) := by
  subst hg
  have : (HomotopyGroup.map (N := N) g (rfl : g a = g a)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := N) g rfl :=
    funext (SimplyConnectedRComparison.map_eq_sffc01 g rfl)
  rw [← this]
  exact h

/-- **Weak equivalences between simply connected spaces.** A map of simply connected spaces is a
cubical weak equivalence as soon as it is bijective on `π_n` for all `n ≥ 2` at one basepoint
(the component and fundamental-group tests are automatic; other basepoints by basepoint
change). -/
theorem isCubicalWeakEquivalence_of_simplyConnected {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [SimplyConnectedSpace A] [SimplyConnectedSpace B] (g : C(A, B))
    (a₀ : A)
    (h : ∀ k : ℕ, Function.Bijective
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) g (rfl : g a₀ = g a₀))) :
    Serre.IsCubicalWeakEquivalence g := by
  refine ⟨fun b => ⟨a₀, PathConnectedSpace.joined _ _⟩,
    fun e e' _ => PathConnectedSpace.joined e e', fun n e => ?_⟩
  rcases n with _ | _ | k
  · have : Subsingleton (π_ 0 A e) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    have : Subsingleton (π_ 0 B (g e)) := HomotopyGroup.pi0EquivZerothHomotopy.subsingleton
    exact Function.bijective_of_subsingleton' _
  · have := SphereDegreeGen.subsingleton_pi1_of_simplyConnected (X := A) e
    have := SphereDegreeGen.subsingleton_pi1_of_simplyConnected (X := B) (g e)
    exact Function.bijective_of_subsingleton' _
  · let δ : Path a₀ e := PathConnectedSpace.somePath a₀ e
    let bc := Serre.basepointChange δ (k + 2)
    let bc' := Serre.basepointChange (((δ.map g.continuous).cast (rfl : g a₀ = g a₀).symm
      (rfl : g e = g e).symm)) (k + 2)
    have key : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) g (rfl : g e = g e) =
        bc' ∘ StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (k + 2)) g (rfl : g a₀ = g a₀) ∘ bc.symm := by
      funext d
      have := Serre.basepointChange_map' g (rfl : g a₀ = g a₀) (rfl : g e = g e) δ (k + 2)
        (bc.symm d)
      simp only [Function.comp_apply]
      rw [this]
      exact congrArg _ (bc.apply_symm_apply d).symm
    rw [key]
    exact bc'.bijective.comp ((h k).comp bc.symm.bijective)

end Generic

/-! ### The `R`-module `π_n(L_S X)` -/

variable (S : Submonoid ℤ)

/-- **`π_n(L_S X)` is `S`-local** (`n = k + 2`), by the generator lifting theorem. -/
theorem isLocal_pi (X : PtSp.{u}) (k : ℕ) :
    LocalizationCalculus.IsLocal S (Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X))) :=
  fun s hs => by
    have h := StrictLocalization.isSLocalHigh_LS.{u} S X s hs k
    exact (Additive.ofMul.bijective.comp h).comp Additive.toMul.bijective

/-- The `R`-module structure on `π_n(L_S X)`, `n = k + 2`, of the abelian-group calculus. -/
instance piModule (X : PtSp.{u}) (k : ℕ) :
    Module (LocalizationCalculus.R S) (Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X))) :=
  LocalizationCalculus.localModule (isLocal_pi.{u} S X k)

/-! ### The comparison map `θ` -/

/-- `η_{X*} : π_nX → π_n(L_S X)` (`n = k + 2`), additively and `ℤ`-linearly. -/
def etaPi (X : PtSp.{u}) (k : ℕ) :
    Additive (π_ (k + 2) X.carrier X.base) →ₗ[ℤ]
      Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :=
  (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) (eta.{u} S X)
    (eta_base.{u} S X))).toIntLinearMap

@[simp]
theorem etaPi_apply (X : PtSp.{u}) (k : ℕ) (a : π_ (k + 2) X.carrier X.base) :
    etaPi.{u} S X k (Additive.ofMul a) =
      Additive.ofMul (HomotopyGroup.map (eta.{u} S X) (eta_base.{u} S X) a) := rfl

/-! ### Universal scalar extension -/

section Extension

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] [Module (LocalizationCalculus.R S) B]

/-- The universal scalar extension `R ⊗ A → B`, `r ⊗ a ↦ r • φ(a)`, of an additive map `φ` into
an `R`-module, as a `ℤ`-linear map. -/
def extZ (φ : A →ₗ[ℤ] B) : LocalizationCalculus.R S ⊗[ℤ] A →ₗ[ℤ] B :=
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun (r : LocalizationCalculus.R S) (a : A) => r • φ a)
    (fun r r' a => add_smul r r' (φ a))
    (fun n r a => by
      rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul])
    (fun r a a' => by rw [map_add, smul_add])
    (fun n r a => by
      rw [map_zsmul, ← Int.cast_smul_eq_zsmul (LocalizationCalculus.R S),
        ← Int.cast_smul_eq_zsmul (LocalizationCalculus.R S), smul_smul, smul_smul, mul_comm]))

@[simp]
theorem extZ_tmul (φ : A →ₗ[ℤ] B) (r : LocalizationCalculus.R S) (a : A) :
    extZ S φ (r ⊗ₜ a) = r • φ a := rfl

/-- The universal scalar extension as an `R`-linear map. -/
def ext (φ : A →ₗ[ℤ] B) : LocalizationCalculus.R S ⊗[ℤ] A →ₗ[LocalizationCalculus.R S] B where
  toFun := extZ S φ
  map_add' := map_add _
  map_smul' := LocalizationCalculus.map_smul_of_addMonoidHom S (extZ S φ).toAddMonoidHom

@[simp]
theorem ext_tmul (φ : A →ₗ[ℤ] B) (r : LocalizationCalculus.R S) (a : A) :
    ext S φ (r ⊗ₜ a) = r • φ a := rfl

theorem ext_unique (φ : A →ₗ[ℤ] B) (g : LocalizationCalculus.R S ⊗[ℤ] A →ₗ[LocalizationCalculus.R S] B)
    (hg : ∀ a, g (1 ⊗ₜ a) = φ a) : g = ext S φ := by
  ext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    have : (r ⊗ₜ a : LocalizationCalculus.R S ⊗[ℤ] A) = r • (1 ⊗ₜ a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [this, map_smul, map_smul, hg, ext_tmul, one_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Extension

/-- **`θ_{X,n} : R ⊗ π_nX → π_n(L_S X)`**, the universal scalar extension of `η_{X*}`
(`R`-linear for the `R`-module structure of `R ⊗ -` and the local `R`-module `π_n(L_S X)`). -/
def theta (X : PtSp.{u}) (k : ℕ) :
    LocalizationCalculus.R S ⊗[ℤ] Additive (π_ (k + 2) X.carrier X.base) →ₗ[LocalizationCalculus.R S]
      Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :=
  ext S (etaPi.{u} S X k)

/-- **The formula** `θ(r ⊗ a) = r • η_*(a)`. -/
@[simp]
theorem theta_tmul (X : PtSp.{u}) (k : ℕ) (r : LocalizationCalculus.R S)
    (a : Additive (π_ (k + 2) X.carrier X.base)) :
    theta.{u} S X k (r ⊗ₜ a) = r • etaPi.{u} S X k a := rfl

theorem theta_one_tmul (X : PtSp.{u}) (k : ℕ) (a : Additive (π_ (k + 2) X.carrier X.base)) :
    theta.{u} S X k (1 ⊗ₜ a) = etaPi.{u} S X k a := by
  rw [theta_tmul, one_smul]

/-! ### Tensoring a local group with `R` -/

section Mu

variable {B : Type*} [AddCommGroup B] [Module (LocalizationCalculus.R S) B]

/-- `μ : R ⊗ B → B`, `r ⊗ b ↦ r • b`. -/
def mu : LocalizationCalculus.R S ⊗[ℤ] B →ₗ[ℤ] B := extZ S LinearMap.id

/-- The unit `b ↦ 1 ⊗ b`. -/
def iota : B →ₗ[ℤ] LocalizationCalculus.R S ⊗[ℤ] B := TensorProduct.mk ℤ _ B 1

theorem isLocal_of_module : LocalizationCalculus.IsLocal S B := by
  intro s hs
  have hu : IsUnit ((s : ℤ) : LocalizationCalculus.R S) := by
    simpa using IsLocalization.map_units (LocalizationCalculus.R S) (⟨s, hs⟩ : S)
  obtain ⟨v, hv⟩ := hu
  have hsm : ∀ b : B, s • b = ((s : ℤ) : LocalizationCalculus.R S) • b := fun b =>
    (Int.cast_smul_eq_zsmul _ s b).symm
  refine ⟨fun x y hxy => ?_, fun y => ⟨(↑v⁻¹ : LocalizationCalculus.R S) • y, ?_⟩⟩
  · simp only [hsm] at hxy
    have := congrArg (fun z => (↑v⁻¹ : LocalizationCalculus.R S) • z) hxy
    simpa [← hv, smul_smul] using this
  · simp only [hsm, ← hv, smul_smul, Units.mul_inv, one_smul]

/-- `r ⊗ b = 1 ⊗ (r • b)` in `R ⊗ B` for an `R`-module `B`. -/
theorem tmul_eq_one_tmul_smul (r : LocalizationCalculus.R S) (b : B) :
    (r ⊗ₜ b : LocalizationCalculus.R S ⊗[ℤ] B) = 1 ⊗ₜ (r • b) := by
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective S r
  obtain ⟨b₀, rfl⟩ := (isLocal_of_module S (B := B) s s.2).2 b
  have hr : IsLocalization.mk' (LocalizationCalculus.R S) a s * ((s : ℤ) : LocalizationCalculus.R S)
      = (a : LocalizationCalculus.R S) := by
    simpa using IsLocalization.mk'_spec (LocalizationCalculus.R S) a s
  have h1 : ∀ (n : ℤ) (r : LocalizationCalculus.R S) (b : B),
      ((n • r) ⊗ₜ b : LocalizationCalculus.R S ⊗[ℤ] B) = n • (r ⊗ₜ b) := fun n r b =>
    map_zsmul ((TensorProduct.mk ℤ (LocalizationCalculus.R S) B).flip b).toAddMonoidHom n r
  have h2 : ∀ (n : ℤ) (r : LocalizationCalculus.R S) (b : B),
      (r ⊗ₜ (n • b) : LocalizationCalculus.R S ⊗[ℤ] B) = n • (r ⊗ₜ b) := fun n r b =>
    map_zsmul (TensorProduct.mk ℤ (LocalizationCalculus.R S) B r).toAddMonoidHom n b
  have hL : (IsLocalization.mk' (LocalizationCalculus.R S) a s ⊗ₜ ((s : ℤ) • b₀) :
      LocalizationCalculus.R S ⊗[ℤ] B) = 1 ⊗ₜ (a • b₀) := by
    rw [h2, ← h1, zsmul_eq_mul, mul_comm, hr, h2, ← h1, zsmul_eq_mul, mul_one]
  have hR : IsLocalization.mk' (LocalizationCalculus.R S) a s • ((s : ℤ) • b₀) = a • b₀ := by
    rw [← Int.cast_smul_eq_zsmul (LocalizationCalculus.R S) (s : ℤ) b₀, smul_smul, hr,
      Int.cast_smul_eq_zsmul]
  rw [hL, hR]

theorem iota_mu : (iota S (B := B)).comp (mu S) = LinearMap.id :=
  TensorProduct.ext' fun r b => by
    simp only [mu, iota]
    exact (tmul_eq_one_tmul_smul S r b).symm

/-- **Tensoring a local group with `R` identifies it with itself**: `μ` is bijective. -/
theorem bijective_mu : Function.Bijective (mu S (B := B)) := by
  refine ⟨fun x y hxy => ?_, fun b => ⟨1 ⊗ₜ b, by simp [mu]⟩⟩
  have := congrArg (iota S (B := B)) hxy
  rwa [← LinearMap.comp_apply, ← LinearMap.comp_apply, iota_mu] at this

end Mu

/-- As a `ℤ`-linear map, `θ = μ ∘ (R ⊗ η_*)`. -/
theorem theta_eq_mu_comp (X : PtSp.{u}) (k : ℕ) :
    ⇑(theta.{u} S X k) = ⇑(mu S) ∘ ⇑((etaPi.{u} S X k).lTensor (LocalizationCalculus.R S)) := by
  have : extZ S (etaPi.{u} S X k) =
      (mu S).comp ((etaPi.{u} S X k).lTensor (LocalizationCalculus.R S)) :=
    TensorProduct.ext' fun r a => by
      change _ = mu S ((etaPi.{u} S X k).lTensor (LocalizationCalculus.R S) (r ⊗ₜ a))
      rw [LinearMap.lTensor_tmul]
      rfl
  exact congrArg DFunLike.coe this

variable {S}

/-- **`θ_{X,n}` is bijective** for pointed simply connected, well-pointed `X` of pointed CW
type. -/
theorem bijective_theta (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) : Function.Bijective (theta.{u} S X k) := by
  obtain ⟨-, ⟨h2, -⟩, -, h4, -⟩ :=
    StrictLocalization.strict_localization_unit_properties.{u} S X hX hXc
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S X
  have hc := SimplyConnectedRComparison.simply_connected_r_homology_homotopy_comparison S
    (eta.{u} S X) X.base (lsBase.{u} S X) (eta_base.{u} S X) hXc h2 h4 k
  rw [theta_eq_mu_comp]
  exact (bijective_mu S).comp hc

/-- **The natural `R`-linear isomorphism** `θ_{X,n} : R ⊗ π_nX ≅ π_n(L_S X)`. -/
def thetaEquiv (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) :
    LocalizationCalculus.R S ⊗[ℤ] Additive (π_ (k + 2) X.carrier X.base) ≃ₗ[LocalizationCalculus.R S]
      Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :=
  LinearEquiv.ofBijective (theta.{u} S X k) (bijective_theta X hX hXc k)

@[simp]
theorem thetaEquiv_apply (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) (x : LocalizationCalculus.R S ⊗[ℤ] Additive (π_ (k + 2) X.carrier X.base)) :
    thetaEquiv X hX hXc k x = theta.{u} S X k x := rfl

/-- **The unit convention**: the inverse of `θ` sends `η_*(a)` to `1 ⊗ a`. -/
theorem thetaEquiv_symm_eta (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) (a : Additive (π_ (k + 2) X.carrier X.base)) :
    (thetaEquiv (S := S) X hX hXc k).symm (etaPi.{u} S X k a) = 1 ⊗ₜ a := by
  rw [LinearEquiv.symm_apply_eq, thetaEquiv_apply, theta_one_tmul]

/-! ### The `π_nX ⊗ R` form -/

/-- `θ` on `π_nX ⊗_ℤ R`, `a ⊗ r ↦ r • η_*(a)`. -/
def thetaRight (X : PtSp.{u}) (k : ℕ) :
    Additive (π_ (k + 2) X.carrier X.base) ⊗[ℤ] LocalizationCalculus.R S →ₗ[ℤ]
      Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :=
  (extZ S (etaPi.{u} S X k)).comp (TensorProduct.comm ℤ _ _).toLinearMap

@[simp]
theorem thetaRight_tmul (X : PtSp.{u}) (k : ℕ) (a : Additive (π_ (k + 2) X.carrier X.base))
    (r : LocalizationCalculus.R S) :
    thetaRight.{u} (S := S) X k (a ⊗ₜ r) = r • etaPi.{u} S X k a := rfl

theorem bijective_thetaRight (X : PtSp.{u}) [SimplyConnectedSpace X.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (k : ℕ) : Function.Bijective (thetaRight.{u} (S := S) X k) :=
  (bijective_theta X hX hXc k).comp (TensorProduct.comm ℤ _ _).bijective

/-! ### Naturality -/

/-- `π_n(L_S f) : π_n(L_S X) → π_n(L_S Y)`, `R`-linear (every additive map between `R`-modules
is). -/
def lsPi {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) :
    Additive (π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) →ₗ[LocalizationCalculus.R S]
      Additive (π_ (k + 2) (LS.{u} S Y) (lsBase.{u} S Y)) where
  toFun := MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) (lsMap.{u} S f)
    (lsMap_base.{u} S f))
  map_add' := map_add _
  map_smul' := LocalizationCalculus.map_smul_of_addMonoidHom S _

@[simp]
theorem lsPi_apply {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ)
    (b : π_ (k + 2) (LS.{u} S X) (lsBase.{u} S X)) :
    lsPi f k (Additive.ofMul b) =
      Additive.ofMul (HomotopyGroup.map (lsMap.{u} S f) (lsMap_base.{u} S f) b) := rfl

/-- `π_n(f) : π_nX → π_nY`, additively. -/
def piMap {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) :
    Additive (π_ (k + 2) X.carrier X.base) →ₗ[ℤ] Additive (π_ (k + 2) Y.carrier Y.base) :=
  (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f.toFun f.map_base)).toIntLinearMap

@[simp]
theorem piMap_apply {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) (a : π_ (k + 2) X.carrier X.base) :
    piMap f k (Additive.ofMul a) = Additive.ofMul (HomotopyGroup.map f.toFun f.map_base a) := rfl

/-- `R ⊗ π_n(f)`, `R`-linear. -/
def tensorPi {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) :
    LocalizationCalculus.R S ⊗[ℤ] Additive (π_ (k + 2) X.carrier X.base) →ₗ[LocalizationCalculus.R S]
      LocalizationCalculus.R S ⊗[ℤ] Additive (π_ (k + 2) Y.carrier Y.base) where
  toFun := (piMap f k).lTensor (LocalizationCalculus.R S)
  map_add' := map_add _
  map_smul' := LocalizationCalculus.map_smul_of_addMonoidHom S
    ((piMap f k).lTensor (LocalizationCalculus.R S)).toAddMonoidHom

@[simp]
theorem tensorPi_tmul {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) (r : LocalizationCalculus.R S)
    (a : Additive (π_ (k + 2) X.carrier X.base)) :
    tensorPi (S := S) f k (r ⊗ₜ a) = r ⊗ₜ piMap f k a := rfl

/-- **Naturality of `η_*`**: `π_n(L_S f) ∘ η_{X*} = η_{Y*} ∘ π_n(f)`. -/
theorem lsPi_etaPi {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ)
    (a : Additive (π_ (k + 2) X.carrier X.base)) :
    lsPi (S := S) f k (etaPi.{u} S X k a) = etaPi.{u} S Y k (piMap f k a) := by
  change Additive.ofMul (HomotopyGroup.map (lsMap.{u} S f) (lsMap_base.{u} S f)
      (HomotopyGroup.map (eta.{u} S X) (eta_base.{u} S X) (Additive.toMul a))) =
    Additive.ofMul (HomotopyGroup.map (eta.{u} S Y) (eta_base.{u} S Y)
      (HomotopyGroup.map f.toFun f.map_base (Additive.toMul a)))
  rw [HomotopyGroup.map_comp_apply, HomotopyGroup.map_comp_apply]
  exact congrArg Additive.ofMul (HomotopyGroup.map_congr (lsMap_comp_eta.{u} S f) _ _ _)

/-- **Naturality of `θ`**: `π_n(L_S f) ∘ θ_X = θ_Y ∘ (R ⊗ π_n f)`, as `R`-linear maps. -/
theorem theta_natural {X Y : PtSp.{u}} (f : PtHom X Y) (k : ℕ) :
    (lsPi f k).comp (theta.{u} S X k) = (theta.{u} S Y k).comp (tensorPi f k) := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    simp only [LinearMap.comp_apply, theta_tmul, tensorPi_tmul, map_smul, lsPi_etaPi]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-! ### Weak equivalences -/

/-- **`L_S` preserves weak equivalences** between pointed simply connected, well-pointed spaces
of pointed CW type. -/
theorem isCubicalWeakEquivalence_lsMap {X Y : PtSp.{u}} [SimplyConnectedSpace X.carrier]
    [SimplyConnectedSpace Y.carrier]
    (hX : IsClosedHEP.{u} ({X.base} : Set X.carrier)) (hXc : HasPointedCWType X.carrier X.base)
    (hY : IsClosedHEP.{u} ({Y.base} : Set Y.carrier)) (hYc : HasPointedCWType Y.carrier Y.base)
    (f : PtHom X Y) (hf : Serre.IsCubicalWeakEquivalence f.toFun) :
    Serre.IsCubicalWeakEquivalence (lsMap.{u} S f) := by
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S X
  have := StrictLocalization.simplyConnectedSpace_LS.{u} S Y
  refine isCubicalWeakEquivalence_of_simplyConnected _ (lsBase.{u} S X) fun k => ?_
  refine bijective_sffc01_of_bijective_map _ (lsMap_base.{u} S f) ?_
  -- `π_n f` is bijective, hence so is `R ⊗ π_n f`
  have hfk : Function.Bijective (piMap f k) := by
    have h := bijective_map_of_bijective_sffc01 f.toFun f.map_base (hf.2.2 (k + 2) X.base)
    exact (Additive.ofMul.bijective.comp h).comp Additive.toMul.bijective
  have hbc : Function.Bijective (tensorPi (S := S) f k) :=
    ((LinearEquiv.ofBijective _ hfk).lTensor (LocalizationCalculus.R S)).bijective
  have hsq := congrArg DFunLike.coe (theta_natural (S := S) f k)
  simp only [LinearMap.coe_comp] at hsq
  have hL : Function.Bijective (lsPi (S := S) f k) := by
    refine (Function.Bijective.of_comp_iff _ (bijective_theta X hX hXc k)).1 ?_
    rw [hsq]
    exact (bijective_theta Y hY hYc k).comp hbc
  exact (Additive.toMul.bijective.comp hL).comp Additive.ofMul.bijective

end StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy
