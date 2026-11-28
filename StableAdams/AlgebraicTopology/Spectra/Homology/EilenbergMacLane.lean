module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.SymmetricSpectrum.PiZero.RingEquiv
public import StableAdams.AlgebraicTopology.Spectra.Homology.ExternalProduct.HomologyUnit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homology with coefficients in the native `HA`, and its balanced external product

For a commutative ring `A` and the native commutative ring spectrum `HA = coefficientSpectrum A`
(`StableAdams.EilenbergMacLaneRingSpectrum`; fibrant by `coefficient_jFibrant`), through the actual chart
`StableAdams.EilenbergMacLanePiZero.coefficientRingEquiv : Coef HA ≃+* A`:

* `H A i E = π_i (HA ∧ QE)` with its **`A`-module structure** (`modA`), **`A`-linear induced maps** `hmapA`;
* the **balanced external product** `prodT : H_i(E; A) ⊗[A] H_j(F; A) →ₗ[A] H_{i+j}(QE ∧ QF; A)`, induced by the
  actual multiplication (`prodT_tmul`), **natural** (`prodT_natural`);
* the unit class corresponds to `1 ∈ A` (`chart_hunit`); `A = R_(p)` and `A = ZMod p` are instances.
-/

open CategoryTheory MonoidalCategory HomotopicalAlgebra MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.EilenbergMacLaneRingSpectrum
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.EilenbergMacLanePiZero

attribute [local instance] stableModelStructure

variable (A : Type) [CommRing A]

/-- The native commutative ring spectrum `HA`. -/
abbrev HA : SymmetricSpectrum := coefficientSpectrum A

instance haFibrant : IsFibrant (HA A) := by
  rw [isFibrant_iff, fibration_iff]
  exact coefficient_jFibrant A

/-- **`H_i(E; A) = π_i (HA ∧ QE)`.** -/
abbrev H (i : ℤ) (E : SymmetricSpectrum) : Type := Hom.hom (HA A) i E

instance coefModule (i : ℤ) (E : SymmetricSpectrum) : Module (Coef (HA A)) (H A i E) := Hom.homModule (HA A) i E

/-- **The `A`-module structure**, through the actual chart `Coef HA ≃+* A`. -/
instance modA (i : ℤ) (E : SymmetricSpectrum) : Module A (H A i E) :=
  Module.compHom (H A i E) (coefficientRingEquiv A).symm.toRingHom

theorem smul_def (i : ℤ) {E : SymmetricSpectrum} (r : A) (x : H A i E) :
    r • x = Hom.smul (HA A) i ((coefficientRingEquiv A).symm r) x := rfl

/-- **`A`-linear induced maps.** -/
def hmapA (i : ℤ) {E F : SymmetricSpectrum} (f : E ⟶ F) : H A i E →ₗ[A] H A i F where
  toFun := Hom.hmapAdd (HA A) i f
  map_add' := map_add _
  map_smul' _ x := Hom.hmap_smul (HA A) i f _ x

/-- The external product as an `A`-bilinear map. -/
def prodBil (i j k : ℤ) (h : i + j = k) (E F : SymmetricSpectrum) :
    H A i E →ₗ[A] H A j F →ₗ[A] H A k (Hom.EF E F) :=
  LinearMap.mk₂ A (Hom.hprod (HA A) i j k h)
    (fun x x' y => Hom.hprod_add_left (HA A) i j k h x x' y)
    (fun _ x y => Hom.hprod_smul_left (HA A) i j k h _ x y)
    (fun x y y' => Hom.hprod_add_right (HA A) i j k h x y y')
    (fun _ x y => Hom.hprod_smul_right (HA A) i j k h _ x y)

/-- **The balanced external product** `H_i(E; A) ⊗[A] H_j(F; A) → H_{i+j}(QE ∧ QF; A)`. -/
def prodT (i j k : ℤ) (h : i + j = k) (E F : SymmetricSpectrum) :
    H A i E ⊗[A] H A j F →ₗ[A] H A k (Hom.EF E F) :=
  TensorProduct.lift (prodBil A i j k h E F)

theorem prodT_tmul (i j k : ℤ) (h : i + j = k) {E F : SymmetricSpectrum} (x : H A i E) (y : H A j F) :
    prodT A i j k h E F (x ⊗ₜ y) = Hom.hprod (HA A) i j k h x y :=
  TensorProduct.lift.tmul _ _

/-- **Naturality of the balanced product.** -/
theorem prodT_natural (i j k : ℤ) (h : i + j = k) {E F E' F' : SymmetricSpectrum} (f : E ⟶ E') (g : F ⟶ F')
    (t : H A i E ⊗[A] H A j F) :
    prodT A i j k h E' F' (TensorProduct.map (hmapA A i f) (hmapA A j g) t) =
      hmapA A k (cofRep.map f ⊗ₘ cofRep.map g) (prodT A i j k h E F t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, prodT_tmul, prodT_tmul]
    exact Hom.hprod_natural (HA A) i j k h f g x y
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- **The unit class is `1 ∈ A`** under the actual chart. -/
theorem chart_hunit : coefficientRingEquiv A (Hom.uIso (HA A) (Hom.hunit (HA A))) = 1 := by
  rw [Hom.uIso_hunit, map_one]

end StableAdams.AlgebraicPermutativeCategories.CoefProduct.Spec
