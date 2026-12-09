module

public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.PowerMap
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalizer power is a homomorphism of group schemes

For an arbitrary test object `T` over `B`, every `T`-point of `N_n = ∐_σ T_n` is, locally on `T`, of the form `ofNorm`
(it factors through one torus component near every point: `local_ofNorm`). Hence, by the multiplicativity
of `ofNorm` and `ofNorm_NPow`, and the locality of equality of scheme maps (`Scheme.hom_ext_of_forall`):

* **`NPow_mul`**: `(g * h) ≫ NPow k = (g ≫ NPow k) * (h ≫ NPow k)` for all `g h : T ⟶ N_n`;
* **`NPow_one`**: `1 ≫ NPow k = 1`.

So `NPow k` is a homomorphism of group objects of `Over B`, the group part of the integral Adams operation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {B : Scheme.{0}} {n : ℕ} (T : Over B)

/-- An open of a test object, as a test object. -/
abbrev resO (U : T.left.Opens) : Over B := Over.mk (U.ι ≫ T.hom)

/-- Its inclusion. -/
abbrev resι (U : T.left.Opens) : resO T U ⟶ T := Over.homMk U.ι rfl

/-- The inclusion of a smaller open. -/
abbrev resLE {U V : T.left.Opens} (h : U ≤ V) : resO T U ⟶ resO T V :=
  Over.homMk (T.left.homOfLE h) (by
    change T.left.homOfLE h ≫ V.ι ≫ T.hom = U.ι ≫ T.hom
    rw [← Category.assoc, Scheme.homOfLE_ι])

lemma resLE_ι {U V : T.left.Opens} (h : U ≤ V) : resLE T h ≫ resι T V = resι T U := by
  ext1
  exact Scheme.homOfLE_ι _ h

/-- **Locally on `T`, every `T`-point of `N_n` is an `ofNorm`.** -/
theorem local_ofNorm (g : T ⟶ NOver B n) (x : T.left) :
    ∃ U : T.left.Opens, x ∈ U ∧ ∃ y : Normalizer n Γ((resO T U).left, ⊤)ˣ, resι T U ≫ g = ofNorm (resO T U) y := by
  let X : Equiv.Perm (Fin n) → Scheme.{0} := fun _ => (torOpens B n : Scheme.{0})
  let σ : Equiv.Perm (Fin n) := ((sigmaMk X).symm (g.left x)).1
  let U : T.left.Opens := g.left ⁻¹ᵁ (Sigma.ι X σ).opensRange
  have hx : x ∈ U := by
    change g.left x ∈ (Sigma.ι X σ).opensRange
    refine ⟨((sigmaMk X).symm (g.left x)).2, ?_⟩
    have := (sigmaMk X).apply_symm_apply (g.left x)
    exact (sigmaMk_mk _ _ _).symm.trans this
  have hr : Set.range (U.ι ≫ g.left) ⊆ Set.range (Sigma.ι X σ) := by
    rintro _ ⟨y, rfl⟩
    exact y.2
  let a : U.toScheme ⟶ (torOpens B n : Scheme.{0}) := IsOpenImmersion.lift (Sigma.ι X σ) (U.ι ≫ g.left) hr
  have ha : a ≫ Sigma.ι X σ = U.ι ≫ g.left := IsOpenImmersion.lift_fac _ _ _
  have hw : a ≫ torStr B n = (resO T U).hom := by
    have e := Over.w g
    change a ≫ torStr B n = U.ι ≫ T.hom
    rw [← e, ← Category.assoc, ← ha, Category.assoc]
    change a ≫ torStr B n = a ≫ (Sigma.ι X σ ≫ NStr B n)
    rw [NStr, Sigma.ι_desc]
  let aO : resO T U ⟶ TorOver B n := Over.homMk a hw
  refine ⟨U, hx, ⟨torEquiv _ aO ∘ σ.symm, σ⟩, ?_⟩
  have e1 : resι T U ≫ g = aO ≫ NιOver σ := by
    ext1
    exact ha.symm
  rw [e1]
  change aO ≫ NιOver σ = (torEquiv _).symm ((torEquiv _ aO ∘ σ.symm) ∘ σ) ≫ NιOver σ
  congr 1
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Equiv.symm_apply_apply]

/-- Restriction of an `ofNorm` point along a smaller open. -/
lemma resLE_ofNorm {U V : T.left.Opens} (h : U ≤ V) (y : Normalizer n Γ((resO T V).left, ⊤)ˣ) :
    resLE T h ≫ ofNorm (resO T V) y =
      ofNorm (resO T U) (normalizerMap (Units.map (resLE T h).left.appTop.hom.toMonoidHom) y) :=
  (ofNorm_comp (resO T V) (resLE T h) y).symm

/-- **The normalizer power is multiplicative on all `T`-points.** -/
theorem NPow_mul (k : ℕ) (g h : T ⟶ NOver B n) : (g * h) ≫ NPow B n k = (g ≫ NPow B n k) * (h ≫ NPow B n k) := by
  ext1
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨U₁, hx₁, y₁, hy₁⟩ := local_ofNorm T g x
  obtain ⟨U₂, hx₂, y₂, hy₂⟩ := local_ofNorm T h x
  refine ⟨U₁ ⊓ U₂, ⟨hx₁, hx₂⟩, ?_⟩
  let W := U₁ ⊓ U₂
  have hg : resι T W ≫ g = ofNorm (resO T W) (normalizerMap (Units.map (resLE T (inf_le_left : W ≤ U₁)).left.appTop.hom.toMonoidHom) y₁) := by
    rw [← resLE_ι T (inf_le_left : W ≤ U₁), Category.assoc, hy₁, resLE_ofNorm]
  have hh : resι T W ≫ h = ofNorm (resO T W) (normalizerMap (Units.map (resLE T (inf_le_right : W ≤ U₂)).left.appTop.hom.toMonoidHom) y₂) := by
    rw [← resLE_ι T (inf_le_right : W ≤ U₂), Category.assoc, hy₂, resLE_ofNorm]
  have key : resι T W ≫ ((g * h) ≫ NPow B n k) = resι T W ≫ ((g ≫ NPow B n k) * (h ≫ NPow B n k)) := by
    rw [← Category.assoc, MonObj.comp_mul, hg, hh, ← ofNorm_mul, ofNorm_NPow, MonObj.comp_mul,
      ← Category.assoc, ← Category.assoc, hg, hh, ofNorm_NPow, ofNorm_NPow, ← ofNorm_mul, map_mul]
  exact congrArg CommaMorphism.left key

/-- The normalizer power preserves the unit. -/
theorem NPow_one (k : ℕ) : (1 : T ⟶ NOver B n) ≫ NPow B n k = 1 := by
  rw [← ofNorm_one, ofNorm_NPow, map_one, ofNorm_one]

end StableAdams.ArithmeticFractureSquare.PointNerve
