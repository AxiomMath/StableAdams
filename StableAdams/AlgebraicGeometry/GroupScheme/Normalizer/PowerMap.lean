module

public import StableAdams.AlgebraicGeometry.GroupScheme.Normalizer.Points
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `k`-th power maps of the split tori and of the normalizer group schemes

For the torus `T_n = D(t₁⋯tₙ) ⊆ 𝔸ⁿ_B` and normalizer `N_n = ∐_σ T_n` over any base `B`:

* **`torPow k : T_n ⟶ T_n`** (`t ↦ t^k` coordinatewise), with **`torPow_pt`**: on `T`-points (`torEquiv`)
  it is the `k`-th power of every coordinate;
* `NιOver_NPow`, **`NPow k : N_n ⟶ N_n`** (the torus power on every component, permutations unchanged), with
  **`ofNorm_NPow`**: on the `T`-points `ofNorm T x` it is `normalizerMap (powMonoidHom k)`, the Adams operation `ψ^k`
  of the normalizer (Frobenius on `F̄_q`, `(·)^k` on `ℂ^×`);
* **`normFieldEquiv_NPow`**: the same on field points.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {B : Scheme.{0}} {n : ℕ}

variable (B n) in
/-- **The `k`-th power map of the split torus** `T_n`. -/
def torPow (k : ℕ) : TorOver B n ⟶ TorOver B n :=
  (torEquiv (TorOver B n)).symm fun j => (torEquiv (TorOver B n) (𝟙 _) j) ^ k

/-- **On `T`-points the torus power is the coordinatewise `k`-th power.** -/
theorem torPow_pt {T : Over B} (k : ℕ) (φ : T ⟶ TorOver B n) :
    φ ≫ torPow B n k = (torEquiv T).symm fun j => (torEquiv T φ j) ^ k := by
  apply (torEquiv T).injective
  rw [Equiv.apply_symm_apply, torEquiv_comp, torPow, Equiv.apply_symm_apply]
  funext j
  rw [map_pow]
  congr 1
  conv_rhs => rw [← Category.comp_id φ, torEquiv_comp]

variable (B n) in
/-- **The `k`-th power map of the normalizer** `N_n = ∐_σ T_n`. -/
def NPow (k : ℕ) : NOver B n ⟶ NOver B n :=
  Over.homMk (Sigma.desc fun σ => (torPow B n k).left ≫ (NιOver σ).left) (by
    apply Sigma.hom_ext
    intro σ
    change Sigma.ι _ σ ≫ (Sigma.desc fun σ => (torPow B n k).left ≫ (NιOver σ).left) ≫ NStr B n =
      Sigma.ι _ σ ≫ NStr B n
    rw [← Category.assoc, Sigma.ι_desc, Category.assoc]
    exact (congrArg ((torPow B n k).left ≫ ·) (Over.w (NιOver (B := B) σ))).trans
      ((Over.w (torPow B n k)).trans (Over.w (NιOver (B := B) σ)).symm))

lemma NιOver_NPow (k : ℕ) (σ : Equiv.Perm (Fin n)) : NιOver σ ≫ NPow B n k = torPow B n k ≫ NιOver σ := by
  ext1
  exact Sigma.ι_desc _ _

variable (T : Over B)

/-- **On `T`-points the normalizer power is the Adams operation `normalizerMap (powMonoidHom k)`.** -/
theorem ofNorm_NPow (k : ℕ) (x : Normalizer n Γ(T.left, ⊤)ˣ) :
    ofNorm T x ≫ NPow B n k = ofNorm T (normalizerMap (powMonoidHom k) x) := by
  rw [ofNorm, ofNorm, Category.assoc, NιOver_NPow, ← Category.assoc, torPow_pt, Equiv.apply_symm_apply]
  rfl

section field

variable (F : Type) [Field F] (b : Spec (CommRingCat.of F) ⟶ B)

/-- **On field points the normalizer power is `normalizerMap (powMonoidHom k)`.** -/
theorem normFieldEquiv_NPow (k : ℕ) (y : Normalizer n Fˣ) :
    normFieldEquiv F b y ≫ NPow B n k = normFieldEquiv F b (normalizerMap (powMonoidHom k) y) := by
  change ofNorm _ _ ≫ NPow B n k = ofNorm _ _
  rw [ofNorm_NPow]
  congr 1
  refine SemidirectProduct.ext (funext fun j => ?_) rfl
  exact (map_pow (gammaUnits F).symm.toMonoidHom (y.left j) k).symm

end field

end StableAdams.ArithmeticFractureSquare.PointNerve
