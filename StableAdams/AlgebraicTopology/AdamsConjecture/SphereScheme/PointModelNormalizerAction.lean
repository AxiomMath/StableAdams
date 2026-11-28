module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.Normalizer
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PointModel
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.RealizationEquivariance
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The normalizer action on the point-space model of `𝒮^i`

For a commutative group `G` (in the paper `G = F^×`, the points of `GL₁`), the normalizer
`N_i(G) = G^i ⋊ Σ_i` acts on the point-space model `sphereModel i G` of `𝒮^i`
(`SphereScheme/PointModel.lean`): `(t, σ)` first permutes the `i` smash factors
(`v_k ↦ v_{σ⁻¹ k}`) and then translates the `GL₁`-label of the `k`-th factor by `t_k`, leaving the
two constant summands (the basepoint and the point `a = 1`) fixed. In rank zero the action is
trivial. This is the canonical action of `proof-adams-normalizer-action-compatibility`: on each
`GL₁^{×i}` summand of the integral form `𝒮_ℤ` it is the action `(t, σ) • y = t · (σ • y)` of
`Normalizer.lean`.

It is a group action (`nPow_one`, `nPow_mul`), it commutes with every simplicial operator
(`powMap_nPow`), and it is natural in homomorphisms of label groups (`powLab_nPow`).
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.AdamsNormSch

open CategoryTheory Opposite Topology StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.TeichFrob

universe u

/-! ### The action on the degreewise model -/

section Model

variable {G : Type u} {H : Type u} {m : ℕ} {x y : SimplexCategory}

theorem compLab_compLab (φ χ : G → G) (c : Comp G x) :
    compLab φ (compLab χ c) = compLab (φ ∘ χ) c := by
  rcases c with p | ⟨a, g⟩ <;> rfl

theorem compLab_compLab' (φ : G → H) (χ : G → G) (c : Comp G x) :
    compLab φ (compLab χ c) = compLab (φ ∘ χ) c := by
  rcases c with p | ⟨a, g⟩ <;> rfl

theorem compLab_compLab'' (φ : H → H) (χ : G → H) (c : Comp G x) :
    compLab φ (compLab χ c) = compLab (φ ∘ χ) c := by
  rcases c with p | ⟨a, g⟩ <;> rfl

theorem compLab_id' (c : Comp G x) : compLab (fun g => g) c = c := by
  rcases c with p | ⟨a, g⟩ <;> rfl

variable [CommGroup G] [CommGroup H]

/-- The action of `(t, σ) ∈ N_m(G)` on `pt ⨿ (S'_x)^m`: `v_k ↦ t_k · v_{σ⁻¹ k}`, where `t_k`
translates the `GL₁`-label of a mixed summand and fixes the two constant points. -/
def nPow (z : Normalizer m G) (v : Pow G m x) : Pow G m x :=
  Sum.map id (fun f k => compLab (z.left k * ·) (f (z.right⁻¹ k))) v

@[simp] theorem nPow_inl (z : Normalizer m G) (p : PUnit.{u+1}) :
    nPow z (Sum.inl p : Pow G m x) = Sum.inl p := rfl

theorem nPow_inr (z : Normalizer m G) (f : Fin m → Comp G x) :
    nPow z (Sum.inr f : Pow G m x) = Sum.inr fun k => compLab (z.left k * ·) (f (z.right⁻¹ k)) :=
  rfl

theorem nPow_one (v : Pow G m x) : nPow 1 v = v := by
  rcases v with p | f
  · rfl
  · rw [nPow_inr]
    congr 1
    funext k
    simp only [SemidirectProduct.one_left, Pi.one_apply, one_mul, SemidirectProduct.one_right,
      inv_one, Equiv.Perm.coe_one, id_eq]
    exact compLab_id' _

theorem nPow_mul (z z' : Normalizer m G) (v : Pow G m x) :
    nPow (z * z') v = nPow z (nPow z' v) := by
  rcases v with p | f
  · rfl
  · rw [nPow_inr, nPow_inr, nPow_inr]
    congr 1
    funext k
    rw [compLab_compLab]
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
      permAction_apply, mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply]
    congr 1
    · funext g
      simp [Equiv.Perm.inv_def, mul_assoc]

/-- The action commutes with the simplicial operators. -/
theorem powMap_nPow (z : Normalizer m G) (θ : y ⟶ x) (v : Pow G m x) :
    powMap m θ (nPow z v) = nPow z (powMap m θ v) := by
  rcases v with p | f
  · rfl
  · change collapse (fun k => compMap θ (compLab (z.left k * ·) (f (z.right⁻¹ k)))) =
      nPow z (collapse fun k => compMap θ (f k))
    simp only [compMap_compLab]
    rw [SphereReal.collapse_map_pi (fun k => compLab (z.left k * ·))
      (fun k => compMap θ (f (z.right⁻¹ k))),
      SphereReal.collapse_perm z.right (fun k => compMap θ (f k))]
    rcases collapse fun k => compMap θ (f k) with p | c <;> rfl

/-- Naturality in homomorphisms of label groups. -/
theorem powLab_nPow (φ : G →* H) (z : Normalizer m G) (v : Pow G m x) :
    powLab m φ (nPow z v) = nPow (normalizerMap φ z) (powLab m φ v) := by
  rcases v with p | f
  · rfl
  · change Sum.inr (fun k => compLab φ (compLab (z.left k * ·) (f (z.right⁻¹ k)))) =
      Sum.inr (fun k => compLab ((φ ∘ z.left) k * ·) (compLab φ (f (z.right⁻¹ k))))
    congr 1
    funext k
    rw [compLab_compLab', compLab_compLab'']
    congr 1
    funext g
    simp

variable [TopologicalSpace G] [ContinuousMul G]

end Model

/-! ### The normalizer as a topological space -/

section Simplicial

variable (G : Type u) [CommGroup G] [TopologicalSpace G] [ContinuousMul G]

/-- `N_i(G)` with a topology `τ`. -/
abbrev NT (i : ℕ) (τ : TopologicalSpace (Normalizer i G)) : TopCat.{u} := @TopCat.of _ τ

variable {G}

end Simplicial

end StableAdams.ArithmeticFractureSquare.AdamsNormSch

end
