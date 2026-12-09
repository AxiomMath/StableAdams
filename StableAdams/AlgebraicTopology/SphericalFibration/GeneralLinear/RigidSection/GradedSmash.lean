module

public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonProjection
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.NormalizerFold
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded block smash on the action-bar spheres, all ranks

On `SphT` (a point in rank zero, `(ℂⁱ)⁺` in positive rank) the block smash is the actual expression

  `tT i j (x, y) = toT (i + j) (tXs (ofT i x) (ofT j y))`,

for all `i j : ℕ`. It is continuous (`continuous_tT`), equivariant for the general-linear labels
`blockUnits i j` (`tT_actGL`) and preserves the basepoints (`tT_base`), with the zero-unit laws
`tT_zero_right`, `tT_zero_left` (along `0 + j = j`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded OnePoint

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

/-! ### The tensor -/

/-- **The graded block smash** `𝕊^i × 𝕊^j → 𝕊^{i+j}` on the action-bar spheres. -/
def tT (i j : ℕ) (p : SphT i × SphT j) : SphT (i + j) := toT (i + j) (tXs (ofT i p.1) (ofT j p.2))

theorem continuous_tT (i j : ℕ) : Continuous (tT i j) :=
  (continuous_toT _).comp ((continuous_tXs i j).comp
    (((continuous_ofT i).comp continuous_fst).prodMk ((continuous_ofT j).comp continuous_snd)))

theorem tT_actGL (i j : ℕ) (g : MatrixUnits i × MatrixUnits j) (p : SphT i × SphT j) :
    tT i j ((sphGL i).act p.1 g.1, (sphGL j).act p.2 g.2) = (sphGL (i + j)).act (tT i j p) (blockUnits i j g) := by
  unfold tT
  rw [ofT_actX, ofT_actX, ← tXs_act, toT_actX]

theorem tXs_pt : ∀ i j : ℕ, tXs (ptX i) (ptX j) = ptX (i + j)
  | 0, 0 => Subtype.ext (by
      change csSmash 0 0 (((0 : Fin 0 → ℂ) : CS (Fin 0)), ((0 : Fin 0 → ℂ) : CS (Fin 0))) = ((0 : Fin 0 → ℂ) : CS (Fin 0))
      rw [csSmash_coe]; congr 1; funext t; exact t.elim0)
  | 0, j + 1 => Subtype.ext (by
      change csSmash 0 (j + 1) (((0 : Fin 0 → ℂ) : CS (Fin 0)), ∞) = ∞
      exact csSmash_infty_right 0 (j + 1) _)
  | i + 1, j => Subtype.ext (by
      change csSmash (i + 1) j (∞, (ptX j).1) = (ptX (i + 1 + j)).1
      rw [csSmash_infty_left, ptX_pos (by omega)])

theorem tT_base (i j : ℕ) : tT i j (sphBase i, sphBase j) = sphBase (i + j) := by
  change toT (i + j) (tXs (ofT i (sphBase i)) (ofT j (sphBase j))) = _
  rw [ofT_base, ofT_base, tXs_pt, toT_pt]

/-! ### Zero-unit laws -/

theorem tXs_zero_right {j : ℕ} (y : SphX j) : tXs y (ptX 0) = y :=
  Subtype.ext (csSmash_zero_right j y.1)

theorem csSmash_zero_left_sig (j : ℕ) (y : CS (Fin j)) :
    (⟨0 + j, csSmash 0 j (((0 : Fin 0 → ℂ) : CS (Fin 0)), y)⟩ : Σ m, CS (Fin m)) = ⟨j, y⟩ := by
  induction y using OnePoint.rec with
  | infty =>
    change (⟨0 + j, csSmash 0 j (_, ∞)⟩ : Σ m, CS (Fin m)) = _
    rw [csSmash_infty_right]
    exact Sigma.ext (zero_add j) (by
      rw [show (0 + j) = j from zero_add j])
  | coe w =>
    rw [csSmash_coe]
    refine Sigma.ext (zero_add j) ?_
    have : ∀ (m : ℕ) (e : m = j) (u : Fin m → ℂ), (∀ a : Fin m, u a = w (Fin.cast e a)) →
        HEq ((u : CS (Fin m))) ((w : CS (Fin j))) := by
      rintro m rfl u hu
      exact heq_of_eq (congrArg _ (funext hu))
    exact this _ (zero_add j) _ fun a => by
      rw [Fin.append, Fin.addCases]
      simp [Fin.natAdd, Fin.cast]

theorem sig_of_val {a b : ℕ} {x : SphX a} {y : SphX b}
    (h : (⟨a, x.1⟩ : Σ m, CS (Fin m)) = ⟨b, y.1⟩) : (⟨a, x⟩ : Σ m, SphX m) = ⟨b, y⟩ := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain rfl := (Sigma.mk.inj_iff.1 h).1
  obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  rfl

theorem tXs_zero_left_sig {j : ℕ} (y : SphX j) :
    (⟨0 + j, tXs (ptX 0) y⟩ : Σ m, SphX m) = ⟨j, y⟩ :=
  sig_of_val (csSmash_zero_left_sig j y.1)

/-- **Right unit**: `x ⊗ ∗₀ = x` (`SphT (i + 0) = SphT i`). -/
theorem tT_zero_right (i : ℕ) (x : SphT i) : tT i 0 (x, sphBase 0) = x := by
  change toT i (tXs (ofT i x) (ofT 0 (sphBase 0))) = x
  rw [ofT_base, tXs_zero_right, toT_ofT]

theorem sig_toT {a b : ℕ} {x : SphX a} {y : SphX b} (h : (⟨a, x⟩ : Σ m, SphX m) = ⟨b, y⟩) :
    (⟨a, toT a x⟩ : Σ m, SphT m) = ⟨b, toT b y⟩ := by
  cases h; rfl

/-- **Left unit**: `∗₀ ⊗ y = y` along `0 + j = j`. -/
theorem tT_zero_left (j : ℕ) (y : SphT j) : castT (zero_add j) (tT 0 j (sphBase 0, y)) = y := by
  refine castT_of_sig ?_ (zero_add j)
  unfold tT
  rw [ofT_base]
  exact (sig_toT (tXs_zero_left_sig (ofT j y))).trans (by rw [toT_ofT])

theorem blockUnits_zero_left_sig (j : ℕ) (g : MatrixUnits j) :
    (⟨0 + j, blockUnits 0 j (1, g)⟩ : Σ m, MatrixUnits m) = ⟨j, g⟩ := by
  have key : ∀ (m : ℕ) (e : m = j) (A : MatrixUnits m),
      (∀ a b : Fin m, (A : Mat m) a b = (g : Mat j) (Fin.cast e a) (Fin.cast e b)) →
        (⟨m, A⟩ : Σ m, MatrixUnits m) = ⟨j, g⟩ := by
    rintro m rfl A hA
    exact Sigma.ext rfl (heq_of_eq (Units.ext (funext fun a => funext fun b => hA a b)))
  refine key _ (zero_add j) _ fun a b => ?_
  obtain ⟨a', rfl⟩ : ∃ a', Fin.natAdd 0 a' = a := ⟨Fin.cast (zero_add j) a, by ext; simp⟩
  obtain ⟨b', rfl⟩ : ∃ b', Fin.natAdd 0 b' = b := ⟨Fin.cast (zero_add j) b, by ext; simp⟩
  change StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum ((1 : MatrixUnits 0) : Mat 0) (g : Mat j)
    (Fin.natAdd 0 a') (Fin.natAdd 0 b') = _
  rw [StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.blockSum_apply_natAdd_natAdd]
  have ha : Fin.cast (zero_add j) (Fin.natAdd 0 a') = a' := Fin.ext (by simp)
  have hb : Fin.cast (zero_add j) (Fin.natAdd 0 b') = b' := Fin.ext (by simp)
  rw [ha, hb]

variable (i j : ℕ)

end StableAdams.ConnectiveComplexKTheory.GammaBar
