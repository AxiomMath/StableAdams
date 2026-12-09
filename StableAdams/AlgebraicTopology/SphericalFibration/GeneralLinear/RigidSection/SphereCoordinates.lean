module

public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.PointedLabels
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.GradedSphere
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.ToFixedSmashData
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.KSpaceGrading
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The forward general-linear data, and the sphere coordinates of the action-bar model

* `PGL`: the continuous fixed-smash action data of the paper's `GL^top(ℂ, 𝕊)` (`glTPC`, constant
  symmetry and pointed labels): `𝕊^i` with the right action `x · a = a⁻¹ x` of `GL_i(ℂ)`, block
  smash and block sum, fixed block-transposition labels;
* `toT i : SphX i → SphT i`, with inverse `ofT i`: the identification of the Graded sphere model
  with the action-bar sphere, identity on `(ℂ^i)⁺` for `i > 0` and the point for `i = 0`;
  continuous, basepoint-preserving and equivariant for `GL_i` (`toT_actX`, `ofT_actX`);
* `eSucc n : Fin n ≃ {t : Fin (n + 1) // t ≠ 0}`, `Iv I`, `Sv S`: the indexing of the action-bar rigid sections.
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.MayGamma

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaBar

/-! ### The forward data -/

/-- **`GL^top(ℂ, 𝕊)` as continuous fixed-smash action data.** -/
abbrev PGL : FixedSmashData.{0} := toFixedSmash glTPC_constantSymmetry pointedLabels_GL

/-! ### Sphere coordinates -/

/-- The Graded sphere `SphX i` as the action-bar sphere `SphT i`. -/
def toT : ∀ i, SphX i → SphT i
  | 0, _ => PUnit.unit
  | _ + 1, x => x.1

/-- The inverse coordinate. -/
def ofT : ∀ i, SphT i → SphX i
  | 0, _ => ptX 0
  | k + 1, y => ⟨y, fun h => absurd h (Nat.succ_ne_zero k)⟩

theorem ofT_toT : ∀ i (x : SphX i), ofT i (toT i x) = x
  | 0, _ => Subsingleton.elim _ _
  | _ + 1, _ => rfl

theorem toT_ofT : ∀ i (y : SphT i), toT i (ofT i y) = y
  | 0, _ => rfl
  | _ + 1, _ => rfl

theorem continuous_toT : ∀ i, Continuous (toT i)
  | 0 => continuous_const
  | _ + 1 => continuous_subtype_val

theorem continuous_ofT : ∀ i, Continuous (ofT i)
  | 0 => continuous_const
  | _ + 1 => continuous_id.subtype_mk _

theorem toT_pt : ∀ i, toT i (ptX i) = sphBase i
  | 0 => rfl
  | _ + 1 => rfl

theorem ofT_base (i : ℕ) : ofT i (sphBase i) = ptX i := by
  rw [← toT_pt i, ofT_toT]

theorem toT_actX : ∀ i (x : SphX i) (g : MatrixUnits i), toT i (actX x g) = (sphGL i).act (toT i x) g
  | 0, _, _ => rfl
  | _ + 1, _, _ => rfl

theorem ofT_actX (i : ℕ) (y : SphT i) (g : MatrixUnits i) : ofT i ((sphGL i).act y g) = actX (ofT i y) g := by
  rw [← toT_ofT i y, ← toT_actX, ofT_toT, ofT_toT]

/-! ### Indexing -/

/-- The non-basepoint elements of `𝐧 = {0, …, n}` are `t.succ` for `t : Fin n`. -/
def eSucc (n : ℕ) : Fin n ≃ {t : Fin (n + 1) // t ≠ 0} where
  toFun t := ⟨t.succ, Fin.succ_ne_zero t⟩
  invFun s := Fin.pred s.1 s.2
  left_inv t := Fin.pred_succ t
  right_inv s := Subtype.ext (Fin.succ_pred s.1 s.2)

/-- The action-bar multi-index of a grade. -/
def Iv {n : ℕ} (I : Vec n) : Fin n → ℕ := fun t => (MayGamma.toNG I) t.succ

/-- The action-bar support of a pointed subset. -/
def Sv {n : ℕ} (S : RS n) : Finset (Fin n) := Finset.univ.filter fun t => t.succ ∈ S.carrier

theorem mem_Sv {n : ℕ} (S : RS n) (t : Fin n) : t ∈ Sv S ↔ t.succ ∈ S.carrier := by
  simp [Sv]

end StableAdams.ConnectiveComplexKTheory.GammaBar
