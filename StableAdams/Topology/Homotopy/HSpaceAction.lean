module

public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
public import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# In an H-space the fundamental group acts trivially on every homotopy group

For an H-space `X` (Mathlib `HSpace`, unit homotopies rel `{e}`) and every loop `c` at `e`:

* `leftMul f`: the loop `z ↦ e · f(z)`; `leftMul_homotopic`: it is homotopic rel `∂Iⁿ` to `f` (`eHmul`);
* `rightLoop c`: the loop `t ↦ c(t) · e`; `rightLoop_homotopic`: it is path-homotopic to `c` (`hmulE`);
* `alongMul`: `(t, z) ↦ c(t) · f(z)` is a homotopy along `rightLoop c` from `leftMul f` to itself;
* **`hspace_smul_eq`**: `γ • a = a` for all `γ ∈ π₁(X, e)`, `a ∈ π_N(X, e)`;
* `loop_smul_eq`: the case of the loop space `Path z z`.
-/

noncomputable section

open Topology TauCeti
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

section HSpace

variable {X : Type*} [TopologicalSpace X] [HSpace X] {N : Type*} [Fintype N]

local notation "m" => (HSpace.hmul : C(X × X, X))
local notation "e₀" => (HSpace.e : X)

/-- `z ↦ e · f(z)`. -/
def leftMul (f : Ω^ N X e₀) : Ω^ N X e₀ :=
  ⟨(HSpace.hmul : C(X × X, X)).comp ((ContinuousMap.const _ e₀).prodMk f.1), fun z hz => by
    change m (e₀, f z) = e₀
    rw [GenLoop.boundary f z hz]; exact HSpace.hmul_e_e⟩

theorem leftMul_homotopic (f : Ω^ N X e₀) : GenLoop.Homotopic (leftMul f) f := by
  refine ⟨{ toFun := fun p => HSpace.eHmul (p.1, f p.2)
            continuous_toFun := HSpace.eHmul.continuous.comp (continuous_fst.prodMk (f.1.continuous.comp continuous_snd))
            map_zero_left := fun z => HSpace.eHmul.apply_zero (f z)
            map_one_left := fun z => HSpace.eHmul.apply_one (f z)
            prop' := fun t z hz => ?_ }⟩
  change HSpace.eHmul (t, f z) = leftMul f z
  have hfz : f z = e₀ := GenLoop.boundary f z hz
  have h1 := HSpace.eHmul.eq_fst t (show f z ∈ ({e₀} : Set X) from hfz)
  rw [h1]
  change m (e₀, f z) = m (e₀, f z)
  rfl

/-- `t ↦ c(t) · e`. -/
def rightLoop (c : Path e₀ e₀) : Path e₀ e₀ :=
  ⟨⟨fun t => m (c t, e₀), by fun_prop⟩, by simp [HSpace.hmul_e_e], by simp [HSpace.hmul_e_e]⟩

theorem rightLoop_homotopic (c : Path e₀ e₀) : (rightLoop c).Homotopic c := by
  refine ⟨{ toFun := fun p => HSpace.hmulE (p.1, c p.2)
            continuous_toFun := HSpace.hmulE.continuous.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))
            map_zero_left := fun t => HSpace.hmulE.apply_zero (c t)
            map_one_left := fun t => HSpace.hmulE.apply_one (c t)
            prop' := fun s t ht => ?_ }⟩
  rcases ht with rfl | rfl
  · change HSpace.hmulE (s, c 0) = rightLoop c 0
    rw [c.source, HSpace.hmulE.eq_fst s (show e₀ ∈ ({e₀} : Set X) from rfl), (rightLoop c).source]
    exact HSpace.hmul_e_e
  · change HSpace.hmulE (s, c 1) = rightLoop c 1
    rw [c.target, HSpace.hmulE.eq_fst s (show e₀ ∈ ({e₀} : Set X) from rfl), (rightLoop c).target]
    exact HSpace.hmul_e_e

/-- `(t, z) ↦ c(t) · f(z)` is a homotopy along `rightLoop c`. -/
def alongMul (c : Path e₀ e₀) (f : Ω^ N X e₀) : GenLoop.HomotopyAlong (rightLoop c) (leftMul f) (leftMul f) where
  toFun p := m (c p.1, f p.2)
  continuous_toFun := (HSpace.hmul : C(X × X, X)).continuous.comp ((c.continuous.comp continuous_fst).prodMk (f.1.continuous.comp continuous_snd))
  map_zero_left z := by change m (c 0, f z) = m (e₀, f z); rw [c.source]
  map_one_left z := by change m (c 1, f z) = m (e₀, f z); rw [c.target]
  map_boundary t z hz := by
    change m (c t, f z) = m (c t, e₀)
    rw [GenLoop.boundary f z hz]

/-- **In an H-space, `π₁` acts trivially on `π_N`.** -/
theorem hspace_smul_eq (γ : FundamentalGroup X e₀) (a : HomotopyGroup N X e₀) : γ • a = a := by
  obtain ⟨c, hc⟩ := Quotient.exists_rep γ.toPath
  rw [fundamentalGroup_smul_eq_transport hc.symm]
  induction a using Quotient.inductionOn with | h f => ?_
  have h1 : (⟦f⟧ : HomotopyGroup N X e₀) = ⟦leftMul f⟧ := Quotient.sound (leftMul_homotopic f).symm
  rw [h1, ← homotopyGroupTransport_congr (rightLoop_homotopic c), homotopyGroupTransport_mk]
  exact (Quotient.sound (GenLoop.HomotopyAlong.homotopic_transport (alongMul c f))).symm

end HSpace

/-- **The loop space case.** -/
theorem loop_smul_eq {Z : Type*} [TopologicalSpace Z] {z : Z} {N : Type*} [Fintype N]
    (γ : FundamentalGroup (Path z z) (Path.refl z)) (a : HomotopyGroup N (Path z z) (Path.refl z)) : γ • a = a :=
  hspace_smul_eq (X := Path z z) γ a

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
