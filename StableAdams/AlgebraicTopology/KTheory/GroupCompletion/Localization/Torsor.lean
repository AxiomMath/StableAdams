module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Rotation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Arrows with a common `β` form a torsor under the level unitaries

Let `u₀, u : (m, n) → (M, N)` be arrows of `S⁻¹𝒰` with the same second isometry `β`. Then

* **`torV u₀ u = α α₀* + φ φ₀*`** is a unitary of `ℂ^M` (**`torV_unitary`**, **`torV_unitary'`**), so
  **`torArr u₀ u = (torV u₀ u, 1, 0) : (M, N) → (M, N)`** is an arrow of `S⁻¹𝒰` at level `N`;
* **`sComp_torArr`**: `u₀ ≫ torArr u₀ u = u`;
* **`levelCancel`**: arrows `(g, 1, 0)` and `(g', 1, 0)` at `(M, N)` with `u₀ ≫ (g, 1, 0) = u₀ ≫ (g', 1, 0)` are
  equal.

The algebra is done on the `S × S` corners (`S = M + N + m`), using the six defining identities of the arrows
(**`SRel`**).
-/

noncomputable section

open Finset Matrix

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.Graded

/-- The diagonal projection onto the first `j` coordinates, as an `S × S` matrix. -/
abbrev dP (S j : ℕ) : Matrix (Fin S) (Fin S) ℂ := toM S (idV j)

/-! ### The corner identities of an arrow -/

section Rel

variable (S : ℕ) (u : SMor)

/-- **The corner identities of an arrow**, at a size `S` bounding all four grades. -/
structure SRel : Prop where
  r1 : (toM S u.α)ᴴ * toM S u.α = dP S u.m
  r2 : (toM S u.β)ᴴ * toM S u.β = dP S u.n
  r3 : (toM S u.φ)ᴴ * toM S u.φ + toM S u.β * (toM S u.β)ᴴ = dP S u.N
  r4 : toM S u.φ * (toM S u.φ)ᴴ + toM S u.α * (toM S u.α)ᴴ = dP S u.M
  r5 : (toM S u.α)ᴴ * toM S u.φ = 0
  r6 : toM S u.φ * toM S u.β = 0
  sαR : toM S u.α * dP S u.m = toM S u.α
  sαL : dP S u.M * toM S u.α = toM S u.α
  sφR : toM S u.φ * dP S u.N = toM S u.φ
  sφL : dP S u.M * toM S u.φ = toM S u.φ
  sβR : toM S u.β * dP S u.n = toM S u.β
  sβL : dP S u.N * toM S u.β = toM S u.β

theorem toM_mmV_raise {n : ℕ} (h : n ≤ S) {A B : ℕ → ℕ → ℂ} (hA : ∀ k l, n ≤ l → A k l = 0) :
    toM S (mmV n A B) = toM S A * toM S B := by
  rw [mmV_size_le h hA, toM_mmV]

theorem ctV_cols {r c : ℕ} {A : ℕ → ℕ → ℂ} (h : RS r c A) : ∀ k l, r ≤ l → ctV A k l = 0 :=
  fun k l hl => colS (RS_ctV h) k l hl

theorem sRel (hm : u.m ≤ S) (hn : u.n ≤ S) (hM : u.M ≤ S) (hN : u.N ≤ S) : SRel S u where
  r1 := by rw [← toM_ctV, ← toM_mmV_raise S hM (ctV_cols u.sα), u.e1]
  r2 := by rw [← toM_ctV, ← toM_mmV_raise S hN (ctV_cols u.sβ), u.e2]
  r3 := by
    rw [← toM_ctV, ← toM_ctV, ← toM_mmV_raise S hM (ctV_cols u.sφ), ← toM_mmV_raise S hn (colS u.sβ), ← toM_add,
      u.e3]
  r4 := by
    rw [← toM_ctV, ← toM_ctV, ← toM_mmV_raise S hN (colS u.sφ), ← toM_mmV_raise S hm (colS u.sα), ← toM_add, u.e4]
  r5 := by rw [← toM_ctV, ← toM_mmV_raise S hM (ctV_cols u.sα), u.e5, toM_zero]
  r6 := by rw [← toM_mmV_raise S hN (colS u.sφ), u.e6, toM_zero]
  sαR := by rw [← toM_mmV, mmV_idV_right (colS u.sα) hm]
  sαL := by rw [← toM_mmV, mmV_idV_left (rowS u.sα) hM]
  sφR := by rw [← toM_mmV, mmV_idV_right (colS u.sφ) hN]
  sφL := by rw [← toM_mmV, mmV_idV_left (rowS u.sφ) hM]
  sβR := by rw [← toM_mmV, mmV_idV_right (colS u.sβ) hn]
  sβL := by rw [← toM_mmV, mmV_idV_left (rowS u.sβ) hN]

end Rel

/-! ### The torsor arrow -/

section Torsor

variable (u₀ u : SMor)

/-- **The comparison unitary** `α α₀* + φ φ₀*`. -/
def torV : ℕ → ℕ → ℂ := mmV u.m u.α (ctV u₀.α) + mmV u.N u.φ (ctV u₀.φ)

/-- The common size. -/
def tS : ℕ := u₀.M + u₀.N + u₀.m + u₀.n

theorem tS_m : u₀.m ≤ tS u₀ := by unfold tS; omega
theorem tS_n : u₀.n ≤ tS u₀ := by unfold tS; omega
theorem tS_M : u₀.M ≤ tS u₀ := by unfold tS; omega
theorem tS_N : u₀.N ≤ tS u₀ := by unfold tS; omega

variable {u₀ u} (hm : u.m = u₀.m) (hn : u.n = u₀.n) (hM : u.M = u₀.M) (hN : u.N = u₀.N) (hβ : u.β = u₀.β)
include hm hn hM hN

theorem RS_torV : RS u₀.M u₀.M (torV u₀ u) :=
  RS_add (RS_mmV (fun k l hk => rowS u.sα k l (by omega)) (colS (RS_ctV u₀.sα)))
    (RS_mmV (fun k l hk => rowS u.sφ k l (by omega)) (colS (RS_ctV u₀.sφ)))

theorem toM_torV : toM (tS u₀) (torV u₀ u) =
    toM (tS u₀) u.α * (toM (tS u₀) u₀.α)ᴴ + toM (tS u₀) u.φ * (toM (tS u₀) u₀.φ)ᴴ := by
  rw [torV, toM_add, toM_mmV_raise _ (hm ▸ tS_m u₀) (colS u.sα), toM_mmV_raise _ (hN ▸ tS_N u₀) (colS u.sφ), toM_ctV,
    toM_ctV]

include hβ

theorem torAlg :
    let S := tS u₀
    let A₀ := toM S u₀.α; let F₀ := toM S u₀.φ; let B := toM S u₀.β
    let A := toM S u.α; let F := toM S u.φ
    (A₀ * Aᴴ + F₀ * Fᴴ) * (A * A₀ᴴ + F * F₀ᴴ) = dP S u₀.M ∧
    (A * A₀ᴴ + F * F₀ᴴ) * (A₀ * Aᴴ + F₀ * Fᴴ) = dP S u₀.M ∧
    (A * A₀ᴴ + F * F₀ᴴ) * A₀ = A ∧ (A * A₀ᴴ + F * F₀ᴴ) * F₀ = F := by
  intro S A₀ F₀ B A F
  have h0 := sRel S u₀ (tS_m u₀) (tS_n u₀) (tS_M u₀) (tS_N u₀)
  have h1 := sRel S u (hm ▸ tS_m u₀) (hn ▸ tS_n u₀) (hM ▸ tS_M u₀) (hN ▸ tS_N u₀)
  have x1 := h1.r1; rw [hm] at x1
  have x3' := h1.r3; rw [hβ, hN] at x3'
  have x4 := h1.r4; rw [hM] at x4
  have x5 := h1.r5
  have x6 := h1.r6; rw [hβ] at x6
  have xαR := h1.sαR; rw [hm] at xαR
  have xφR := h1.sφR; rw [hN] at xφR
  have e5' : F₀ᴴ * A₀ = 0 := by
    have := congrArg Matrix.conjTranspose h0.r5
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have x5' : Fᴴ * A = 0 := by
    have := congrArg Matrix.conjTranspose x5
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at this
  have x3 : Fᴴ * F = dP S u₀.N - B * Bᴴ := eq_sub_of_add_eq x3'
  have o3 : F₀ᴴ * F₀ = dP S u₀.N - B * Bᴴ := eq_sub_of_add_eq h0.r3
  have aX : ∀ X, Aᴴ * (A * X) = dP S u₀.m * X := fun X => by rw [← Matrix.mul_assoc, x1]
  have aF : ∀ X, Aᴴ * (F * X) = 0 := fun X => by rw [← Matrix.mul_assoc, x5, Matrix.zero_mul]
  have fA : ∀ X, Fᴴ * (A * X) = 0 := fun X => by rw [← Matrix.mul_assoc, x5', Matrix.zero_mul]
  have fF : ∀ X, Fᴴ * (F * X) = dP S u₀.N * X - B * (Bᴴ * X) := fun X => by
    rw [← Matrix.mul_assoc, x3, Matrix.sub_mul, Matrix.mul_assoc]
  have a0X : ∀ X, A₀ᴴ * (A₀ * X) = dP S u₀.m * X := fun X => by rw [← Matrix.mul_assoc, h0.r1]
  have a0F : ∀ X, A₀ᴴ * (F₀ * X) = 0 := fun X => by rw [← Matrix.mul_assoc, h0.r5, Matrix.zero_mul]
  have f0A : ∀ X, F₀ᴴ * (A₀ * X) = 0 := fun X => by rw [← Matrix.mul_assoc, e5', Matrix.zero_mul]
  have f0F : ∀ X, F₀ᴴ * (F₀ * X) = dP S u₀.N * X - B * (Bᴴ * X) := fun X => by
    rw [← Matrix.mul_assoc, o3, Matrix.sub_mul, Matrix.mul_assoc]
  have dA0 : ∀ X, A₀ * (dP S u₀.m * X) = A₀ * X := fun X => by rw [← Matrix.mul_assoc, h0.sαR]
  have dA : ∀ X, A * (dP S u₀.m * X) = A * X := fun X => by rw [← Matrix.mul_assoc, xαR]
  have dF0 : ∀ X, F₀ * (dP S u₀.N * X) = F₀ * X := fun X => by rw [← Matrix.mul_assoc, h0.sφR]
  have dF : ∀ X, F * (dP S u₀.N * X) = F * X := fun X => by rw [← Matrix.mul_assoc, xφR]
  have bF0 : ∀ X, F₀ * (B * X) = 0 := fun X => by rw [← Matrix.mul_assoc, h0.r6, Matrix.zero_mul]
  have bF : ∀ X, F * (B * X) = 0 := fun X => by rw [← Matrix.mul_assoc, x6, Matrix.zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [add_mul, mul_add, Matrix.mul_assoc, aX, aF, fA, fF, dA0, dF0, Matrix.mul_sub, bF0, Matrix.mul_zero,
      add_zero, zero_add, sub_zero]
    rw [add_comm]; exact h0.r4
  · simp only [add_mul, mul_add, Matrix.mul_assoc, a0X, a0F, f0A, f0F, dA, dF, Matrix.mul_sub, bF, Matrix.mul_zero,
      add_zero, zero_add, sub_zero]
    rw [add_comm]; exact x4
  · have a0 : A₀ᴴ * A₀ = dP S u₀.m := h0.r1
    have xa : A * dP S u₀.m = A := xαR
    simp only [add_mul, Matrix.mul_assoc, a0, e5', xa, Matrix.mul_zero, add_zero]
  · have o5 : A₀ᴴ * F₀ = 0 := h0.r5
    have xf : F * dP S u₀.N = F := xφR
    have x6' : F * B = 0 := x6
    simp only [add_mul, Matrix.mul_assoc, o5, o3, Matrix.mul_sub, xf, Matrix.mul_zero, zero_add]
    rw [← Matrix.mul_assoc F B, x6', Matrix.zero_mul, sub_zero]

theorem torV_unitary : mmV u₀.M (ctV (torV u₀ u)) (torV u₀ u) = idV u₀.M := by
  have hR := RS_torV hm hn hM hN
  refine eq_of_toM (S := tS u₀) (RS_mono (RS_ctV_ctV_mmV hR) (tS_M u₀) (tS_M u₀))
    (RS_mono (RS_idV _) (tS_M u₀) (tS_M u₀)) ?_
  rw [toM_mmV_raise _ (tS_M u₀) (ctV_cols hR), toM_ctV, toM_torV hm hn hM hN, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact (torAlg hm hn hM hN hβ).1

theorem torV_unitary' : mmV u₀.M (torV u₀ u) (ctV (torV u₀ u)) = idV u₀.M := by
  have hR := RS_torV hm hn hM hN
  refine eq_of_toM (S := tS u₀) (RS_mono (RS_mmV_ctV hR) (tS_M u₀) (tS_M u₀))
    (RS_mono (RS_idV _) (tS_M u₀) (tS_M u₀)) ?_
  rw [toM_mmV_raise _ (tS_M u₀) (colS hR), toM_ctV, toM_torV hm hn hM hN, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose]
  exact (torAlg hm hn hM hN hβ).2.1

/-- **The torsor arrow** `(torV u₀ u, 1, 0) : (M, N) → (M, N)`. -/
def torArr : SMor where
  m := u₀.M
  n := u₀.N
  M := u₀.M
  N := u₀.N
  α := torV u₀ u
  β := idV u₀.N
  φ := 0
  hrank := Nat.add_comm _ _
  sα := RS_torV hm hn hM hN
  sβ := RS_idV _
  sφ := RS_zero _ _
  e1 := torV_unitary hm hn hM hN hβ
  e2 := by rw [ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl]
  e3 := by rw [ctV_zero, mmV_zero_right, zero_add, ctV_idV, mmV_idV_left (rowS (RS_idV _)) le_rfl]
  e4 := by rw [mmV_zero_left, zero_add]; exact torV_unitary' hm hn hM hN hβ
  e5 := mmV_zero_right _ _
  e6 := mmV_zero_left _ _

/-- **`u₀ ≫ torArr u₀ u = u`.** -/
theorem sComp_torArr : sComp u₀ (torArr hm hn hM hN hβ) rfl = u := by
  have hR := RS_torV hm hn hM hN
  have alg := torAlg hm hn hM hN hβ
  refine SMor.ext hm.symm hn.symm hM.symm hN.symm ?_ ?_ ?_
  · change mmV u₀.M (torV u₀ u) u₀.α = u.α
    refine eq_of_toM (S := tS u₀) (RS_mono (RS_mmV (rowS hR) (colS u₀.sα)) (tS_M u₀) (tS_m u₀))
      (RS_mono u.sα (hM ▸ tS_M u₀) (hm ▸ tS_m u₀)) ?_
    rw [toM_mmV_raise _ (tS_M u₀) (colS hR), toM_torV hm hn hM hN]
    exact alg.2.2.1
  · change mmV u₀.N (idV u₀.N) u₀.β = u.β
    rw [mmV_idV_left (rowS u₀.sβ) le_rfl, hβ]
  · change mmV u₀.N (mmV u₀.M (torV u₀ u) u₀.φ) (ctV (idV u₀.N)) + 0 = u.φ
    rw [add_zero, ctV_idV, mmV_idV_right (colsMM _ (colS u₀.sφ)) le_rfl]
    refine eq_of_toM (S := tS u₀) (RS_mono (RS_mmV (rowS hR) (colS u₀.sφ)) (tS_M u₀) (tS_N u₀))
      (RS_mono u.sφ (hM ▸ tS_M u₀) (hN ▸ tS_N u₀)) ?_
    rw [toM_mmV_raise _ (tS_M u₀) (colS hR), toM_torV hm hn hM hN]
    exact alg.2.2.2

end Torsor

/-! ### Cancellation of level arrows -/

/-- **Level arrows are determined by their composite with a fixed arrow.** -/
theorem levelCancel (u₀ g g' : SMor) (hgm : g.m = u₀.M) (hgn : g.n = u₀.N) (hgM : g.M = u₀.M) (hgN : g.N = u₀.N)
    (hgβ : g.β = idV g.n) (hgφ : g.φ = 0) (hgm' : g'.m = u₀.M) (hgn' : g'.n = u₀.N) (hgM' : g'.M = u₀.M)
    (hgN' : g'.N = u₀.N) (hgβ' : g'.β = idV g'.n) (hgφ' : g'.φ = 0) (h h')
    (e : sComp u₀ g h = sComp u₀ g' h') : g = g' := by
  let S := tS u₀
  have h0 := sRel S u₀ (tS_m u₀) (tS_n u₀) (tS_M u₀) (tS_N u₀)
  have eα : mmV g.m g.α u₀.α = mmV g'.m g'.α u₀.α := congrArg SMor.α e
  have eφ : compφ u₀ g = compφ u₀ g' := congrArg SMor.φ e
  have gα : RS u₀.M u₀.M g.α := by have := g.sα; rwa [hgM, hgm] at this
  have gα' : RS u₀.M u₀.M g'.α := by have := g'.sα; rwa [hgM', hgm'] at this
  unfold compφ at eφ
  rw [hgφ, hgφ', add_zero, add_zero, hgβ, hgβ', hgn, hgn', ctV_idV,
    mmV_idV_right (colsMM _ (colS u₀.sφ)) le_rfl, mmV_idV_right (colsMM _ (colS u₀.sφ)) le_rfl, hgm, hgm'] at eφ
  rw [hgm, hgm'] at eα
  have tα := congrArg (toM S) eα
  have tφ := congrArg (toM S) eφ
  rw [toM_mmV_raise _ (tS_M u₀) (colS gα), toM_mmV_raise _ (tS_M u₀) (colS gα')] at tα tφ
  have dg : toM S g.α * dP S u₀.M = toM S g.α := by rw [← toM_mmV, mmV_idV_right (colS gα) (tS_M u₀)]
  have dg' : toM S g'.α * dP S u₀.M = toM S g'.α := by rw [← toM_mmV, mmV_idV_right (colS gα') (tS_M u₀)]
  have key : toM S g.α = toM S g'.α := by
    rw [← dg, ← dg', ← h0.r4, Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc (toM S g'.α), ← Matrix.mul_assoc (toM S g'.α), tα, tφ]
  have hα : g.α = g'.α := eq_of_toM (RS_mono gα (tS_M u₀) (tS_M u₀)) (RS_mono gα' (tS_M u₀) (tS_M u₀)) key
  exact SMor.ext (hgm.trans hgm'.symm) (hgn.trans hgn'.symm) (hgM.trans hgM'.symm) (hgN.trans hgN'.symm) hα
    (by rw [hgβ, hgβ', hgn, hgn']) (by rw [hgφ, hgφ'])

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
