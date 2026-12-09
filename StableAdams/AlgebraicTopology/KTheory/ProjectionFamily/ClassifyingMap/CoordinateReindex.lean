module

public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.LocallyConstantRank
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coordinate reindexings of classifying maps are homotopic to the identity

A `CoordInj` is an injective coordinate map `σ : ℕ → ℕ` with an explicit inverse on its decidable range and a stage
bound; `conjZ C A` conjugates an infinite matrix by it. Through the odd-embedding rotations
(`oddRotHomotopy`, `unitRHomotopy`):

* `toOdd C`: the odd embedding `a ↦ 2 σ(a) + 1`; `dOdd = toOdd id`, `a ↦ 2a + 1`;
* `oddConj_toOdd`: `conj_{2σ+1} = conj_{2a+1} ∘ conj_σ` on infinite matrices;
* `gConjHtp E : id ≃ gConj E` on `G∞(k)`, lifted rankwise to `MS`;
* **`homotopic_of_conj`**: two classifying maps `f, f' : X → MS` with the same rank and
  `f' x = conj_σ (f x)` as infinite matrices are homotopic. Every coherence of the semiring structure and of the
  Cartan formula below is an instance.
-/

noncomputable section

open Function StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-- An injective coordinate map with an explicit inverse on its decidable range and a stage bound. -/
structure CoordInj where
  σ : ℕ → ℕ
  σinv : ℕ → ℕ
  R : ℕ → Bool
  hR : ∀ i, R i = true ↔ ∃ a, σ a = i
  hinv : ∀ a, σinv (σ a) = a
  S : ℕ → ℕ
  hS : ∀ N a, a < N → σ a < S N

namespace CoordInj

variable (C : CoordInj)

/-- Conjugation of an infinite matrix by the coordinate map. -/
def conjZ (A : ℕ → ℕ → ℂ) (i j : ℕ) : ℂ := if C.R i = true ∧ C.R j = true then A (C.σinv i) (C.σinv j) else 0

/-- The odd embedding `a ↦ 2 σ(a) + 1`. -/
def toOdd : OddEmb where
  g a := 2 * C.σ a + 1
  ginv i := C.σinv (i / 2)
  R i := decide (i % 2 = 1) && C.R (i / 2)
  hR i := by
    constructor
    · intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨a, ha⟩ := (C.hR _).1 h.2
      exact ⟨a, by omega⟩
    · rintro ⟨a, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, (C.hR _).2 ⟨a, by omega⟩⟩
  hinv a := by
    change C.σinv ((2 * C.σ a + 1) / 2) = a
    rw [show (2 * C.σ a + 1) / 2 = C.σ a by omega, C.hinv]
  hodd a := by omega
  S N := 2 * C.S N + 1 + N + N
  hS N a ha := by have := C.hS N a ha; omega
  hS2 N := by omega

end CoordInj

/-- The identity coordinate map. -/
def idInj : CoordInj where
  σ := id
  σinv := id
  R _ := true
  hR i := ⟨fun _ => ⟨i, rfl⟩, fun _ => rfl⟩
  hinv _ := rfl
  S N := N
  hS _ _ h := h

/-- The odd embedding `a ↦ 2a + 1`. -/
abbrev dOdd : OddEmb := idInj.toOdd

theorem oddConj_toOdd (C : CoordInj) (A : ℕ → ℕ → ℂ) :
    oddConjFun C.toOdd A = oddConjFun dOdd (C.conjZ A) := by
  funext i j
  simp only [oddConjFun, CoordInj.toOdd, idInj, CoordInj.conjZ, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, id]
  by_cases hi : i % 2 = 1 <;> by_cases hj : j % 2 = 1 <;> by_cases hRi : C.R (i / 2) = true <;>
    by_cases hRj : C.R (j / 2) = true <;> simp [hi, hj, hRi, hRj]

/-- **Conjugation by an odd embedding is homotopic to the identity.** -/
def gConjHtp (E : OddEmb) (k : ℕ) : (ContinuousMap.id (Ginf k)).Homotopy (gConj E k) :=
  (unitRHomotopy k).trans (oddRotHomotopy E k)

theorem homotopic_gConj {X : Type} [TopologicalSpace X] [CompactSpace X] (E : OddEmb) (f : C(X, MS)) :
    f.Homotopic ((sigM fun n => gConj E n).comp f) :=
  htp_id (liftHtp fun n => gConjHtp E n) f

/-- **Coordinate reindexings of classifying maps are homotopic.** -/
theorem homotopic_of_conj {X : Type} [TopologicalSpace X] [CompactSpace X] (C : CoordInj) (f f' : C(X, MS))
    (hr : ∀ x, (f' x).1 = (f x).1) (hv : ∀ x, (f' x).2.1 = C.conjZ (f x).2.1) : f.Homotopic f' := by
  have e : (sigM fun n => gConj C.toOdd n).comp f = (sigM fun n => gConj dOdd n).comp f' := by
    refine ContinuousMap.ext fun x => ?_
    obtain ⟨n, P⟩ := f x
    change (⟨(f x).1, gConj C.toOdd (f x).1 (f x).2⟩ : MS) = ⟨(f' x).1, gConj dOdd (f' x).1 (f' x).2⟩
    refine sig_val_eq (hr x).symm ?_
    rw [gConj_val, gConj_val, hv x, oddConj_toOdd]
  exact ((homotopic_gConj C.toOdd f).trans (e ▸ (homotopic_gConj dOdd f').symm))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
