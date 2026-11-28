module

public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.GrassmannianExteriorPower
public import StableAdams.Topology.VectorBundle.Classification.Complement
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.LocallyConstantRank
import Mathlib.Tactic.Basify
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exterior powers of classes of locally constant rank

On the classifying space of all ranks `MS = Σ n, G∞(n)`:

* **`lamMS k : C(MS, MS)`**, `⟨n, P⟩ ↦ ⟨n.choose k, λᵏ P⟩`, rankwise the exterior power `lamG`;
* **`lamS k : VectS X → VectS X`**, `[f] ↦ [λᵏ ∘ f]`, well defined on homotopy classes;
* **`lamS_zero`**: `λ⁰ v = [ℂ]`, the trivial line (`extZ_zero`, the `1 × 1` identity at the empty
  subset).
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

variable (k : ℕ)

/-- **The exterior power on the classifying space of all ranks.** -/
def lamMS : C(MS, MS) :=
  ⟨Sigma.map (fun n => n.choose k) fun n => lamG k n, continuous_sigma_map.2 fun n => (lamG k n).continuous⟩

@[simp] theorem lamMS_apply (n : ℕ) (P : Ginf n) : lamMS k ⟨n, P⟩ = ⟨n.choose k, lamG k n P⟩ := rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The `k`-th exterior power of a class of locally constant rank.** -/
def lamS : VectS X → VectS X :=
  Quotient.map (fun f : C(X, MS) => (lamMS k).comp f) fun _ _ h => (ContinuousMap.Homotopic.refl _).comp h

theorem lamS_mk (f : C(X, MS)) : lamS k (⟦f⟧ : VectS X) = ⟦(lamMS k).comp f⟧ := rfl

/-! ### The zeroth exterior power -/

theorem fs_eq_empty_iff (i : ℕ) : fs i = ∅ ↔ i = 0 := by
  constructor
  · intro h
    have := Finset.equivBitIndices.symm_apply_apply i
    rw [← this, show Finset.equivBitIndices i = ∅ from h]
    rfl
  · rintro rfl; rfl

theorem extZ_zero (z : ℕ → ℕ → ℂ) (i j : ℕ) : extZ 0 z i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  unfold extZ
  simp only [Finset.card_eq_zero, fs_eq_empty_iff]
  split_ifs <;> simp

theorem trivPlane_one_val (i j : ℕ) : (trivPlane 1).1 i j = if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [trivPlane_eq]
  change padG 1 1 (idGrass rfl) i j = _
  unfold padG
  by_cases hi : i < 1 <;> by_cases hj : j < 1
  · have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    simp [idGrass]
  · simp [hi, hj]; omega
  · simp [hi]; omega
  · simp [hi]; omega

/-- Points of `MS` of equal rank are equal when their underlying infinite matrices are. -/
theorem sig_val_eq {m n : ℕ} (h : m = n) {z : Ginf m} {w : Ginf n} (hv : z.1 = w.1) :
    (⟨m, z⟩ : MS) = ⟨n, w⟩ := by
  subst h; exact congrArg _ (Subtype.ext hv)

theorem lamMS_zero (u : MS) : lamMS 0 u = ⟨1, lineG⟩ := by
  obtain ⟨n, P⟩ := u
  refine sig_val_eq (Nat.choose_zero_right n) ?_
  funext i j
  change extZ 0 P.1 i j = (trivPlane 1).1 i j
  rw [extZ_zero, trivPlane_one_val]

omit [CompactSpace X] in
/-- **`λ⁰ v` is the trivial line.** -/
theorem lamS_zero (v : VectS X) : lamS 0 v = vlineS := by
  induction v using Quotient.inductionOn with | h f => ?_
  refine congrArg (Quotient.mk _) (ContinuousMap.ext fun x => ?_)
  exact lamMS_zero (f x)

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
