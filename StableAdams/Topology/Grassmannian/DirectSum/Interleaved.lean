module

public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Interleaved direct sums on the infinite classifiers

The ordered block sum `diag(P, Q)` is not compatible with independent ambient zero-padding
(`diag(P,0,Q) ≠ diag(P,Q,0)`). The **interleaved** sum places the first summand on the even and the second on the
odd ambient coordinates; on padded functions it is a fixed formula, hence strictly compatible with every ambient
enlargement.

* `ilEquiv K : Fin (K*2) ≃ Fin (K+K)`, even `2a ↦ a`, odd `2b+1 ↦ K+b`;
* finite stages: `ilGrass P Q = ilEquiv* (P ⊕ Q) ilEquiv`, a projection of rank `n+m`;
* the padded formula `ilGfun`, with `padG_ilGrass`;
* **`sumGinf : G∞(n) → G∞(m) → G∞(n+m)`**, stagewise the finite one (`sumGinf_stg`), continuous on
  every compact family (`continuous_sumGinf_compact`).
-/

noncomputable section

open Matrix Topology Function

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n m K : ℕ}

/-! ### The interleaving permutation -/

/-- The interleaving, forward: even `2a ↦ a`, odd `2b+1 ↦ K+b`. -/
def ilFwd (K : ℕ) (i : Fin (K * 2)) : Fin (K + K) :=
  if h : i.1 % 2 = 0 then Fin.castAdd K ⟨i.1 / 2, by omega⟩ else Fin.natAdd K ⟨i.1 / 2, by omega⟩

/-- The interleaving, backward. -/
def ilBwd (K : ℕ) (j : Fin (K + K)) : Fin (K * 2) :=
  Fin.addCases (fun a : Fin K => (⟨2 * a.1, by omega⟩ : Fin (K * 2)))
    (fun b : Fin K => (⟨2 * b.1 + 1, by omega⟩ : Fin (K * 2))) j

theorem ilBwd_ilFwd (K : ℕ) (i : Fin (K * 2)) : ilBwd K (ilFwd K i) = i := by
  apply Fin.ext
  by_cases h : i.1 % 2 = 0
  · simp only [ilFwd, h, ↓reduceDIte, ilBwd, Fin.addCases_left]; omega
  · simp only [ilFwd, h, ↓reduceDIte, ilBwd, Fin.addCases_right]; omega

theorem ilFwd_ilBwd (K : ℕ) (j : Fin (K + K)) : ilFwd K (ilBwd K j) = j := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · have h : (2 * a.1) % 2 = 0 := by omega
    simp only [ilBwd, Fin.addCases_left, ilFwd, h, ↓reduceDIte]
    exact Fin.ext (by simp)
  · have h : ¬ (2 * b.1 + 1) % 2 = 0 := by omega
    simp only [ilBwd, Fin.addCases_right, ilFwd, h, ↓reduceDIte]
    exact Fin.ext (by simp; omega)

/-- **The interleaving** `Fin (K*2) ≃ Fin (K+K)`. -/
def ilEquiv (K : ℕ) : Fin (K * 2) ≃ Fin (K + K) where
  toFun := ilFwd K
  invFun := ilBwd K
  left_inv := ilBwd_ilFwd K
  right_inv := ilFwd_ilBwd K

theorem ilEquiv_even (i : Fin (K * 2)) (h : i.1 % 2 = 0) : ilEquiv K i = Fin.castAdd K ⟨i.1 / 2, by omega⟩ := by
  change ilFwd K i = _
  simp [ilFwd, h]

theorem ilEquiv_odd (i : Fin (K * 2)) (h : ¬ i.1 % 2 = 0) : ilEquiv K i = Fin.natAdd K ⟨i.1 / 2, by omega⟩ := by
  change ilFwd K i = _
  simp [ilFwd, h]

/-! ### Finite interleaved sums -/

theorem ilGrass_mem (P : Grass n K) (Q : Grass m K) :
    (bsum P.1 Q.1).submatrix (ilEquiv K) (ilEquiv K) ∈ Grass (n + m) (K * 2) := by
  have hg := gsum_mem P.2 Q.2
  refine ⟨isStarProjection_iff'.mpr ⟨?_, ?_⟩, ?_⟩
  · change (bsum P.1 Q.1).submatrix (ilEquiv K) (ilEquiv K) * (bsum P.1 Q.1).submatrix (ilEquiv K) (ilEquiv K) = _
    rw [submatrix_mul_equiv, hg.1.isIdempotentElem.eq]
  · rw [star_eq_conjTranspose, conjTranspose_submatrix, ← star_eq_conjTranspose, hg.1.isSelfAdjoint.star_eq]
  · rw [rank_submatrix, hg.2]

/-- **The interleaved sum of projections.** -/
def ilGrass (P : Grass n K) (Q : Grass m K) : Grass (n + m) (K * 2) :=
  ⟨(bsum P.1 Q.1).submatrix (ilEquiv K) (ilEquiv K), ilGrass_mem P Q⟩

theorem continuous_ilGrass : Continuous fun p : Grass n K × Grass m K => ilGrass p.1 p.2 :=
  ((continuous_bsum.comp (continuous_subtype_val.prodMap continuous_subtype_val)).matrix_submatrix _ _).subtype_mk _

/-! ### Padded formulas -/

/-- The interleaved sum of padded projections. -/
def ilGfun (A B : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ := fun i j =>
  if i % 2 = 0 then (if j % 2 = 0 then A (i / 2) (j / 2) else 0) else (if j % 2 = 0 then 0 else B (i / 2) (j / 2))

theorem padG_ilGrass (P : Grass n K) (Q : Grass m K) :
    padG (n + m) (K * 2) (ilGrass P Q) = ilGfun (padG n K P) (padG m K Q) := by
  funext i j
  by_cases hi : i < K * 2
  · by_cases hj : j < K * 2
    · have hki : i / 2 < K := by omega
      have hkj : j / 2 < K := by omega
      have hl : padG (n + m) (K * 2) (ilGrass P Q) i j = (bsum P.1 Q.1) (ilEquiv K ⟨i, hi⟩) (ilEquiv K ⟨j, hj⟩) := by
        simp only [padG, hi, hj, ↓reduceDIte]; rfl
      rw [hl]
      by_cases hp : i % 2 = 0 <;> by_cases hq : j % 2 = 0
      · rw [ilEquiv_even _ hp, ilEquiv_even _ hq, bsum_cc]; simp [ilGfun, padG, hp, hq, hki, hkj]
      · rw [ilEquiv_even _ hp, ilEquiv_odd _ hq, bsum_cn]; simp [ilGfun, hp, hq]
      · rw [ilEquiv_odd _ hp, ilEquiv_even _ hq, bsum_nc]; simp [ilGfun, hp, hq]
      · rw [ilEquiv_odd _ hp, ilEquiv_odd _ hq, bsum_nn]; simp [ilGfun, padG, hp, hq, hki, hkj]
    · have hkj : ¬ j / 2 < K := by omega
      simp only [padG, hi, hj, ↓reduceDIte, ilGfun, hkj]
      split_ifs <;> rfl
  · have hki : ¬ i / 2 < K := by omega
    simp only [padG, hi, ↓reduceDIte, ilGfun, hki]
    split_ifs <;> rfl

/-! ### Common stages -/

theorem stgG_aIt (N k : ℕ) (P : Grass n N) :
    stgG n (N + k) (Union.aIt (fun N => (aG : Grass n N → Grass n (N + 1))) N k P) = stgG n N P :=
  Subtype.ext (Union.pad_aIt (X := fun N => ↥(Grass n N)) (fun N => (aG : Grass n N → Grass n (N + 1)))
    (fun N P => padG_aG P) N k P)

theorem continuous_aItG (N k : ℕ) : Continuous (Union.aIt (fun N => (aG : Grass n N → Grass n (N + 1))) N k) :=
  (Union.isClosedEmbedding_aIt (X := fun N => ↥(Grass n N)) (fun N => (aG : Grass n N → Grass n (N + 1)))
    (fun N => isClosedEmbedding_aG) N k).continuous

/-- Two compact families of infinite projections of possibly different ranks lie in a common stage. -/
theorem exists_commonG {X : Type} [TopologicalSpace X] [CompactSpace X] (L : C(X, Ginf n)) (L' : C(X, Ginf m)) :
    ∃ (K : ℕ) (g : C(X, Grass n K)) (g' : C(X, Grass m K)), (∀ t, stgG n K (g t) = L t) ∧
      ∀ t, stgG m K (g' t) = L' t := by
  obtain ⟨N₁, g₁, h₁⟩ := exists_liftG_of_compact L
  obtain ⟨N₂, g₂, h₂⟩ := exists_liftG_of_compact L'
  rcases le_total N₁ N₂ with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨N₁ + k, ⟨_, (continuous_aItG N₁ k).comp g₁.continuous⟩, g₂,
      fun t => (stgG_aIt _ _ _).trans (h₁ t), h₂⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨N₂ + k, g₁, ⟨_, (continuous_aItG N₂ k).comp g₂.continuous⟩, h₁,
      fun t => (stgG_aIt _ _ _).trans (h₂ t)⟩

/-! ### Infinite interleaved sums -/

/-- **The interleaved direct sum of infinite projections.** -/
def sumGinf (P : Ginf n) (Q : Ginf m) : Ginf (n + m) :=
  ⟨ilGfun P.1 Q.1, by
    obtain ⟨K, g, g', hg, hg'⟩ := exists_commonG (X := PUnit) (ContinuousMap.const _ P) (ContinuousMap.const _ Q)
    refine ⟨K * 2, ilGrass (g PUnit.unit) (g' PUnit.unit), ?_⟩
    rw [padG_ilGrass]
    exact congrArg₂ ilGfun (congrArg Subtype.val (hg PUnit.unit)) (congrArg Subtype.val (hg' PUnit.unit))⟩

theorem sumGinf_stg (P : Grass n K) (Q : Grass m K) :
    sumGinf (stgG n K P) (stgG m K Q) = stgG (n + m) (K * 2) (ilGrass P Q) := Subtype.ext (padG_ilGrass P Q).symm

/-- **Continuity on compact families** of the interleaved sum of projections. -/
theorem continuous_sumGinf_compact {X : Type} [TopologicalSpace X] [CompactSpace X] (L : C(X, Ginf n))
    (L' : C(X, Ginf m)) : Continuous fun t => sumGinf (L t) (L' t) := by
  obtain ⟨K, g, g', hg, hg'⟩ := exists_commonG L L'
  have : (fun t => sumGinf (L t) (L' t)) = fun t => stgG (n + m) (K * 2) (ilGrass (g t) (g' t)) := by
    funext t; rw [← hg t, ← hg' t, sumGinf_stg]
  rw [this]
  exact (Union.continuous_stg _ _).comp (continuous_ilGrass.comp (g.continuous.prodMk g'.continuous))

end StableAdams.ConnectiveComplexKTheory.KGeom
