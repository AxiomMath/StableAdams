module

public import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Triple.Maps
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Prescribed nullhomotopies of the three nested-triple composites

On the `StableAdams.CubicalRelativeHomotopy` cube model and the nested
pointed arrows `SignedWordHammockDiagram.Nested.{iRep, qRep, deltaRep, Imap, Qmap, Delta}`.

* `clock s t = (1 - s) t` and its continuity (`continuous_clock`);
* `contraction r hr`: for a relative cube `r : I^{m+1} → U` of `(U, S, s₀)` with whole range in
  `S`, the explicit `HomotopyWith` `C_r(s, y) = r(splitAtLast⁻¹((1-s)t, z))` from `r` to the
  constant cube, so `[r]` is the base point (`homotopic_const`, `mk_eq_const`);
* the three composites: `Q_d I_d = *_N` (`QI_eq_const`, `d = m+1`), `Δ_n Q_{n+1} = *_L`
  (`DQ_eq_const`, `n = m+1`), and the explicit `W_p(s, z) = p(splitAtLast⁻¹(1-s, z))`
  (`wHomotopy`) with `I_n Δ_n = *_M` in every degree `n ≥ 0` (`ID_eq_const`).

No exactness, kernel-to-image implication, HEP or compression is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped unitInterval Topology Topology.Homotopy StableAdams.CubicalRelativeHomotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.NestedZero

open StableAdams.CubicalRelativeHomotopy StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Nested

/-! ### The real clock `(1 - s) t` -/

/-- The clock `(s, t) ↦ (1 - s) t` on the unit interval. -/
def clock (s t : I) : I :=
  ⟨(1 - (s : ℝ)) * t, mul_nonneg (sub_nonneg.2 s.2.2) t.2.1, by
    have h1 : (1 - (s : ℝ)) ≤ 1 := by linarith [s.2.1]
    nlinarith [t.2.1, t.2.2, s.2.1, s.2.2]⟩

lemma clock_val (s t : I) : (clock s t : ℝ) = (1 - (s : ℝ)) * t := rfl

lemma continuous_clock : Continuous (fun p : I × I => clock p.1 p.2) :=
  Continuous.subtype_mk ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)) _

lemma clock_zero (t : I) : clock 0 t = t := Subtype.ext (by simp [clock_val])

lemma clock_one (t : I) : clock 1 t = 0 := Subtype.ext (by simp [clock_val])

lemma clock_right_zero (s : I) : clock s 0 = 0 := Subtype.ext (by simp [clock_val])

/-! ### The contraction `C_r` -/

section Contraction

variable {U : Type*} [TopologicalSpace U] {S : Set U} {s₀ : S} {m : ℕ}

/-- The input `splitAtLast⁻¹((1-s)t, z)` where `(t, z) = splitAtLast y`. -/
def contrInput (sy : I × (I^ Fin (m + 1))) : I^ Fin (m + 1) :=
  Cube.splitAtLast.symm ⟨clock sy.1 (Cube.splitAtLast sy.2).1, (Cube.splitAtLast sy.2).2⟩

lemma continuous_contrInput : Continuous (contrInput (m := m)) :=
  Cube.splitAtLast.symm.continuous.comp (Continuous.prodMk
    (continuous_clock.comp (continuous_fst.prodMk
      ((continuous_fst.comp Cube.splitAtLast.continuous).comp continuous_snd)))
    ((continuous_snd.comp Cube.splitAtLast.continuous).comp continuous_snd))

lemma contrInput_zero (y : I^ Fin (m + 1)) : contrInput (0, y) = y := by
  simp [contrInput, clock_zero]

lemma contrInput_one_mem (y : I^ Fin (m + 1)) : contrInput (1, y) ∈ ⊔I^(m + 1) := by
  rw [Cube.mem_boundaryJar_iff_splitAtLast]
  left
  simp [contrInput, clock_one]

lemma contrInput_mem_jar (s : I) {y : I^ Fin (m + 1)} (hy : y ∈ ⊔I^(m + 1)) :
    contrInput (s, y) ∈ ⊔I^(m + 1) := by
  rw [Cube.mem_boundaryJar_iff_splitAtLast] at hy ⊢
  simp only [contrInput, Homeomorph.apply_symm_apply]
  rcases hy with hy | hy
  · left; rw [hy, clock_right_zero]
  · right; exact hy

/-- **The specified relative contraction** `C_r(s, y) = r(splitAtLast⁻¹((1-s)t, z))` of a relative
cube with whole range in `S`, as an actual `HomotopyWith` witness for the relative relation. -/
def contraction (r : RelGenLoop (m + 1) U S s₀) (hr : ∀ y, r.val y ∈ S) :
    ContinuousMap.HomotopyWith r.val (RelGenLoop.const : RelGenLoop (m + 1) U S s₀).val
      (fun g => g ∈ RelGenLoop (m + 1) U S s₀) where
  toFun sy := r.val (contrInput sy)
  continuous_toFun := r.val.continuous.comp continuous_contrInput
  map_zero_left y := by simp only [contrInput_zero]
  map_one_left y := r.property.2 _ (contrInput_one_mem y)
  prop' s := ⟨fun y _ => hr _, fun y hy => r.property.2 _ (contrInput_mem_jar s hy)⟩

/-- Hence the defining relative relation `r ≈ const`. -/
theorem homotopic_const (r : RelGenLoop (m + 1) U S s₀) (hr : ∀ y, r.val y ∈ S) :
    RelGenLoop.Homotopic r RelGenLoop.const :=
  ⟨contraction r hr⟩

theorem mk_eq_const (r : RelGenLoop (m + 1) U S s₀) (hr : ∀ y, r.val y ∈ S) :
    (⟦r⟧ : π_rel (m + 1) U S s₀) = ⟦RelGenLoop.const⟧ :=
  Quotient.sound (homotopic_const r hr)

end Contraction

/-! ### The three composites -/

section Triple

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A) (b : B)

/-- The representative `q_d(i_d(p))` has whole range in `A`. -/
theorem qi_range {m : ℕ} (p : RelGenLoop (m + 1) A (BA A B) (bA A B h b)) (y : I^ Fin (m + 1)) :
    (qRep A B h b (m + 1) (iRep A B h b (m + 1) p)).val y ∈ A :=
  (p.val y).property

/-- **`Q_d(I_d(x)) = *_N` for `d = m + 1 ≥ 1`.** -/
theorem QI_eq_const (m : ℕ) (x : π_rel (m + 1) A (BA A B) (bA A B h b)) :
    Qmap A B h b (m + 1) (Imap A B h b (m + 1) x) = ⟦RelGenLoop.const⟧ := by
  induction x using Quotient.inductionOn with
  | h p => exact mk_eq_const _ (qi_range A B h b p)

/-- The representative `δ_n(q_{n+1}(p))` has whole range in `B_A`. -/
theorem dq_range {m : ℕ} (p : RelGenLoop (m + 1 + 1) X B b) (y : I^ Fin (m + 1)) :
    (deltaRep A B h b (qRep A B h b (m + 1 + 1) p)).val y ∈ BA A B :=
  p.property.1 _ (Cube.inclToTop.mem_boundary y)

/-- Its underlying `X`-value is `p(inclToTop y)`. -/
theorem dq_val {m : ℕ} (p : RelGenLoop (m + 1 + 1) X B b) (y : I^ Fin (m + 1)) :
    ((deltaRep A B h b (qRep A B h b (m + 1 + 1) p)).val y : X) = p.val (Cube.inclToTop y) := rfl

/-- **`Δ_n(Q_{n+1}(x)) = *_L` for `n = m + 1 ≥ 1`.** -/
theorem DQ_eq_const (m : ℕ) (x : π_rel (m + 1 + 1) X B b) :
    Delta A B h b (m + 1) (Qmap A B h b (m + 1 + 1) x) = ⟦RelGenLoop.const⟧ := by
  induction x using Quotient.inductionOn with
  | h p => exact mk_eq_const _ (dq_range A B h b p)

/-- The input `splitAtLast⁻¹(1 - s, z)`. -/
def wInput {n : ℕ} (sz : I × (I^ Fin n)) : I^ Fin (n + 1) :=
  Cube.splitAtLast.symm ⟨σ sz.1, sz.2⟩

lemma continuous_wInput {n : ℕ} : Continuous (wInput (n := n)) :=
  Cube.splitAtLast.symm.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)

lemma wInput_mem_jar_of_boundary {n : ℕ} (s : I) {z : I^ Fin n} (hz : z ∈ ∂I^n) :
    wInput (s, z) ∈ ⊔I^(n + 1) := by
  rw [Cube.mem_boundaryJar_iff_splitAtLast]
  right
  simpa [wInput] using hz

lemma wInput_one_mem {n : ℕ} (z : I^ Fin n) : wInput (1, z) ∈ ⊔I^(n + 1) := by
  rw [Cube.mem_boundaryJar_iff_splitAtLast]
  left
  simp [wInput]

/-- **The third composite's homotopy** `W_p(s, z) = p(splitAtLast⁻¹(1 - s, z))`, an actual
`M_n`-relative homotopy from `i_n(δ_n(p))` to the constant `b`. -/
def wHomotopy {n : ℕ} (p : RelGenLoop (n + 1) X A (aPt A B h b)) :
    ContinuousMap.HomotopyWith (iRep A B h b n (deltaRep A B h b p)).val
      (RelGenLoop.const : RelGenLoop n X B b).val (fun g => g ∈ RelGenLoop n X B b) where
  toFun sz := p.val (wInput sz)
  continuous_toFun := p.val.continuous.comp continuous_wInput
  map_zero_left z := by
    change p.val (Cube.splitAtLast.symm ⟨σ 0, z⟩) = p.val (Cube.splitAtLast.symm ⟨1, z⟩)
    rw [unitInterval.symm_zero]
  map_one_left z := p.property.2 _ (wInput_one_mem z)
  prop' s := ⟨fun z hz => by
      change p.val (wInput (s, z)) ∈ B
      rw [p.property.2 _ (wInput_mem_jar_of_boundary s hz)]
      exact b.property,
    fun z hz => p.property.2 _ (wInput_mem_jar_of_boundary s (Cube.boundaryJar_subset_boundary n hz))⟩

/-- **`I_n(Δ_n(x)) = *_M` for every `n ≥ 0`.** -/
theorem ID_eq_const (n : ℕ) (x : π_rel (n + 1) X A (aPt A B h b)) :
    Imap A B h b n (Delta A B h b n x) = ⟦RelGenLoop.const⟧ := by
  induction x using Quotient.inductionOn with
  | h p => exact Quotient.sound ⟨wHomotopy A B h b p⟩

end Triple

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.NestedZero
