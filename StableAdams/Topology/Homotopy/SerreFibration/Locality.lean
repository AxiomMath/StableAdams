module

public import StableAdams.Topology.Homotopy.Cube.LowerFaces
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Locality of cube-tested Serre fibrations

If `q : E → B` solves every cube lifting problem whose base homotopy lands in some member of an
open cover of `B`, then `q` is a Serre fibration. Proof: after a Lebesgue-number subdivision of the
cube into a grid each of whose boxes maps into a member of the cover, lifting problems relative to
unions of lower faces are solved by induction on the grid, splitting off the last slab of one
coordinate; the base case is a single box, handled by the retraction onto lower faces.
Ownership: gamma-spectra helper, namespace `StableAdams.GammaSpaceHomotopyTheory.Serre`.
-/

open scoped unitInterval
open Set Function

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {q : C(E, B)}

/-- Lifting problems on `Cube d` relative to `lowerFaces d S`, over the fixed base map `h`. -/
def RelSolvable (q : C(E, B)) {d : ℕ} (S : Finset (Fin d)) (h : C(Cube d, B)) : Prop :=
  ∀ g : C(lowerFaces d S, E), (∀ a : lowerFaces d S, h a = q (g a)) →
    ∃ l : C(Cube d, E), (∀ a : lowerFaces d S, l a = g a) ∧ q.comp l = h

/-- The affine coordinate change `y_j ↦ c + s y_j` (clamped into `I`). -/
def updMap {d : ℕ} (j : Fin d) (c s : ℝ) : C(Cube d, Cube d) :=
  ⟨fun y => update y j (toI (c + s * y j)),
    continuous_id.update j (continuous_toI.comp (by fun_prop))⟩

theorem updMap_apply {d : ℕ} (j : Fin d) (c s : ℝ) (y : Cube d) :
    updMap j c s y = update y j (toI (c + s * y j)) := rfl

theorem updMap_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j) (c s : ℝ) (y : Cube d) :
    updMap j c s y i = y i := by
  simp [updMap_apply, update_of_ne hij]

theorem updMap_self {d : ℕ} (j : Fin d) (c s : ℝ) (y : Cube d) :
    updMap j c s y j = toI (c + s * y j) := by
  simp [updMap_apply]

theorem updMap_self_coe {d : ℕ} (j : Fin d) {c s : ℝ} (y : Cube d) (h0 : 0 ≤ c + s * y j)
    (h1 : c + s * y j ≤ 1) : (updMap j c s y j : ℝ) = c + s * y j := by
  rw [updMap_self, coe_toI h0 h1]

theorem update_ext {d : ℕ} (j : Fin d) {y z : Cube d} (hj : (y j : ℝ) = z j)
    (h : ∀ i, i ≠ j → y i = z i) : y = z := by
  funext i
  by_cases hi : i = j
  · subst hi; exact Subtype.ext hj
  · exact h i hi

theorem updMap_mem_lowerFaces {d : ℕ} {j : Fin d} {s : ℝ} {S : Finset (Fin d)} {y : Cube d}
    (hy : y ∈ lowerFaces d S) : updMap j 0 s y ∈ lowerFaces d S := by
  obtain ⟨i, hi, h0⟩ := hy
  refine ⟨i, hi, ?_⟩
  by_cases hij : i = j
  · subst hij; rw [updMap_self, h0]; exact Subtype.ext (by simp [toI])
  · rw [updMap_ne hij, h0]

theorem updMap_mem_lowerFaces_erase {d : ℕ} {j : Fin d} {c s : ℝ} {S : Finset (Fin d)}
    {y : Cube d} (hy : y ∈ lowerFaces d (S.erase j)) : updMap j c s y ∈ lowerFaces d S := by
  obtain ⟨i, hi, h0⟩ := hy
  obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
  exact ⟨i, hi, by rw [updMap_ne hij, h0]⟩

section split

variable {d : ℕ} (j : Fin d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
include ha0 ha1

theorem left_comp_inv {y : Cube d} (hy : (y j : ℝ) ≤ a) :
    updMap j 0 a (updMap j 0 a⁻¹ y) = y := by
  have hy0 := (y j).2.1
  have e1 : 0 ≤ 0 + a⁻¹ * y j := by positivity
  have e2 : 0 + a⁻¹ * y j ≤ 1 := by
    rw [zero_add, inv_mul_le_iff₀ ha0]; linarith
  refine update_ext j ?_ fun i hi => by rw [updMap_ne hi, updMap_ne hi]
  rw [updMap_self_coe _ _ (by rw [updMap_self_coe _ _ e1 e2]; positivity),
    updMap_self_coe _ _ e1 e2]
  · field_simp; ring
  · rw [updMap_self_coe _ _ e1 e2]; field_simp; linarith

omit ha0 in
theorem right_comp_inv {y : Cube d} (hy : a ≤ (y j : ℝ)) :
    updMap j a (1 - a) (updMap j (-a / (1 - a)) (1 - a)⁻¹ y) = y := by
  have hy1 := (y j).2.2
  have hb : 0 < 1 - a := by linarith
  have ee : -a / (1 - a) + (1 - a)⁻¹ * y j = (y j - a) / (1 - a) := by field_simp; ring
  have e1 : 0 ≤ -a / (1 - a) + (1 - a)⁻¹ * y j := by
    rw [ee]; exact div_nonneg (by linarith) hb.le
  have e2 : -a / (1 - a) + (1 - a)⁻¹ * y j ≤ 1 := by
    rw [ee, div_le_one hb]; linarith
  refine update_ext j ?_ fun i hi => by rw [updMap_ne hi, updMap_ne hi]
  have key : a + (1 - a) * ((y j - a) / (1 - a)) = y j := by field_simp; ring
  rw [updMap_self_coe _ _ ?_ ?_, updMap_self_coe _ _ e1 e2, ee, key]
  · rw [updMap_self_coe _ _ e1 e2, ee, key]; exact (y j).2.1
  · rw [updMap_self_coe _ _ e1 e2, ee, key]; exact hy1

end split

theorem right_eq_left_one {d : ℕ} (j : Fin d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {y : Cube d}
    (hy : y j = 0) : updMap j a (1 - a) y = updMap j 0 a (update y j 1) := by
  refine update_ext j ?_ fun i hi => by rw [updMap_ne hi, updMap_ne hi, update_of_ne hi]
  rw [updMap_self_coe _ _ (by rw [hy]; simp [ha0.le]) (by rw [hy]; simp [ha1.le]),
    updMap_self_coe _ _ (by simp [ha0.le]) (by simp [ha1.le])]
  simp [hy]

/-- Splitting coordinate `j` at `a`: a relative problem is solvable if it is on the slab
`y_j ≤ a` (relative to `S`) and on the slab `a ≤ y_j` (relative to `S ∪ {j}`). -/
theorem relSolvable_split {d : ℕ} (j : Fin d) {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {S : Finset (Fin d)} (h : C(Cube d, B)) (h1 : RelSolvable q S (h.comp (updMap j 0 a)))
    (h2 : RelSolvable q (insert j S) (h.comp (updMap j a (1 - a)))) : RelSolvable q S h := by
  classical
  intro g hgh
  -- the first slab
  let g₁ : C(lowerFaces d S, E) :=
    g.comp ⟨fun z => ⟨updMap j 0 a z, updMap_mem_lowerFaces z.2⟩, by fun_prop⟩
  obtain ⟨l₁, hl₁, hql₁⟩ := h1 g₁ fun z => hgh ⟨updMap j 0 a z, updMap_mem_lowerFaces z.2⟩
  have hql₁' : ∀ z, q (l₁ z) = h (updMap j 0 a z) := fun z =>
    congrArg (fun F : C(Cube d, B) => F z) hql₁
  -- boundary data for the second slab
  let X := lowerFaces d (insert j S)
  let A : Set X := {y | (y : Cube d) j = 0}
  let C : Set X := {y | (y : Cube d) ∈ lowerFaces d (S.erase j)}
  have hA : IsClosed A :=
    (isClosed_singleton.preimage (continuous_apply j)).preimage continuous_subtype_val
  have hC : IsClosed C := (isClosed_lowerFaces d _).preimage continuous_subtype_val
  have hAC : ∀ y : X, y ∈ A ∨ y ∈ C := by
    rintro ⟨y, i, hi, h0⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact Or.inl h0
    · by_cases hij : i = j
      · subst hij; exact Or.inl h0
      · exact Or.inr ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, h0⟩
  let f : C(A, E) := ⟨fun y => l₁ (update (y : Cube d) j 1), by fun_prop⟩
  let f' : C(C, E) :=
    ⟨fun y => g ⟨updMap j a (1 - a) y, updMap_mem_lowerFaces_erase y.2⟩, by fun_prop⟩
  have hff : ∀ y (ha : y ∈ A) (hc : y ∈ C), f ⟨y, ha⟩ = f' ⟨y, hc⟩ := by
    intro y ha hc
    have hmem : update (y : Cube d) j 1 ∈ lowerFaces d S := by
      obtain ⟨i, hi, h0⟩ := hc
      obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
      exact ⟨i, hi, by rw [update_of_ne hij, h0]⟩
    change l₁ (update (y : Cube d) j 1) = g _
    rw [hl₁ ⟨_, hmem⟩]
    change g _ = g _
    congr 1
    exact Subtype.ext (right_eq_left_one j ha0 ha1 ha).symm
  obtain ⟨g₂, hg₂A, hg₂C⟩ := exists_glue hA hC hAC f f' hff
  have hgh₂ : ∀ y : X, h.comp (updMap j a (1 - a)) y = q (g₂ y) := by
    intro y
    rcases hAC y with hy | hy
    · rw [hg₂A ⟨y, hy⟩]
      change h (updMap j a (1 - a) y) = q (l₁ _)
      rw [hql₁', right_eq_left_one j ha0 ha1 hy]
    · rw [hg₂C ⟨y, hy⟩]
      exact hgh ⟨_, updMap_mem_lowerFaces_erase hy⟩
  obtain ⟨l₂, hl₂, hql₂⟩ := h2 g₂ hgh₂
  have hql₂' : ∀ z, q (l₂ z) = h (updMap j a (1 - a) z) := fun z =>
    congrArg (fun F : C(Cube d, B) => F z) hql₂
  -- glue the two lifts
  let ψ₁ := updMap j 0 a⁻¹
  let ψ₂ := updMap j (-a / (1 - a)) (1 - a)⁻¹
  let P : Set (Cube d) := {y | (y j : ℝ) ≤ a}
  let Q : Set (Cube d) := {y | a ≤ (y j : ℝ)}
  have hP : IsClosed P := isClosed_le (by fun_prop) continuous_const
  have hQ : IsClosed Q := isClosed_le continuous_const (by fun_prop)
  have hPQ : ∀ y, y ∈ P ∨ y ∈ Q := fun y => le_total (y j : ℝ) a
  have hψ₁a : ∀ y : Cube d, (y j : ℝ) = a → ψ₁ y = update y j 1 := fun y hy => by
    refine update_ext j ?_ fun i hi => by rw [updMap_ne hi, update_of_ne hi]
    rw [updMap_self, hy, update_self, zero_add, inv_mul_cancel₀ ha0.ne']
    simp [toI]
  have hψ₂a : ∀ y : Cube d, (y j : ℝ) = a → ψ₂ y = update y j 0 := fun y hy => by
    refine update_ext j ?_ fun i hi => by rw [updMap_ne hi, update_of_ne hi]
    have : -a / (1 - a) + (1 - a)⁻¹ * a = 0 := by
      have : (1 - a) ≠ 0 := by linarith
      field_simp; ring
    rw [updMap_self, hy, update_self, this]
    simp [toI]
  obtain ⟨l, hlP, hlQ⟩ := exists_glue hP hQ hPQ ((l₁.comp ψ₁).restrict P)
    ((l₂.comp ψ₂).restrict Q) (by
      intro y hp hq
      have hy : (y j : ℝ) = a := le_antisymm hp hq
      change l₁ (ψ₁ y) = l₂ (ψ₂ y)
      have hmem : update y j 0 ∈ X := ⟨j, Finset.mem_insert_self _ _, by simp⟩
      have hA' : (⟨update y j 0, hmem⟩ : X) ∈ A := by simp [A]
      rw [hψ₁a y hy, hψ₂a y hy, hl₂ ⟨_, hmem⟩, hg₂A ⟨_, hA'⟩]
      change _ = l₁ (update (update y j 0) j 1)
      rw [update_idem])
  refine ⟨l, fun y => ?_, ?_⟩
  · rcases hPQ y with hy | hy
    · rw [hlP ⟨y, hy⟩]
      change l₁ (ψ₁ y) = g y
      rw [hl₁ ⟨_, updMap_mem_lowerFaces y.2⟩]
      change g _ = g _
      congr 1
      exact Subtype.ext (left_comp_inv j ha0 ha1 hy)
    · rw [hlQ ⟨y, hy⟩]
      change l₂ (ψ₂ y) = g y
      have hyj : (y : Cube d) j ≠ 0 := fun h0 => by
        have : ((y : Cube d) j : ℝ) = 0 := by rw [h0]; rfl
        change a ≤ _ at hy
        linarith
      have hC' : ψ₂ y ∈ lowerFaces d (S.erase j) := by
        obtain ⟨i, hi, h0⟩ := y.2
        have hij : i ≠ j := by rintro rfl; exact hyj h0
        exact ⟨i, Finset.mem_erase.2 ⟨hij, hi⟩, by rw [updMap_ne hij, h0]⟩
      have hX : ψ₂ y ∈ X := by
        obtain ⟨i, hi, h0⟩ := hC'
        exact ⟨i, Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hi), h0⟩
      rw [hl₂ ⟨_, hX⟩, hg₂C ⟨⟨_, hX⟩, hC'⟩]
      change g _ = g _
      congr 1
      exact Subtype.ext (right_comp_inv j ha1 hy)
  · ext y
    change q (l y) = h y
    rcases hPQ y with hy | hy
    · rw [hlP ⟨y, hy⟩]
      change q (l₁ (ψ₁ y)) = h y
      rw [hql₁', left_comp_inv j ha0 ha1 hy]
    · rw [hlQ ⟨y, hy⟩]
      change q (l₂ (ψ₂ y)) = h y
      rw [hql₂', right_comp_inv j ha1 hy]

/-! ### Grids -/

section grid

variable {ι : Type*} (U : ι → Set B)

/-- Every box `∏_j [k_j / n_j, (k_j + 1) / n_j]` of the grid `n` is mapped by `h` into a member
of the family `U`. -/
def GridGood {d : ℕ} (n : Fin d → ℕ) (h : C(Cube d, B)) : Prop :=
  ∀ k : Fin d → ℕ, (∀ j, k j < n j) → ∃ i, ∀ y : Cube d,
    (∀ j, (k j : ℝ) ≤ n j * y j ∧ (n j : ℝ) * y j ≤ k j + 1) → h y ∈ U i

variable {U}

theorem GridGood.left {d : ℕ} {n : Fin d → ℕ} {h : C(Cube d, B)} (hg : GridGood U n h)
    (j : Fin d) {m : ℕ} (hm : n j = m + 1) :
    GridGood U (update n j m) (h.comp (updMap j 0 ((m : ℝ) / (m + 1)))) := by
  intro k hk
  have hk' : ∀ i, k i < n i := fun i => by
    by_cases hi : i = j
    · subst hi; have := hk i; rw [update_self] at this; omega
    · have := hk i; rwa [update_of_ne hi] at this
  obtain ⟨u, hu⟩ := hg k hk'
  refine ⟨u, fun y hy => hu _ fun i => ?_⟩
  by_cases hi : i = j
  · subst hi
    have hyi := hy i
    rw [update_self] at hyi
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) / (m + 1)) * y i ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hm1]
      nlinarith [(y i).2.2, (y i).2.1]
    rw [updMap_self_coe _ _ (by rw [zero_add]; exact mul_nonneg (by positivity) (y i).2.1) (by rw [zero_add]; exact e), hm]
    have : ((m + 1 : ℕ) : ℝ) * (0 + (m : ℝ) / (m + 1) * y i) = m * y i := by
      push_cast; rw [zero_add]; field_simp
    rw [this]; exact hyi
  · have hyi := hy i
    rw [update_of_ne hi] at hyi
    rw [updMap_ne hi]; exact hyi

theorem GridGood.right {d : ℕ} {n : Fin d → ℕ} {h : C(Cube d, B)} (hg : GridGood U n h)
    (j : Fin d) {m : ℕ} (hm : n j = m + 1) :
    GridGood U (update n j 1)
      (h.comp (updMap j ((m : ℝ) / (m + 1)) (1 - (m : ℝ) / (m + 1)))) := by
  intro k hk
  have hk' : ∀ i, update k j m i < n i := fun i => by
    by_cases hi : i = j
    · subst hi; rw [update_self]; omega
    · have := hk i; rw [update_of_ne hi] at this; rwa [update_of_ne hi]
  obtain ⟨u, hu⟩ := hg _ hk'
  refine ⟨u, fun y hy => hu _ fun i => ?_⟩
  by_cases hi : i = j
  · subst hi
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    have e : (m : ℝ) / (m + 1) + (1 - (m : ℝ) / (m + 1)) * y i = (m + y i) / (m + 1) := by
      field_simp; ring
    have y0 := (y i).2.1
    have y1 := (y i).2.2
    rw [updMap_self_coe _ _ (by rw [e]; positivity)
      (by rw [e, div_le_one hm1]; linarith), e, hm, update_self]
    have : ((m + 1 : ℕ) : ℝ) * ((m + y i) / (m + 1)) = m + y i := by
      push_cast; field_simp
    rw [this]
    constructor <;> linarith
  · have hyi := hy i
    rw [update_of_ne hi] at hyi
    rw [updMap_ne hi, update_of_ne hi]; exact hyi

theorem relSolvable_of_gridGood (hU : ∀ i, SerreOver q (U i)) :
    ∀ (N : ℕ) {d : ℕ} (n : Fin d → ℕ), ∑ j, n j = N → (∀ j, 1 ≤ n j) →
      ∀ h : C(Cube d, B), GridGood U n h → ∀ S : Finset (Fin d), S.Nonempty →
        RelSolvable q S h := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro d n hN hn1 h hg S hS
  classical
  by_cases hall : ∀ j, n j = 1
  · obtain ⟨u, hu⟩ := hg (fun _ => 0) fun j => by rw [hall j]; exact Nat.zero_lt_one
    have hr : Set.range h ⊆ U u := by
      rintro _ ⟨y, rfl⟩
      refine hu y fun j => ?_
      rw [hall j]
      simp only [Nat.cast_zero, Nat.cast_one, one_mul, zero_add]
      exact ⟨(y j).2.1, (y j).2.2⟩
    intro g hgh
    exact (hU u).lift_of_retraction (lowerFacesRetraction S hS)
      (fun y hy => lowerFacesRetraction_apply S hS hy) g h hr hgh
  · simp only [not_forall] at hall
    obtain ⟨j, hj⟩ := hall
    obtain ⟨m, hm⟩ : ∃ m, n j = m + 1 := ⟨n j - 1, by have := hn1 j; omega⟩
    have hm1 : 1 ≤ m := by have := hn1 j; omega
    have hsum : ∀ c, ∑ i, update n j c i + n j = ∑ i, n i + c := fun c => by
      rw [Finset.sum_update_of_mem (Finset.mem_univ j), ← Finset.add_sum_erase _ _
        (Finset.mem_univ j), Finset.sdiff_singleton_eq_erase]
      ring
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have ha0 : (0 : ℝ) < (m : ℝ) / (m + 1) := by positivity
    have ha1 : (m : ℝ) / (m + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
    refine relSolvable_split j ha0 ha1 h ?_ ?_
    · refine ih _ ?_ (update n j m) rfl (fun i => ?_) _ (hg.left j hm) S hS
      · have := hsum m; omega
      · by_cases hi : i = j
        · subst hi; rw [update_self]; exact hm1
        · rw [update_of_ne hi]; exact hn1 i
    · refine ih _ ?_ (update n j 1) rfl (fun i => ?_) _ (hg.right j hm) _
        (Finset.insert_nonempty _ _)
      · have := hsum 1; omega
      · by_cases hi : i = j
        · subst hi; rw [update_self]
        · rw [update_of_ne hi]; exact hn1 i

end grid

/-- (S3) Locality: a map that is Serre over each member of an open cover is Serre. -/
theorem isSerre_of_isOpenCover {ι : Type*} (U : ι → Set B) (hU : ∀ i, IsOpen (U i))
    (hcov : ∀ b, ∃ i, b ∈ U i) (h : ∀ i, SerreOver q (U i)) : IsSerre q := by
  intro m g H _ hH0
  let hb : C(Cube (m + 1), B) := ⟨fun y => H (Fin.tail y, y 0), by fun_prop⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set (Cube (m + 1))))
    (c := fun i => hb ⁻¹' U i) isCompact_univ (fun i => (hU i).preimage hb.continuous)
    (fun y _ => by obtain ⟨i, hi⟩ := hcov (hb y); exact mem_iUnion.2 ⟨i, hi⟩)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hgrid : GridGood U (fun _ => N + 1) hb := by
    intro k hk
    have hN1 : (0 : ℝ) < N + 1 := by positivity
    let x : Cube (m + 1) := fun j => toI (k j / (N + 1))
    obtain ⟨i, hi⟩ := hleb x (mem_univ _)
    refine ⟨i, fun y hy => hi ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro j
    have hkj : (k j : ℝ) + 1 ≤ N + 1 := by exact_mod_cast hk j
    have hx : (x j : ℝ) = k j / (N + 1) :=
      coe_toI (by positivity) (by rw [div_le_one hN1]; linarith)
    rw [Subtype.dist_eq, hx, Real.dist_eq, abs_lt]
    obtain ⟨h1, h2⟩ := hy j
    push_cast at h1 h2
    have e1 : (k j : ℝ) / (N + 1) ≤ y j := by rw [div_le_iff₀ hN1]; linarith
    have e2 : (y j : ℝ) ≤ (k j + 1) / (N + 1) := by rw [le_div_iff₀ hN1]; linarith
    have e3 : ((k j : ℝ) + 1) / (N + 1) = k j / (N + 1) + 1 / (N + 1) := by ring
    constructor <;> linarith
  have hsol := relSolvable_of_gridGood h _ (fun _ => N + 1) rfl (fun _ => by omega) hb hgrid
    {0} (Finset.singleton_nonempty _)
  let g' : C(lowerFaces (m + 1) {0}, E) :=
    g.comp ⟨fun y => Fin.tail (y : Cube (m + 1)), by fun_prop⟩
  obtain ⟨l, hl, hql⟩ := hsol g' fun a => by
    obtain ⟨y, i, hi, h0⟩ := a
    rw [Finset.mem_singleton] at hi
    subst hi
    change H (Fin.tail y, y 0) = q (g (Fin.tail y))
    rw [h0]; exact hH0 _
  refine ⟨⟨fun p => l (Fin.cons p.2 p.1), by fun_prop⟩, fun x => ?_, ?_⟩
  · change l (Fin.cons 0 x) = g x
    have hmem : (Fin.cons 0 x : Cube (m + 1)) ∈ lowerFaces (m + 1) {0} :=
      ⟨0, Finset.mem_singleton_self _, by simp⟩
    rw [hl ⟨_, hmem⟩]
    change g (Fin.tail (Fin.cons 0 x : Cube (m + 1))) = g x
    rw [Fin.tail_cons]
  · ext p
    have := congrArg (fun F : C(Cube (m + 1), B) => F (Fin.cons p.2 p.1)) hql
    change q (l (Fin.cons p.2 p.1)) = H p
    simp only [ContinuousMap.comp_apply] at this
    rw [this]
    change H (Fin.tail (Fin.cons p.2 p.1 : Cube (m + 1)), (Fin.cons p.2 p.1 : Cube (m + 1)) 0) = H p
    rw [Fin.tail_cons, Fin.cons_zero]

end StableAdams.GammaSpaceHomotopyTheory.Serre
