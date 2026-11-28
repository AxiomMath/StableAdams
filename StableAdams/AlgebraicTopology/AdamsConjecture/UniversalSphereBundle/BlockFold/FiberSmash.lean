module

public import StableAdams.Topology.Compactification.OnePoint.FiniteSmash
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fibre smash of the actual rigid bundle

For a block `A` of the actual rigid model with fibre `FibX n I A = ∏_t V_t` (`V_t = 𝕊^{i_t}` for `t ∈ A`, the
basepoint otherwise; `𝕊^0 = *`) and its positive-rank coordinates `PosIdx I A = {t ∈ A | i_t > 0}`:

* `sphToCS`, `csToSph`: the positive-rank sphere `𝕊^i` *is* `CS (Fin i) = (ℂ^i)⁺` (basepoint `∞`);
* **`fibreSmash`**: `∏_t V_t → (∏_{t ∈ PosIdx} ℂ^{i_t})⁺`, the smash of the positive-rank coordinates; it is continuous
  (`continuous_fibreSmash`), sends exactly the fat wedge (some positive-rank coordinate in `A` at the basepoint) to
  `∞` (`fibreSmash_eq_infty_iff`), identifies exactly the fat-wedge points and nothing else (**`fibreSmash_eq_iff`**:
  zero-rank and outside coordinates are points), and is surjective (`fibreSmash_surjective`)
  whenever `A` has a positive-rank index;
* `sigmaHomeo`, **`smashSphereHomeo`**: `(∏_t ℂ^{r_t})⁺ ≃ₜ CS (Fin N)`, `N = #(Σ t, Fin r_t)`,
  preserving `∞` (`smashSphereHomeo_infty`).
-/

open Topology OnePoint StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### Positive-rank spheres are one-point compactifications -/

/-- `𝕊^i = (ℂ^i)⁺` for `i > 0`. -/
def sphToCS : ∀ {i : ℕ}, 0 < i → SphT i → CS (Fin i) := fun {i} h x =>
  match i, h, x with
  | _ + 1, _, x => x

/-- The inverse identification. -/
def csToSph : ∀ {i : ℕ}, 0 < i → CS (Fin i) → SphT i := fun {i} h y =>
  match i, h, y with
  | _ + 1, _, y => y

theorem sphToCS_csToSph {i : ℕ} (h : 0 < i) (y : CS (Fin i)) : sphToCS h (csToSph h y) = y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rfl

theorem csToSph_sphToCS {i : ℕ} (h : 0 < i) (x : SphT i) : csToSph h (sphToCS h x) = x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rfl

theorem continuous_sphToCS {i : ℕ} (h : 0 < i) : Continuous (sphToCS h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact continuous_id

theorem sphToCS_injective {i : ℕ} (h : 0 < i) : Function.Injective (sphToCS h) := fun x y hxy => by
  rw [← csToSph_sphToCS h x, hxy, csToSph_sphToCS]

theorem sphToCS_eq_infty_iff {i : ℕ} (h : 0 < i) (x : SphT i) : sphToCS h x = ∞ ↔ x = sphBase i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rfl

theorem subsingleton_sphT_zero {i : ℕ} (h : i = 0) : Subsingleton (SphT i) := by
  subst h; exact inferInstanceAs (Subsingleton PUnit)

/-! ### The fibre smash -/

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- The positive-rank coordinates of the block. -/
abbrev PosIdx : Type := {t : Fin n // t ∈ A ∧ 0 < I t}

/-- **The fibre smash** `∏_t V_t → (∏_{t ∈ PosIdx} ℂ^{i_t})⁺`. -/
def fibreSmash (x : FibX n I A) : OnePoint (∀ t : PosIdx I A, Fin (I t.1) → ℂ) :=
  ptSmash (X := fun t : PosIdx I A => Fin (I t.1) → ℂ) fun t => sphToCS t.2.2 (x t.1).1

theorem continuous_fibreSmash : Continuous (fibreSmash I A) :=
  continuous_ptSmash.comp (continuous_pi fun t =>
    (continuous_sphToCS t.2.2).comp (continuous_subtype_val.comp (continuous_apply t.1)))

/-- **The fibre smash sends exactly the fat wedge to the basepoint.** -/
theorem fibreSmash_eq_infty_iff (x : FibX n I A) :
    fibreSmash I A x = ∞ ↔ ∃ t ∈ A, 0 < I t ∧ (x t).1 = sphBase (I t) := by
  rw [fibreSmash, ptSmash_eq_infty_iff]
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨t.1, t.2.1, t.2.2, (sphToCS_eq_infty_iff t.2.2 _).1 ht⟩
  · rintro ⟨t, hA, hp, hb⟩
    exact ⟨⟨t, hA, hp⟩, (sphToCS_eq_infty_iff hp _).2 hb⟩

theorem fibX_ext {x y : FibX n I A} (h : ∀ t ∈ A, 0 < I t → (x t).1 = (y t).1) : x = y := by
  funext t
  apply Subtype.ext
  by_cases hA : t ∈ A
  · by_cases hp : 0 < I t
    · exact h t hA hp
    · have := subsingleton_sphT_zero (Nat.eq_zero_of_not_pos hp)
      exact Subsingleton.elim _ _
  · exact (val_eq_base_of_not_mem I hA _).trans (val_eq_base_of_not_mem I hA _).symm

/-- **The fibre smash identifies exactly the fat wedge.** -/
theorem fibreSmash_eq_iff (x y : FibX n I A) :
    fibreSmash I A x = fibreSmash I A y ↔
      x = y ∨ ((∃ t ∈ A, 0 < I t ∧ (x t).1 = sphBase (I t)) ∧ ∃ t ∈ A, 0 < I t ∧ (y t).1 = sphBase (I t)) := by
  rw [← fibreSmash_eq_infty_iff, ← fibreSmash_eq_infty_iff]
  constructor
  · intro hxy
    rw [fibreSmash, fibreSmash, ptSmash_eq_iff] at hxy
    rcases hxy with h | ⟨hx, hy⟩
    · refine Or.inl (fibX_ext I A fun t hA hp => ?_)
      exact sphToCS_injective hp (congrFun h ⟨t, hA, hp⟩)
    · exact Or.inr ⟨ptSmash_of_infty hx, ptSmash_of_infty hy⟩
  · rintro (rfl | ⟨hx, hy⟩)
    · rfl
    · rw [hx, hy]

/-- The fibre point with prescribed positive-rank coordinates. -/
def fibOfCS (p : ∀ t : PosIdx I A, CS (Fin (I t.1))) : FibX n I A := fun t =>
  ⟨if h : t ∈ A ∧ 0 < I t then csToSph h.2 (p ⟨t, h⟩) else sphBase (I t), by
    split_ifs with h
    · rw [decide_eq_true h.1]; exact Set.mem_univ _
    · exact sphBase_mem _ _⟩

theorem fibOfCS_pos (p : ∀ t : PosIdx I A, CS (Fin (I t.1))) {t : Fin n} (h : t ∈ A ∧ 0 < I t) :
    (fibOfCS I A p t).1 = csToSph h.2 (p ⟨t, h⟩) :=
  dite_eq_left_of_eq_true (eq_true h)

theorem fibreSmash_surjective [Nonempty (PosIdx I A)] : Function.Surjective (fibreSmash I A) := by
  intro z
  obtain ⟨p, rfl⟩ := ptSmash_surjective (X := fun t : PosIdx I A => Fin (I t.1) → ℂ) z
  refine ⟨fibOfCS I A p, ?_⟩
  unfold fibreSmash
  congr 1
  funext t
  have h : t.1 ∈ A ∧ 0 < I t.1 := t.2
  change sphToCS t.2.2 (fibOfCS I A p t.1).1 = p t
  rw [fibOfCS_pos I A p h]
  exact sphToCS_csToSph _ _

instance compactSpace_sphT : ∀ i, CompactSpace (SphT i) := fun i =>
  match i with
  | 0 => inferInstanceAs (CompactSpace PUnit)
  | _ + 1 => inferInstanceAs (CompactSpace (CS (Fin _)))

instance compactSpace_rigidFactor (S : Finset (Fin n)) (t : Fin n) : CompactSpace ((rigidFam n I S).X t) := by
  change CompactSpace (sphSet (I t) (decide (t ∈ S)))
  rw [← isCompact_iff_compactSpace]
  by_cases h : t ∈ S
  · rw [decide_eq_true h]; exact isCompact_univ.of_isClosed_subset isClosed_univ (by simp [sphSet])
  · rw [decide_eq_false h]; simp only [sphSet, Bool.false_eq_true, ↓reduceIte]; exact isCompact_singleton

/-! ### `(∏_t ℂ^{r_t})⁺ ≅ CS (Fin (∑_t r_t))` -/

section Sigma

variable {ι : Type} [Fintype ι] (r : ι → ℕ)

/-- `∏_t ℂ^{r_t} ≃ₜ ℂ^{Σ_t r_t}` (currying, then an enumeration of `Σ t, Fin r_t`). -/
def sigmaHomeo : (∀ t, Fin (r t) → ℂ) ≃ₜ (Fin (Fintype.card (Σ t, Fin (r t))) → ℂ) :=
  (({ toEquiv := (Equiv.piCurry fun (t : ι) (_ : Fin (r t)) => ℂ).symm
      continuous_toFun := continuous_pi fun x => (continuous_apply x.2).comp (continuous_apply x.1)
      continuous_invFun := continuous_pi fun t => continuous_pi fun i =>
        continuous_apply (⟨t, i⟩ : Σ t, Fin (r t)) } :
      (∀ t, Fin (r t) → ℂ) ≃ₜ ((Σ t, Fin (r t)) → ℂ))).trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℂ) (Fintype.equivFin (Σ t, Fin (r t))))

/-- **The smash sphere**: `(∏_t ℂ^{r_t})⁺ ≃ₜ CS (Fin N)`, `N = ∑_t r_t`. -/
def smashSphereHomeo : OnePoint (∀ t, Fin (r t) → ℂ) ≃ₜ CS (Fin (Fintype.card (Σ t, Fin (r t)))) :=
  (sigmaHomeo r).onePointCongr

theorem smashSphereHomeo_infty : smashSphereHomeo r ∞ = ∞ := rfl

end Sigma

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
