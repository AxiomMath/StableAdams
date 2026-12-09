module

public import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.GrassmannianPath
public import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPower
public import StableAdams.AlgebraicTopology.KTheory.LineBundle.IsLine
public import StableAdams.AlgebraicTopology.KTheory.VectorBundle.ClopenSplitting
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.CartanFormula
import StableAdams.AlgebraicTopology.KTheory.ComplexProjectiveSpace.HopfClass.Basic
import StableAdams.AlgebraicTopology.KTheory.LambdaRing.ExteriorPowerOne
import StableAdams.AlgebraicTopology.KTheory.VectorBundle.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The determinant line `λ^top` and its Whitney multiplicativity

* `eq_of_pieces`: a class is determined by its restrictions along compact families on which a chosen classifying
  map has constant rank (the partition is taken from an arbitrary auxiliary map);
* `detMS : C(MS, MS)`, `⟨n, P⟩ ↦ ⟨1, λⁿ P⟩`, and **`detS : VectS X → VectS X`**, the determinant line of a class of
  locally constant rank (zero rank included: `detS 0 = 1`); `detS_pull`, `isLine_detS`, `detS_eq_lamS`;
* **`detS_add`**: `det (u + v) = det u · det v` for all classes (Cartan law `lamS_add` on the pieces of constant ranks);
* `detS_line`: `det L = L` for a line class; `detS_hopf`.
-/

noncomputable section

open StableAdams.ConnectiveComplexKTheory.KGeom

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams

/-- **A class is determined on the constant-rank pieces of an auxiliary map.** -/
theorem eq_of_pieces (s : Finset ℕ) : ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (g : C(Y, MS))
    (v v' : VectS Y), (∀ y, (g y).1 ∈ s) →
    (∀ (n : ℕ) (W : Type) [TopologicalSpace W] [CompactSpace W] (φ : C(W, Y)), (∀ w, (g (φ w)).1 = n) →
      vpull φ v = vpull φ v') → v = v' := by
  induction s using Finset.induction_on with
  | empty =>
    intro Y _ _ g v v' hg _
    have : IsEmpty Y := ⟨fun y => by simpa using hg y⟩
    have := subsingleton_vectS (X := Y)
    exact Subsingleton.elim _ _
  | insert n s hn ih =>
    intro Y _ _ g v v' hg hpieces
    let U : Set Y := rankLocus g n
    have hU := isClopen_rankLocus g n
    have := compact_clopen_left U hU
    have := compact_clopen_left Uᶜ hU.compl
    refine eq_of_pull_eq U hU (hpieces n U (inclS U) fun z => z.2) ?_
    refine ih (g.comp (inclS Uᶜ)) _ _ (fun z => ?_) ?_
    · have h1 := hg z.1
      rw [Finset.mem_insert] at h1
      exact h1.resolve_left z.2
    · intro m W _ _ φ hφ
      have e1 := hpieces m W ((inclS Uᶜ).comp φ) hφ
      rw [vpull_comp, vpull_comp] at e1
      exact e1

theorem finite_ranks {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (g : C(Y, MS)) :
    ∃ s : Finset ℕ, ∀ y, (g y).1 ∈ s := by
  have hfin : (Set.range fun y => (g y).1).Finite := (isCompact_range (continuous_rankMS g)).finite_of_discrete
  exact ⟨hfin.toFinset, fun y => by rw [Set.Finite.mem_toFinset]; exact ⟨y, rfl⟩⟩

/-! ### The determinant -/

/-- The determinant on the classifying space of all ranks. -/
def detMS : C(MS, MS) :=
  ⟨Sigma.map (fun n => n.choose n) fun n => lamG n n, continuous_sigma_map.2 fun n => (lamG n n).continuous⟩

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- **The determinant line of a class of locally constant rank.** -/
def detS : VectS X → VectS X :=
  Quotient.map (fun f : C(X, MS) => detMS.comp f) fun _ _ h => (ContinuousMap.Homotopic.refl _).comp h

theorem detS_mk (f : C(X, MS)) : detS (⟦f⟧ : VectS X) = ⟦detMS.comp f⟧ := rfl

theorem detS_pull {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (φ : C(Y, X)) (v : VectS X) :
    detS (vpull φ v) = vpull φ (detS v) := by
  induction v using Quotient.inductionOn with | h f => ?_
  rfl

theorem isLine_detS (v : VectS X) : IsLine (detS v) := fun x => by
  induction v using Quotient.inductionOn with | h f => ?_
  exact Nat.choose_self _

theorem detMS_eq {k : ℕ} : ∀ u : MS, u.1 = k → detMS u = lamMS k u := by
  rintro ⟨n, P⟩ rfl; rfl

/-- On classes of constant rank `k` the determinant is `λᵏ`. -/
theorem detS_eq_lamS {k : ℕ} (v : VectS X) (hv : ∀ x, rankS v x = k) : detS v = lamS k v := by
  induction v using Quotient.inductionOn with | h f => ?_
  exact congrArg (Quotient.mk _) (ContinuousMap.ext fun x => detMS_eq (f x) (hv x))

theorem detS_zero : detS (0 : VectS X) = 1 := by
  rw [detS_eq_lamS (k := 0) 0 fun x => by rw [map_zero]; rfl, lamS_zero]; rfl

theorem vpull_mul {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (φ : C(Y, X)) (u v : VectS X) :
    vpull φ (u * v) = vpull φ u * vpull φ v := by
  induction u using Quotient.inductionOn with | h f => ?_
  induction v using Quotient.inductionOn with | h g => ?_
  rfl

/-- The constant-rank case. -/
theorem detS_add_const {n m : ℕ} (u v : VectS X) (hu : ∀ x, rankS u x = n) (hv : ∀ x, rankS v x = m) :
    detS (u + v) = detS u * detS v := by
  rw [detS_eq_lamS (k := n + m) (u + v) fun x => by rw [map_add, Pi.add_apply, hu, hv],
    detS_eq_lamS u hu, detS_eq_lamS v hv, lamS_add]
  rw [Finset.sum_eq_single n]
  · rw [show n + m - n = m by omega]
  · intro i _ hi
    rcases Nat.lt_or_gt_of_ne hi with h | h
    · rw [lamS_eq_zero (n + m - i) v fun x => by rw [hv]; omega, mul_zero]
    · rw [lamS_eq_zero i u fun x => by rw [hu]; omega, zero_mul]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **Whitney multiplicativity of the determinant**: `det (u + v) = det u · det v`. -/
theorem detS_add (u v : VectS X) : detS (u + v) = detS u * detS v := by
  induction u using Quotient.inductionOn with | h a => ?_
  induction v using Quotient.inductionOn with | h b => ?_
  obtain ⟨s, hs⟩ := finite_ranks a
  refine eq_of_pieces s a _ _ hs fun n W _ _ φ hφ => ?_
  obtain ⟨t, ht⟩ := finite_ranks (b.comp φ)
  refine eq_of_pieces t (b.comp φ) _ _ ht fun m W' _ _ ψ hψ => ?_
  rw [← vpull_comp, ← vpull_comp, ← detS_pull, map_add, vpull_mul, ← detS_pull, ← detS_pull]
  refine detS_add_const (n := n) (m := m) _ _ (fun w => ?_) (fun w => ?_)
  · rw [rankS_pull]; exact hφ (ψ w)
  · rw [rankS_pull]; exact hψ w

/-- The determinant of a line class is itself. -/
theorem detS_line {L : VectS X} (hL : IsLine L) : detS L = L := by
  rw [detS_eq_lamS L hL, lamS_one]

theorem detS_hopf : detS (⟦Hopf.hopfLine⟧ : VectS (Grass 1 2)) = ⟦Hopf.hopfLine⟧ := detS_line Hopf.isLine_hopf

end StableAdams.ArithmeticFractureSquare.ClassicalAdams
