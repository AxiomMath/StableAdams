module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.MayConstruction.MayMap
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.RigidSection.Subcategory
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid factorization of the fixed-grading May maps
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj

namespace StableAdams.AlgebraicPermutativeCategories

open StrictPermCat

namespace GradedPermCat

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T : Over B} {m n : ℕ}
  {I : Fin m → ℕ}

/-- The retained support `d_I(U) = {t ∈ d(U) : d⁻¹(t) ⊆ U ∪ I₀}` (nonzero parts). -/
def dI (I : Fin m → ℕ) (d : PtMap m n) (U : Finset (Fin m)) : Finset (Fin n) :=
  Finset.univ.filter fun t => (∃ u ∈ U, d u = some t) ∧ ∀ u, d u = some t → u ∈ U ∨ I u = 0

lemma exists_pos_outside {d : PtMap m n} {U : Finset (Fin m)} {t : Fin n} (ht : t ∉ dI I d U)
    (hpos : muI I (d.pre {t}) ≠ 0) : ∃ u, d u = some t ∧ u ∉ U ∧ 0 < I u := by
  obtain ⟨u, hu, hIu⟩ : ∃ u ∈ d.pre {t}, I u ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hpos (Finset.sum_eq_zero h)
  simp only [PtMap.mem_pre, Finset.mem_singleton, exists_eq_left] at hu
  simp only [dI, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_forall] at ht
  by_cases h1 : ∃ u ∈ U, d u = some t
  · obtain ⟨w, hw, hw'⟩ := ht h1
    simp only [not_or] at hw'
    exact ⟨w, hw, hw'.1, Nat.pos_of_ne_zero hw'.2⟩
  · refine ⟨u, hu, fun huU => h1 ⟨u, huU, hu⟩, Nat.pos_of_ne_zero hIu⟩

lemma tX_zero_right {i j : ℕ} (h : j = 0) (x : T ⟶ P.Xs s i) (z : T ⟶ P.Xs s j) :
    lift x z ≫ P.tX i j s = x ≫ eqToHom (congrArg (fun r => P.Xs s r) (by omega : i = i + j)) := by
  subst h; rw [P.tX_unit_right]; simp

lemma tX_zero_left {i j : ℕ} (h : i = 0) (x : T ⟶ P.Xs s i) (z : T ⟶ P.Xs s j) :
    lift x z ≫ P.tX i j s = z ≫ eqToHom (congrArg (fun r => P.Xs s r) (by omega : j = i + j)) := by
  subst h; rw [P.tX_unit_left]

lemma pt_cast {a b : ℕ} (h : a = b) :
    (toUnit T ≫ P.pt a s) ≫ eqToHom (congrArg (fun r => P.Xs s r) h) = toUnit T ≫ P.pt b s := by
  subst h; simp

/-- A positive-rank basepoint factor absorbs the ordered product. -/
lemma rkW_absorb (y : ∀ u, T ⟶ P.Xs s (I u)) {u : Fin m} (hu : 0 < I u) (hy : y u = toUnit T ≫ P.pt (I u) s)
    (L : List (Fin m)) (hL : u ∈ L) : rkW y L = toUnit T ≫ P.pt (lr I L) s := by
  induction L with
  | nil => exact absurd hL List.not_mem_nil
  | cons v L ih =>
    show lift (y v) (rkW y L) ≫ P.tX (I v) (lr I L) s = toUnit T ≫ P.pt (I v + lr I L) s
    by_cases hv : v = u
    · subst hv
      rw [hy]
      rcases Nat.eq_zero_or_pos (lr I L) with h0 | h0
      · rw [tX_zero_right h0, pt_cast (by omega : I v = I v + lr I L)]
      · exact P.collapse_left _ _ s hu h0 _
    · have huL : u ∈ L := (List.mem_cons.mp hL).resolve_left (Ne.symm hv)
      have hpos : 0 < lr I L := lt_of_lt_of_le hu (List.le_sum_of_mem (List.mem_map_of_mem huL))
      rw [ih huL]
      rcases Nat.eq_zero_or_pos (I v) with h0 | h0
      · rw [tX_zero_left h0, pt_cast (by omega : lr I L = I v + lr I L)]
      · exact P.collapse_right _ _ s h0 hpos _

lemma objPt_pt (hpt : P.BasepointFixed) (o : T ⟶ P.OI I s) (A : Finset (Fin m)) {u : Fin m} (hu : u ∈ A)
    (hI : 0 < I u) (hy : yOf o u = toUnit T ≫ P.pt (I u) s) : objPt o A = toUnit T ≫ P.pt (muI I A) s := by
  rw [objPt, rkW_absorb _ hI hy _ (mem_sl.mpr hu), hpt, pt_cast (lr_sl I A)]

lemma objPt_zero (o : T ⟶ P.OI I s) (A : Finset (Fin m)) (h : muI I A = 0) :
    objPt o A = toUnit T ≫ P.pt (muI I A) s :=
  (IsTerminal.ofIso (P.X_zero s) (eqToIso (congrArg (fun r => P.Xs s r) h.symm))).hom_ext _ _

lemma yOf_ins_not_mem {U : Finset (Fin m)} (o : T ⟶ P.OIS I s U) {u : Fin m} (hu : u ∉ U) :
    yOf (o ≫ P.ins I s U Finset.univ) u = toUnit T ≫ P.pt (I u) s := by
  show (o ≫ P.ins I s U Finset.univ) ≫ P.xc I s Finset.univ (idx (Finset.mem_univ u)) ≫ P.castX I s _ = _
  have h : sEnum Finset.univ (idx (Finset.mem_univ u)) ∉ U := by rw [sEnum_idx]; exact hu
  rw [Category.assoc, ← Category.assoc (P.ins I s U Finset.univ), ins_xc_not_mem _ _ _ _ _ _ h,
    Category.assoc, comp_toUnit_assoc', pt_castX]

variable (d : PtMap m n)

/-- The reindexed May object of a rigid point is rigid at the retained support. -/
noncomputable def rigidGamma (hpt : P.BasepointFixed) (U : Finset (Fin m)) (o : T ⟶ P.OIS I s U) :
    RigidOb P s T (imgGrading I d) (dI I d U) :=
  ⟨gammaFixedOb P s T I d ((fixedObEquiv P s T I).symm (o ≫ P.ins I s U Finset.univ)), fun t ht => by
    show ((fixedObEquiv P s T I).symm (o ≫ P.ins I s U Finset.univ)).1.a (d.pre {t}) = _
    rw [fixedOb_a]
    congr 1
    by_cases hz : muI I (d.pre {t}) = 0
    · exact objPt_zero _ _ hz
    · obtain ⟨u, hdu, huU, hIu⟩ := exists_pos_outside ht hz
      exact objPt_pt hpt _ _ (by simp [hdu]) hIu (yOf_ins_not_mem o huU)⟩

/-- `F_d` restricted to `O_{I,U}` factors
through `O_{J,d_I(U)}`. -/
theorem Fd_rigid (hpt : P.BasepointFixed) (U : Finset (Fin m)) :
    P.ins I s U Finset.univ ≫ Fd P s I d =
      (P.ins I s U Finset.univ ≫ Fd P s I d ≫ P.retr (imgGrading I d) s (Finset.subset_univ (dI I d U))) ≫
        P.ins (imgGrading I d) s (dI I d U) Finset.univ := by
  have h := rigid_point (dI I d U) (rigidGamma d hpt U (𝟙 (P.OIS I s U)))
  have e : fixedObEquiv P s _ _ (rigidGamma d hpt U (𝟙 (P.OIS I s U))).1 = P.ins I s U Finset.univ ≫ Fd P s I d := by
    show fixedObEquiv P s _ _ (gammaFixedOb P s _ I d ((fixedObEquiv P s _ I).symm (𝟙 _ ≫ _))) = _
    rw [fixedObEquiv_gamma, Category.id_comp]
  rw [e] at h
  rw [← Category.assoc (P.ins I s U Finset.univ) (Fd P s I d)]
  exact h.symm

end GradedPermCat

end StableAdams.AlgebraicPermutativeCategories
