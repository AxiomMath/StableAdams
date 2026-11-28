module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Bijectivity on higher homotopy groups from lifting of point-concentrated simplices

Let `f : A ⟶ Y` be a monomorphism of Kan complexes and `a` a vertex of `A`. If every map
`Δ[m] ⟶ Y` all of whose vertices sit at `f a` factors through `f`, then `f` is bijective on
`π_{n+1}` at `a`: representatives and relations of `π_{n+1}` have all vertices at the base point.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.PiLift

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx

/-- All vertices of `g : Δ[m] ⟶ Y` sit at `y`. -/
def AllAt {Y : SSet.{u}} {m : ℕ} (g : (Δ[m] : SSet.{u}) ⟶ Y) (y : Y _⦋0⦌) : Prop :=
  ∀ v : (Δ[0] : SSet.{u}) ⟶ Δ[m], v ≫ g = SSet.const y

lemma allAt_pt {Y : SSet.{u}} {n : ℕ} {y : Y _⦋0⦌} (q : Y.PtSimplex (n + 1) y) : AllAt q.map y := by
  intro v
  have : (Δ[0] : SSet.{u}).HasDimensionLT (n + 1) := (Δ[0] : SSet.{u}).hasDimensionLT_of_le 1 (n + 1)
  exact q.comp_map_eq_const v

lemma allAt_const {Y : SSet.{u}} {m : ℕ} (y : Y _⦋0⦌) : AllAt (SSet.const y : (Δ[m] : SSet.{u}) ⟶ Y) y :=
  fun v => by rw [comp_const]

/-- Every vertex of `Δ[m+1]` lies on some face. -/
lemma vertex_factor {m : ℕ} (v : (Δ[0] : SSet.{u}) ⟶ Δ[m + 1]) :
    ∃ (j : Fin (m + 2)) (v' : (Δ[0] : SSet.{u}) ⟶ Δ[m]), v = v' ≫ stdSimplex.δ j := by
  let k : Fin (m + 2) := (stdSimplex.objEquiv (yonedaEquiv v)).toOrderHom 0
  let j : Fin (m + 2) := if k = 0 then 1 else 0
  have hkj : k ≠ j := by
    by_cases hk : k = 0
    · simp only [j, hk, ite_true]; exact fun h => absurd h (by simp)
    · simp only [j, hk, ite_false]; exact hk
  obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq hkj
  refine ⟨j, yonedaEquiv.symm (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋m⦌ k')), ?_⟩
  apply yonedaEquiv.injective
  apply stdSimplex.objEquiv.injective
  ext i : 3
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
  change k = _
  rw [← hk']
  rfl

lemma allAt_of_faces {Y : SSet.{u}} {m : ℕ} (g : (Δ[m + 1] : SSet.{u}) ⟶ Y) (y : Y _⦋0⦌)
    (h : ∀ j : Fin (m + 2), AllAt (stdSimplex.δ j ≫ g) y) : AllAt g y := by
  intro v
  obtain ⟨j, v', rfl⟩ := vertex_factor v
  rw [Category.assoc]
  exact h j v'

variable {A Y : SSet.{u}} (f : A ⟶ Y) [Mono f] (a : A _⦋0⦌)
  (hlift : ∀ (m : ℕ) (g : (Δ[m] : SSet.{u}) ⟶ Y), AllAt g (f.app _ a) → ∃ g', g' ≫ f = g)

include hlift in
/-- Lift of a pointed simplex. -/
lemma exists_liftPt {n : ℕ} (q : Y.PtSimplex (n + 1) (f.app _ a)) :
    ∃ p : A.PtSimplex (n + 1) a, push f rfl p = q := by
  obtain ⟨g', hg'⟩ := hlift _ q.map (allAt_pt q)
  refine ⟨⟨g', ?_⟩, ?_⟩
  · rw [← cancel_mono f, Category.assoc, hg', q.comm]
    have e : ∀ {X K : SSet.{u}} (x : X _⦋0⦌) (h : x ∈ (Subcomplex.ofSimplex x).obj (op ⦋0⦌)),
        (SSet.const ⟨x, h⟩ : K ⟶ (Subcomplex.ofSimplex x : SSet.{u})) ≫ (Subcomplex.ofSimplex x).ι =
          SSet.const x := fun _ _ => rfl
    rw [e]; erw [e, const_comp]
  · ext : 1
    exact hg'

include hlift in
/-- Lift of a relation. -/
lemma exists_liftRel {n : ℕ} {p p' : A.PtSimplex (n + 1) a} {i : Fin (n + 2)}
    (r : RelStruct (push f rfl p) (push f rfl p') i) : Nonempty (RelStruct p p' i) := by
  have hall : AllAt r.map (f.app _ a) := by
    apply allAt_of_faces
    intro j
    rcases lt_trichotomy j i.castSucc with hj | hj | hj
    · rw [r.δ_map_of_lt j hj]; exact allAt_const _
    · subst hj; rw [r.δ_castSucc_map]; exact allAt_pt _
    · rcases lt_or_eq_of_le (Fin.castSucc_lt_iff_succ_le.1 hj) with hj' | hj'
      · rw [r.δ_map_of_gt j hj']; exact allAt_const _
      · subst hj'; rw [r.δ_succ_map]; exact allAt_pt _
  obtain ⟨g', hg'⟩ := hlift _ r.map hall
  refine ⟨{ map := g', δ_castSucc_map := ?_, δ_succ_map := ?_, δ_map_of_lt := ?_, δ_map_of_gt := ?_ }⟩
  · rw [← cancel_mono f, Category.assoc, hg', r.δ_castSucc_map]; rfl
  · rw [← cancel_mono f, Category.assoc, hg', r.δ_succ_map]; rfl
  · intro j hj
    rw [← cancel_mono f, Category.assoc, hg', r.δ_map_of_lt j hj, const_comp]
  · intro j hj
    rw [← cancel_mono f, Category.assoc, hg', r.δ_map_of_gt j hj, const_comp]

include hlift in
/-- **Bijectivity on `π_{n+1}`.** -/
theorem mapπ_bijective [KanComplex A] [KanComplex Y] (n : ℕ) :
    Function.Bijective (mapπ f rfl : π A (n + 1) a → π Y (n + 1) (f.app _ a)) := by
  constructor
  · intro α β h
    obtain ⟨p, rfl⟩ := π.mk_surjective α
    obtain ⟨p', rfl⟩ := π.mk_surjective β
    rw [mapπ_mk, mapπ_mk, π.mk_eq_mk_iff] at h
    obtain ⟨r⟩ := h
    exact π.mk_eq_mk_iff.2 (exists_liftRel f a hlift r)
  · intro β
    obtain ⟨q, rfl⟩ := π.mk_surjective β
    obtain ⟨p, hp⟩ := exists_liftPt f a hlift q
    exact ⟨π.mk p, by rw [mapπ_mk, hp]⟩

end StableAdams.PLocalStableAdamsConjecture.PiLift
