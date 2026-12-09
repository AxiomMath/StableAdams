module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Full simplicial subsets on a set of vertices

For a predicate `P` on the vertices of `E`, the full simplicial subset `full P ⊆ E` consists of the
simplices all of whose vertices satisfy `P`. A map out of a standard simplex lands in `full P` as soon
as all its vertices do; in particular a filler of a horn or boundary (of dimension at least two,
resp. one) with values in `full P` lands in `full P` again, since such horns and boundaries contain
every vertex. Hence the restriction of an inner fibration to `full P` is an inner fibration.
-/

universe u

open CategoryTheory Opposite Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace TermFam

open SSet

variable {E : SSet.{u}} (P : E _⦋0⦌ → Prop)

/-- **The full simplicial subset on the vertices satisfying `P`.** -/
def full : E.Subcomplex where
  obj U := {s | ∀ v : ⦋0⦌ ⟶ U.unop, P (E.map v.op s)}
  map {U V} θ s hs v := by
    have := hs (v ≫ θ.unop)
    rwa [op_comp, Functor.map_comp_apply] at this

variable {P}

lemma mem_full_zero_iff (s : E _⦋0⦌) : s ∈ (full P).obj (op ⦋0⦌) ↔ P s := by
  constructor
  · intro h
    have := h (𝟙 _)
    rwa [op_id, Functor.map_id_apply] at this
  · intro h v
    have : v = 𝟙 _ := by ext i : 3; exact Subsingleton.elim (α := Fin 1) _ _
    rw [this, op_id, Functor.map_id_apply]
    exact h

/-- A map from a standard simplex all of whose vertices satisfy `P` lands in `full P`. -/
lemma range_le_full {n : ℕ} (l : (Δ[n] : SSet.{u}) ⟶ E)
    (hl : ∀ x : (Δ[n] : SSet.{u}) _⦋0⦌, P (l.app _ x)) : Subcomplex.range l ≤ full P := by
  rintro U _ ⟨x, rfl⟩ v
  rw [← NatTrans.naturality_apply l v.op x]
  exact hl _

/-- **Fillers of problems containing every vertex stay in `full P`.** -/
lemma full_lift {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex) (hA : ∀ x : (Δ[n] : SSet.{u}) _⦋0⦌, x ∈ A.obj _)
    (a : (A : SSet.{u}) ⟶ (full P : SSet.{u})) (l : (Δ[n] : SSet.{u}) ⟶ E) (hl : A.ι ≫ l = a ≫ (full P).ι) :
    ∃ l' : (Δ[n] : SSet.{u}) ⟶ (full P : SSet.{u}), A.ι ≫ l' = a ∧ l' ≫ (full P).ι = l := by
  have hr : Subcomplex.range l ≤ full P := range_le_full l fun x => by
    have h := congrArg (fun F => F.app (op ⦋0⦌) ⟨x, hA x⟩) hl
    change l.app _ x = (a.app _ ⟨x, hA x⟩).1 at h
    rw [h]
    exact (mem_full_zero_iff _).1 (a.app _ ⟨x, hA x⟩).2
  refine ⟨Subcomplex.lift l hr, ?_, Subcomplex.lift_ι _ _⟩
  rw [← cancel_mono (full P).ι, Category.assoc, Subcomplex.lift_ι, hl]

lemma vertex_mem_horn {n : ℕ} (i : Fin (n + 3)) (x : (Δ[n + 2] : SSet.{u}) _⦋0⦌) :
    x ∈ (horn.{u} (n + 2) i).obj _ := by
  rw [mem_horn_iff_notMem_range]
  have key : ∃ j : Fin (n + 3), j ≠ i ∧ j ≠ x 0 := by
    by_contra hcon
    push Not at hcon
    have hv : ∀ j : Fin (n + 3), j.val ≠ i.val → j.val = (x 0).val := fun j hj =>
      congrArg Fin.val (hcon j (fun e => hj (congrArg Fin.val e)))
    have a0 := hv ⟨0, by omega⟩
    have a1 := hv ⟨1, by omega⟩
    have a2 := hv ⟨2, by omega⟩
    simp only at a0 a1 a2
    omega
  obtain ⟨j, hj, hjx⟩ := key
  refine ⟨j, hj, ?_⟩
  rintro ⟨t, ht⟩
  obtain rfl : t = 0 := Fin.fin_one_eq_zero t
  exact hjx ht.symm

/-- **The restriction of an inner fibration to a full simplicial subset is inner.** -/
theorem full_innerFibration {S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] (P : E _⦋0⦌ → Prop) :
    InnerFibration ((full P).ι ≫ p) := by
  constructor
  intro A B j hj
  obtain @⟨n, i, h0, hn⟩ := hj
  constructor
  intro a b sq
  have : HasLiftingProperty Λ[n + 2, i].ι p := (mem_innerFibrations p) _ ⟨i, h0, hn⟩
  have sq' : CommSq (a ≫ (full P).ι) Λ[n + 2, i].ι p b := ⟨by rw [Category.assoc, sq.w]⟩
  obtain ⟨l', h₁, h₂⟩ := full_lift (P := P) _ (vertex_mem_horn i) a sq'.lift sq'.fac_left
  exact ⟨⟨{ l := l', fac_left := h₁, fac_right := by rw [← Category.assoc, h₂, sq'.fac_right] }⟩⟩

end TermFam

end StableAdams.SectionedFibrationClassification
