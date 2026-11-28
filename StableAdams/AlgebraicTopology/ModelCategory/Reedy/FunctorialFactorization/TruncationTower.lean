


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Gluing towers of truncated diagrams

A sequence of functors `H n : R_{<n} → C` whose restrictions are strictly compatible glues to a
functor `R → C` restricting to each `H n`; compatible transformations from a full diagram glue
likewise. Every object and arrow of `R` lies in a finite truncation, so no colimit is involved.
-/

open CategoryTheory Limits HomotopicalAlgebra

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

lemma lt_mono {m N : ℕ} (h : m ≤ N) : lt r m ≤ lt r N := fun _ (hx : r.deg _ < m) =>
  (lt_of_lt_of_le hx h : r.deg _ < N)

variable {C : Type u'} [Category.{v'} C]

/-- A tower of strictly compatible truncated diagrams. -/
structure Tower where
  H : ∀ n, (lt r n).FullSubcategory ⥤ C
  compat : ∀ n, ObjectProperty.ιOfLE (lt_mono r (Nat.le_succ n)) ⋙ H (n + 1) = H n

namespace Tower

variable {r} (T : Tower (C := C) r)

lemma compat' {m N : ℕ} (h : m ≤ N) : ObjectProperty.ιOfLE (lt_mono r h) ⋙ T.H N = T.H m := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N hmN ih =>
    rw [← ih, ← T.compat N]
    rfl

lemma objEq {m N : ℕ} (h : m ≤ N) (x : R) (hx : r.deg x < m) :
    (T.H N).obj ⟨x, lt_of_lt_of_le hx h⟩ = (T.H m).obj ⟨x, hx⟩ :=
  Functor.congr_obj (T.compat' h) ⟨x, hx⟩

lemma mapEq {m N : ℕ} (h : m ≤ N) {x y : R} (hx : r.deg x < m) (hy : r.deg y < m) (f : x ⟶ y) :
    (T.H N).map (ObjectProperty.homMk f : (⟨x, lt_of_lt_of_le hx h⟩ : (lt r N).FullSubcategory) ⟶
      ⟨y, lt_of_lt_of_le hy h⟩) =
      eqToHom (T.objEq h x hx) ≫ (T.H m).map (ObjectProperty.homMk f) ≫ eqToHom (T.objEq h y hy).symm :=
  Functor.congr_hom (T.compat' h) (ObjectProperty.homMk f : (⟨x, hx⟩ : (lt r m).FullSubcategory) ⟶ ⟨y, hy⟩)

/-- The object of the glued diagram at `x`, read at any level `N > deg x`. -/
lemma objEq' {N : ℕ} (x : R) (hx : r.deg x < N) :
    (T.H N).obj ⟨x, hx⟩ = (T.H (r.deg x + 1)).obj ⟨x, Nat.lt_succ_self _⟩ := by
  rcases le_total N (r.deg x + 1) with h | h
  · exact (T.objEq h x hx).symm.trans (by rfl)
  · exact T.objEq h x (Nat.lt_succ_self _)

/-- The glued arrow, computed at a level `N` containing both endpoints. -/
noncomputable def mapAt (N : ℕ) {x y : R} (hx : r.deg x < N) (hy : r.deg y < N) (f : x ⟶ y) :
    (T.H (r.deg x + 1)).obj ⟨x, Nat.lt_succ_self _⟩ ⟶ (T.H (r.deg y + 1)).obj ⟨y, Nat.lt_succ_self _⟩ :=
  eqToHom (T.objEq' x hx).symm ≫ (T.H N).map (ObjectProperty.homMk f) ≫ eqToHom (T.objEq' y hy)

lemma mapAt_eq {N N' : ℕ} {x y : R} (hx : r.deg x < N) (hy : r.deg y < N) (hx' : r.deg x < N')
    (hy' : r.deg y < N') (f : x ⟶ y) : T.mapAt N hx hy f = T.mapAt N' hx' hy' f := by
  wlog h : N ≤ N' generalizing N N'
  · exact (this hx' hy' hx hy (le_of_not_ge h)).symm
  unfold mapAt
  rw [T.mapEq h hx hy f]
  simp

/-- **The glued diagram.** -/
noncomputable def glue : R ⥤ C where
  obj x := (T.H (r.deg x + 1)).obj ⟨x, Nat.lt_succ_self _⟩
  map {x y} f := T.mapAt (max (r.deg x + 1) (r.deg y + 1))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
    (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)) f
  map_id x := by
    rw [T.mapAt_eq _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _), mapAt]
    erw [CategoryTheory.Functor.map_id]
    simp
  map_comp {x y z} f g := by
    let N := max (r.deg x + 1) (max (r.deg y + 1) (r.deg z + 1))
    have hx : r.deg x < N := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hy : r.deg y < N := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_left _ _).trans (le_max_right _ _))
    have hz : r.deg z < N := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [T.mapAt_eq _ _ hx hz, T.mapAt_eq _ _ hx hy, T.mapAt_eq _ _ hy hz]
    simp only [mapAt, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← (T.H N).map_comp_assoc]
    rfl

lemma glue_map (N : ℕ) {x y : R} (hx : r.deg x < N) (hy : r.deg y < N) (f : x ⟶ y) :
    T.glue.map f = T.mapAt N hx hy f := T.mapAt_eq _ _ _ _ f

/-- **The glued diagram restricts to every stage.** -/
theorem glue_restrict (n : ℕ) : (lt r n).ι ⋙ T.glue = T.H n := by
  refine CategoryTheory.Functor.ext (fun x => (T.objEq' x.obj x.property).symm) fun x y f => ?_
  change T.glue.map f.hom = _
  rw [T.glue_map n x.property y.property, mapAt]
  rfl

end Tower

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
