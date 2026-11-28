module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.IdentityInsertion.PaddedWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.SignedWord.HammockDiagram
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.WordSplitting.ColumnInsertion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Marked natural transformations between word-map functors

Used for the padding
homotopies. For word maps `α β : a ⟶ b` with `α ≤ β` pointwise, differing only at negative
positions, every vertex `k` of `b` has a backward path in the shape of `a` from `vmap α k` to
`vmap β k`; lifting these paths gives a natural transformation
`wmNat α β : wordMap α ⟶ wordMap β` of functors `Z_a(x, y) ⥤ Z_b(x, y)` with marked components
(the shape is thin, so every square commutes).

* `etaL w : wordMap (B (ins w)) ⟶ wordMap (hyb w)` (component the first column at the extra left
  vertex) and `etaR w : wordMap (ins (B w)) ⟶ wordMap (hyb w)` (the last column at the extra
  right vertex).
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord

variable {C : Type u} [Category.{v} C] {W : MorphismProperty C} [W.IsMultiplicative]

section WmNat

variable {a b : SWordCat} (α β : a ⟶ b) (hle : ∀ j, α.f j ≤ β.f j)
  (hneg : ∀ j, α.f j ≠ β.f j → a.s j = false)

include hle hneg in
lemma rel_vmap_le (k : Fin (b.n + 1)) : Rel a (vmap α k).val (vmap β k).val := by
  refine Or.inr ⟨?_, fun p h1 h2 => ?_⟩
  · by_contra hc
    have := (lt_vmap_iff β k ⟨(vmap α k).val, by have := (vmap β k).isLt; omega⟩).1 (by
      simp only; omega)
    have h2 := (lt_vmap_iff α k ⟨(vmap α k).val, by have := (vmap β k).isLt; omega⟩)
    have : ¬ ((vmap α k).val < (vmap α k).val) := lt_irrefl _
    exact this (h2.2 (lt_of_le_of_lt (hle _) (by assumption)))
  · have ha := (lt_vmap_iff α k p).1 h2
    have hb : ¬ (β.f p).val < k.val := fun h => absurd ((lt_vmap_iff β k p).2 h) (by omega)
    exact hneg p (fun e => hb (e ▸ ha))

/-- The backward path at a vertex. -/
noncomputable def wPath (k : Fin (b.n + 1)) :
    Quiver.Path (toV (vmap α k) : Vtx a) (toV (vmap β k)) :=
  Classical.choice ((nonempty_path_iff a _ _).2 (rel_vmap_le α β hle hneg k))

include hle in
lemma vmap_le (k : Fin (b.n + 1)) : (vmap β k).val ≤ (vmap α k).val := by
  by_contra hc
  have h1 := (lt_vmap_iff β k ⟨(vmap α k).val, by have := (vmap β k).isLt; omega⟩).1 (by
    simp only; omega)
  have h2 := (lt_vmap_iff α k ⟨(vmap α k).val, by have := (vmap β k).isLt; omega⟩).2
    (lt_of_le_of_lt (hle _) h1)
  exact lt_irrefl _ h2

/-- A path in a thin shape between equal vertices lifts to an `eqToHom`. -/
lemma lift_eq_eqToHom {w : SWord} (G : Vtx w ⥤q C) {i j : Vtx w} (P : Quiver.Path i j)
    (h : i = j) : (Paths.lift G).map P = eqToHom (congrArg G.obj h) := by
  subst h
  rw [show P = Quiver.Path.nil from path_subsingleton w _ _, Paths.lift_nil]; rfl

variable {x y : C}

/-- **The marked transformation `wordMap α ⟶ wordMap β`.** -/
noncomputable def wmNat : wordMap W α x y ⟶ wordMap W β x y where
  app X :=
    { v := fun k => (Paths.lift X.G).map (wPath α β hle hneg k)
      mem := fun k => lift_mem_of_bwd W X.G X.bwd _ (vmap_le α β hle k)
      nat := fun {i j} e => by
        rw [FixedWordRoofCompression.HD.wm_map, FixedWordRoofCompression.HD.wm_map]
        exact (Functor.map_comp (Paths.lift X.G) (X := toV (vmap α i)) (Y := toV (vmap α j))
          (Z := toV (vmap β j)) (fiberPath α e) (wPath α β hle hneg j)).symm.trans
          ((congrArg (Paths.lift X.G).map (path_subsingleton a _ _)).trans
          (Functor.map_comp (Paths.lift X.G) (X := toV (vmap α i)) (Y := toV (vmap β i))
          (Z := toV (vmap β j)) (wPath α β hle hneg i) (fiberPath β e)))
      src := lift_eq_eqToHom X.G _ ((vmap_zero α).trans (vmap_zero β).symm)
      tgt := lift_eq_eqToHom X.G _ ((vmap_last α).trans (vmap_last β).symm) }
  naturality X Y f := hom_ext fun k => by
    rw [comp_v, comp_v]
    exact (HamHom.nat_path (f : HamHom X Y) (wPath α β hle hneg k)).symm

@[simp] lemma wmNat_app_v (X : Ham W a x y) (k : Vtx b) :
    ((wmNat α β hle hneg).app X : HamHom _ _).v k =
      (Paths.lift X.G).map (wPath α β hle hneg k) := rfl

end WmNat

/-! ### The two padding transformations -/

lemma etaL_le (w : SWordCat) (j : Fin (Bw w).n) : (Bm (ins w)).f j ≤ (hyb w).f j := by
  change bv (ins w).f j.val ≤ ((hyb w).f j).val
  rw [hyb_f]; have := j.isLt; change j.val < w.n + 2 at this
  have hB : (Bw w).n = w.n + 2 := rfl
  unfold bv
  split_ifs with h1 h2 h3 h4 h5 <;> (try simp only [ins]) <;> omega

lemma etaL_neg (w : SWordCat) (j : Fin (Bw w).n) (h : (Bm (ins w)).f j ≠ (hyb w).f j) :
    (Bw w).s j = false := by
  apply Bw_s_end
  rintro ⟨h1, h2⟩
  apply h; apply Fin.ext
  change bv (ins w).f j.val = ((hyb w).f j).val
  rw [hyb_f, bv_mid _ _ ⟨h1, h2⟩, ite_eq_left h2]; simp [ins]; omega

lemma etaR_le (w : SWordCat) (j : Fin (Bw w).n) : (ins (Bw w)).f j ≤ (hyb w).f j := by
  change j.val + 1 ≤ ((hyb w).f j).val
  rw [hyb_f]; have := j.isLt; change j.val < w.n + 2 at this
  split_ifs <;> omega

lemma etaR_neg (w : SWordCat) (j : Fin (Bw w).n) (h : (ins (Bw w)).f j ≠ (hyb w).f j) :
    (Bw w).s j = false := by
  apply Bw_s_end
  rintro ⟨h1, h2⟩
  apply h; apply Fin.ext
  change j.val + 1 = ((hyb w).f j).val
  rw [hyb_f, ite_eq_left h2]

variable (W) in
/-- **The left padding transformation** `wordMap (B (ins w)) ⟶ wordMap (hyb w)`. -/
noncomputable def etaL (w : SWordCat) (x y : C) :
    wordMap W (Bm (ins w)) x y ⟶ wordMap W (hyb w) x y :=
  wmNat _ _ (etaL_le w) (etaL_neg w)

variable (W) in
/-- **The right padding transformation** `wordMap (ins (B w)) ⟶ wordMap (hyb w)`. -/
noncomputable def etaR (w : SWordCat) (x y : C) :
    wordMap W (ins (Bw w)) x y ⟶ wordMap W (hyb w) x y :=
  wmNat _ _ (etaR_le w) (etaR_neg w)

end StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.NR
