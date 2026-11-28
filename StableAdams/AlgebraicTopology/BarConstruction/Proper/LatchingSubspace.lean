module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.Basic
public import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Latching subspaces of internal nerves and of the bar constructions

For an internal category `A` in CGWH spaces, the latching subspace of `N_n A` is the union of
the images of all degeneracy operators `θ : [n] ↠ [k]`, `k < n` (`latchingSet`). We prove:

* `latchingSet_zero`: in degree zero it is empty;
* `latchingSet_succ`: in degree `m + 1` it is the union of the images of the elementary
  degeneracies `s_i`, since every proper surjection factors through some `σ_i`;
* `range_degeneracy`: the image of `s_i` is exactly the set of strings whose `i`-th arrow is an
  identity (degeneracies insert identities, and conversely `s_i d_{i+1} F = F` for such `F`).

For the action category of `X ⋊ G` and the two-sided category the identity-arrow condition is
`g_i = 1`, so the latching subspace in positive degree is the preimage of
`X × {g | ∃ i, g_i = 1}`, respectively `X × {g | ∃ i, g_i = 1} × Y`, under the canonical level
homeomorphisms (`actionCat_latchingSet_succ`, `twoSidedCat_latchingSet_succ`).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

/-! ### Generic latching sets -/

section Generic

variable {A : ContArrowCat.{u}}

/-- **The latching subspace** of the `n`-th level of the internal nerve: the union of the images
of all degeneracy operators `θ : [n] ↠ [k]` with `k < n`. -/
def latchingSet (A : ContArrowCat.{u}) (n : ℕ) : Set (A.Level n) :=
  {F | ∃ (k : ℕ) (θ : SimplexCategory.mk n ⟶ SimplexCategory.mk k), k < n ∧ Epi θ ∧
    F ∈ range (A.levelMap θ)}

/-- In degree zero the latching subspace is empty. -/
theorem latchingSet_zero (A : ContArrowCat.{u}) : latchingSet A 0 = ∅ := by
  ext F
  simp only [latchingSet, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  rintro ⟨k, θ, hk, -⟩
  exact Nat.not_lt_zero _ hk

lemma levelMap_comp {l m n : ℕ} (θ : SimplexCategory.mk l ⟶ SimplexCategory.mk m)
    (θ' : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (F : A.Level n) :
    A.levelMap (θ ≫ θ') F = A.levelMap θ (A.levelMap θ' F) := rfl

lemma levelMap_id {n : ℕ} (F : A.Level n) : A.levelMap (𝟙 (SimplexCategory.mk n)) F = F := rfl

/-- In positive degree the latching subspace is the union of the images of the elementary
degeneracies. -/
theorem latchingSet_succ (A : ContArrowCat.{u}) (m : ℕ) :
    latchingSet A (m + 1) = ⋃ i : Fin (m + 1), range (A.levelMap (SimplexCategory.σ i)) := by
  ext F
  simp only [latchingSet, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨k, θ, hk, -, G, rfl⟩
    have hni : ¬ Function.Injective θ.toOrderHom := fun hinj => by
      have := Fintype.card_le_of_injective _ hinj
      simp only [SimplexCategory.len_mk, Fintype.card_fin] at this
      omega
    obtain ⟨i, θ', hθ⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hni
    exact ⟨i, A.levelMap θ' G, by rw [hθ, levelMap_comp]⟩
  · rintro ⟨i, hF⟩
    refine ⟨m, SimplexCategory.σ i, Nat.lt_succ_self m, inferInstance, hF⟩

/-! ### Arrows of a string -/

lemma arr_congr {n : ℕ} (F : A.Level n) {i i' j j' : Fin (n + 1)} (hi : i = i') (hj : j = j')
    (h : i ≤ j) (h' : i' ≤ j') : ContArrowCat.arr F i j h = ContArrowCat.arr F i' j' h' := by
  subst hi hj; rfl

lemma arr_self {n : ℕ} (F : A.Level n) (i : Fin (n + 1)) (h : i ≤ i) :
    ContArrowCat.arr F i i h = A.ident (F.obj i) := by
  unfold ContArrowCat.arr
  rw [show (homOfLE h : i ⟶ i) = 𝟙 i from Subsingleton.elim _ _, F.map_id]; rfl

lemma arr_trans {n : ℕ} (F : A.Level n) {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k)
    (hik : i ≤ k) :
    ContArrowCat.arr F i k hik = A.comp (ContArrowCat.arr F i j hij) (ContArrowCat.arr F j k hjk)
      (((F.map (homOfLE hij) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq.trans
        ((F.map (homOfLE hjk) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq.symm) := by
  unfold ContArrowCat.arr
  rw [show (homOfLE hik : i ⟶ k) = homOfLE hij ≫ homOfLE hjk from Subsingleton.elim _ _,
    F.map_comp]; rfl

lemma src_arr {n : ℕ} (F : A.Level n) {i j : Fin (n + 1)} (h : i ≤ j) :
    A.src (ContArrowCat.arr F i j h) = F.obj i :=
  ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).src_eq

lemma tgt_arr {n : ℕ} (F : A.Level n) {i j : Fin (n + 1)} (h : i ≤ j) :
    A.tgt (ContArrowCat.arr F i j h) = F.obj j :=
  ((F.map (homOfLE h) : _ ⟶ _) : ArrowCat.Hom _ _ _).tgt_eq

lemma comp_ident_left (a : A.Ob) (f : A.Mor) (hs : A.src f = a) (h : A.tgt (A.ident a) = A.src f) :
    A.comp (A.ident a) f h = f := by
  subst hs; exact A.ident_comp f

/-- The arrows of `θ^* F` are arrows of `F`. -/
lemma arr_levelMap {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (F : A.Level n)
    {i j : Fin (m + 1)} (h : i ≤ j) :
    ContArrowCat.arr (A.levelMap θ F) i j h =
      ContArrowCat.arr F (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) :=
  congrArg (fun φ => ((F.map φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (Subsingleton.elim _ _)

/-- Coordinates of a string are its objects and consecutive arrows. -/
lemma coords_eq {n : ℕ} (F : A.Level n) :
    A.coords n F = (fun i => F.obj i, fun i : Fin n => ContArrowCat.arr F ⟨i, by omega⟩
      ⟨i + 1, by omega⟩ (by simp [Fin.le_def])) := rfl

/-- The composite `σ_i ≫ δ_{i+1}`: it sends `i + 1` to `i` and fixes everything else. -/
lemma σ_comp_δ_val {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 2)) :
    (((SimplexCategory.σ i ≫ SimplexCategory.δ i.succ).toOrderHom x : Fin (m + 2)) : ℕ) =
      if (x : ℕ) = i + 1 then (i : ℕ) else x := by
  change ((i.succ.succAbove (i.predAbove x)) : ℕ) = _
  by_cases hx : (x : ℕ) ≤ i
  · rw [Fin.predAbove_of_le_castSucc i x (Fin.le_iff_val_le_val.2 (by change (x : ℕ) ≤ i; omega))]
    rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2
      (by change (x : ℕ) < i + 1; omega))]
    rw [ite_eq_right (by omega)]; rfl
  · rw [Fin.predAbove_of_castSucc_lt i x (Fin.lt_def.2 (by change (i : ℕ) < x; omega))]
    by_cases hx2 : (x : ℕ) = i + 1
    · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.lt_def.2
        (by change (x : ℕ) - 1 < i + 1; omega)), ite_eq_left hx2]
      change (x : ℕ) - 1 = i; omega
    · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.2
        (by change (i : ℕ) + 1 ≤ x - 1; omega)), ite_eq_right hx2]
      change (x : ℕ) - 1 + 1 = x; omega

/-- If the `i`-th arrow of `F` is an identity then `s_i d_{i+1} F = F`. -/
theorem degeneracy_face_of_ident {m : ℕ} (i : Fin (m + 1)) (F : A.Level (m + 1))
    (hF : ContArrowCat.arr F i.castSucc i.succ (Fin.castSucc_le_succ i) =
      A.ident (F.obj i.castSucc)) :
    A.levelMap (SimplexCategory.σ i) (A.levelMap (SimplexCategory.δ i.succ) F) = F := by
  rw [← levelMap_comp]
  set θ := SimplexCategory.σ i ≫ SimplexCategory.δ i.succ with hθdef
  have hφ := σ_comp_δ_val i
  have hobj : F.obj i.castSucc = F.obj i.succ := by
    have := tgt_arr F (Fin.castSucc_le_succ i)
    rw [hF, A.tgt_ident] at this
    exact this
  apply ContArrowCat.coords_injective A (m + 1)
  rw [coords_eq, coords_eq]
  refine Prod.ext (funext fun x => ?_) (funext fun k => ?_)
  · change F.obj (θ.toOrderHom x) = F.obj x
    by_cases hx : (x : ℕ) = i + 1
    · have e1 : θ.toOrderHom x = i.castSucc := Fin.ext (by rw [hφ, ite_eq_left hx]; rfl)
      have e2 : x = i.succ := Fin.ext (by rw [hx]; rfl)
      rw [e1, e2, hobj]
    · have e1 : θ.toOrderHom x = x := Fin.ext (by rw [hφ, ite_eq_right hx])
      rw [e1]
  · change ContArrowCat.arr (A.levelMap θ F) k.castSucc k.succ (Fin.castSucc_le_succ k) =
      ContArrowCat.arr F k.castSucc k.succ (Fin.castSucc_le_succ k)
    rw [arr_levelMap]
    have hc : ((k.castSucc : Fin (m + 2)) : ℕ) = k := rfl
    have hs : ((k.succ : Fin (m + 2)) : ℕ) = k + 1 := rfl
    rcases lt_trichotomy (k : ℕ) i with hk | hk | hk
    · apply arr_congr
      · exact Fin.ext (by rw [hφ, hc, ite_eq_right (show ¬ ((k : ℕ) = i + 1) by omega)])
      · exact Fin.ext (by rw [hφ, hs, ite_eq_right (show ¬ ((k : ℕ) + 1 = i + 1) by omega)])
    · have e1 : θ.toOrderHom k.castSucc = i.castSucc :=
        Fin.ext (by rw [hφ, hc, ite_eq_right (show ¬ ((k : ℕ) = i + 1) by omega)]; exact hk)
      have e2 : θ.toOrderHom k.succ = i.castSucc :=
        Fin.ext (by rw [hφ, hs, ite_eq_left (show (k : ℕ) + 1 = i + 1 by omega)]; rfl)
      refine (arr_congr F e1 e2 _ le_rfl).trans ?_
      rw [arr_self, ← hF]
      exact arr_congr F (Fin.ext (by simp [hk])) (Fin.ext (by simp [hk])) _ _
    · by_cases hk1 : (k : ℕ) = i + 1
      · have e1 : θ.toOrderHom k.castSucc = i.castSucc :=
          Fin.ext (by rw [hφ, hc, ite_eq_left hk1]; rfl)
        have e2 : θ.toOrderHom k.succ = k.succ :=
          Fin.ext (by rw [hφ, hs, ite_eq_right (show ¬ ((k : ℕ) + 1 = i + 1) by omega)])
        have hle1 : i.castSucc ≤ (k.castSucc : Fin (m + 2)) :=
          Fin.le_iff_val_le_val.2 (by change (i : ℕ) ≤ k; omega)
        have hle2 : (k.castSucc : Fin (m + 2)) ≤ k.succ := Fin.castSucc_le_succ k
        refine (arr_congr F e1 e2 _ (hle1.trans hle2)).trans ?_
        rw [arr_trans F hle1 hle2]
        have hi1 : (k.castSucc : Fin (m + 2)) = i.succ := Fin.ext (by rw [hc, hk1]; rfl)
        have hfirst : ContArrowCat.arr F i.castSucc k.castSucc hle1 =
            A.ident (F.obj i.castSucc) := by
          rw [← hF]; exact arr_congr F rfl hi1 _ _
        simp only [hfirst]
        refine comp_ident_left _ _ ?_ _
        rw [src_arr, hobj, hi1]
      · apply arr_congr
        · exact Fin.ext (by rw [hφ, hc, ite_eq_right hk1])
        · exact Fin.ext (by rw [hφ, hs, ite_eq_right (show ¬ ((k : ℕ) + 1 = i + 1) by omega)])

/-- Degeneracies insert identities. -/
theorem arr_degeneracy {m : ℕ} (i : Fin (m + 1)) (G : A.Level m) :
    ContArrowCat.arr (A.levelMap (SimplexCategory.σ i) G) i.castSucc i.succ
        (Fin.castSucc_le_succ i) =
      A.ident ((A.levelMap (SimplexCategory.σ i) G).obj i.castSucc) := by
  rw [arr_levelMap]
  have e : (SimplexCategory.σ i).toOrderHom i.succ = (SimplexCategory.σ i).toOrderHom i.castSucc := by
    simp [SimplexCategory.σ, Fin.predAbove]
  rw [arr_congr G rfl e _ le_rfl, arr_self]
  rfl

/-- **The image of the degeneracy `s_i`** is the set of strings whose `i`-th arrow is an
identity. -/
theorem range_degeneracy {m : ℕ} (i : Fin (m + 1)) :
    range (A.levelMap (SimplexCategory.σ i)) =
      {F : A.Level (m + 1) | ContArrowCat.arr F i.castSucc i.succ (Fin.castSucc_le_succ i) =
        A.ident (F.obj i.castSucc)} := by
  ext F
  constructor
  · rintro ⟨G, rfl⟩; exact arr_degeneracy i G
  · intro hF; exact ⟨_, degeneracy_face_of_ident i F hF⟩

end Generic

/-! ### The action and two-sided bars -/

namespace ActionBar

variable {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]
  (α : ContRightAction X G)

lemma arr_eq_ident_iff {m : ℕ} (F : α.actionCat.Level (m + 1)) (i : Fin (m + 1)) :
    ContArrowCat.arr F i.castSucc i.succ (Fin.castSucc_le_succ i) =
        α.actionCat.ident (F.obj i.castSucc) ↔ (α.ofLevel F).2 i = 1 := by
  have hsrc := src_arr F (Fin.castSucc_le_succ i)
  change (show X × G from ContArrowCat.arr F i.castSucc i.succ _).1 = F.obj i.castSucc at hsrc
  constructor
  · intro h
    have := congrArg (fun p : KSpace (X × G) => (show X × G from p).2) h
    exact this
  · intro h
    change (show X × G from ContArrowCat.arr F i.castSucc i.succ _) = ((F.obj i.castSucc : X), 1)
    exact Prod.ext hsrc h

/-- **Latching subspace of the action-category nerve**, `N_{m+1}(X ⋊ G) ≅ X ×ₖ G^{m+1}`: the
union of the coordinate-unit subspaces `X × {g | g_i = 1}`. -/
theorem actionCat_latchingSet_succ (m : ℕ) :
    latchingSet α.actionCat (m + 1) =
      α.levelHomeomorph (m + 1) ⁻¹'
        (show Set (KSpace (X × (Fin (m + 1) → G))) from
          (univ : Set X) ×ˢ coordUnitUnion ({1} : Set G)) := by
  rw [latchingSet_succ]
  ext F
  simp only [mem_iUnion, range_degeneracy, mem_ofPred_eq, arr_eq_ident_iff]
  change (∃ i, (α.ofLevel F).2 i = 1) ↔ (α.ofLevel F) ∈ (univ : Set X) ×ˢ coordUnitUnion {1}
  simp [coordUnitUnion]

end ActionBar

namespace TwoSidedBar

variable {X G Y : Type u} [TopologicalSpace X] [TopologicalSpace G] [TopologicalSpace Y] [Monoid G]
  (α : ContRightAction X G) (β : ContLeftAction G Y)

lemma arr_eq_ident_iff {m : ℕ} (F : (α.twoSidedCat β).Level (m + 1)) (i : Fin (m + 1)) :
    ContArrowCat.arr F i.castSucc i.succ (Fin.castSucc_le_succ i) =
        (α.twoSidedCat β).ident (F.obj i.castSucc) ↔ (α.ofLevel₂ β F).2.1 i = 1 := by
  have hsrc := src_arr F (Fin.castSucc_le_succ i)
  change (((show X × (G × Y) from ContArrowCat.arr F i.castSucc i.succ _).1,
    β.act (show X × (G × Y) from ContArrowCat.arr F i.castSucc i.succ _).2.1
      (show X × (G × Y) from ContArrowCat.arr F i.castSucc i.succ _).2.2) : X × Y) =
    F.obj i.castSucc at hsrc
  constructor
  · intro h
    exact congrArg (fun p : KSpace (X × (G × Y)) => (show X × (G × Y) from p).2.1) h
  · intro h
    change (show X × (G × Y) from ContArrowCat.arr F i.castSucc i.succ _) =
      ((show X × Y from F.obj i.castSucc).1, 1, (show X × Y from F.obj i.castSucc).2)
    have h' : (show X × (G × Y) from ContArrowCat.arr F i.castSucc i.succ _).2.1 = 1 := h
    rw [← hsrc, h', β.one_act]
    exact Prod.ext rfl (Prod.ext h' rfl)

/-- **Latching subspace of the two-sided bar** `N_{m+1} ≅ X ×ₖ G^{m+1} ×ₖ Y`: the union of the
coordinate-unit subspaces `X × {g | g_i = 1} × Y`. -/
theorem twoSidedCat_latchingSet_succ (m : ℕ) :
    latchingSet (α.twoSidedCat β) (m + 1) =
      α.levelHomeomorph₂ β (m + 1) ⁻¹'
        (show Set (KSpace (X × (Fin (m + 1) → G) × Y)) from
          (univ : Set X) ×ˢ (coordUnitUnion ({1} : Set G) ×ˢ (univ : Set Y))) := by
  rw [latchingSet_succ]
  ext F
  simp only [mem_iUnion, range_degeneracy, mem_ofPred_eq, arr_eq_ident_iff]
  change (∃ i, (α.ofLevel₂ β F).2.1 i = 1) ↔
    (α.ofLevel₂ β F) ∈ (univ : Set X) ×ˢ (coordUnitUnion ({1} : Set G) ×ˢ (univ : Set Y))
  simp [coordUnitUnion]

end TwoSidedBar

end StableAdams.ArithmeticFractureSquare.Bar
