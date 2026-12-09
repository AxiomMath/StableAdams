module

public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.Data.Finset.Preimage
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Pinched cubes: faces and contractions of the normal-flag models

The face of a normal-flag model indexed by a subset `J` (the image of its increasing enumeration)
consists exactly of the flags with `B_q ⊆ J`; it is a monomorphic copy of the smaller model, and
faces intersect along intersections of subsets. Each model is simplicially contractible: for a top
element `⊤` (vertex `n` for `S₊`, vertex `0` for `S₋`), `(B, u) ↦ B ∪ {⊤ | u = 1}` (collapsed to `{⊤}`
when `u₀ = 1`), the flag form of changing the extreme coordinate to `t ∨ u`, is a homotopy from the
identity to the constant map at `⊤`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace Pinched

universe u

open SSet

namespace Flag

variable {α β : Type*} [LinearOrder α] [LinearOrder β] {q : ℕ}

/-! ### Faces -/

lemma exists_r [Fintype β] (e : β ↪o α) (F : Flag α q) (h : F.B (Fin.last q) ⊆ Finset.univ.image e) :
    ∃ y, e y = F.r := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 (h (F.mono (Fin.le_last _) (F.r_mem 0)))
  exact ⟨y, hy⟩

/-- The preimage flag of a flag supported in the range of an order embedding. -/
noncomputable def preimage [Fintype β] (e : β ↪o α) (F : Flag α q) (h : F.B (Fin.last q) ⊆ Finset.univ.image e) :
    Flag β q where
  B t := (F.B t).preimage e e.injective.injOn
  mono t t' hle := fun x hx => Finset.mem_preimage.2 (F.mono hle (Finset.mem_preimage.1 hx))
  r := (exists_r e F h).choose
  B0 := by
    ext x
    rw [Finset.mem_preimage, F.B0, Finset.mem_singleton, Finset.mem_singleton]
    constructor
    · intro hx; exact e.injective (hx.trans (exists_r e F h).choose_spec.symm)
    · rintro rfl; exact (exists_r e F h).choose_spec
  ge t x hx := e.le_iff_le.1 ((le_of_eq (exists_r e F h).choose_spec).trans (F.ge t _ (Finset.mem_preimage.1 hx)))

lemma image_preimage (e : β ↪o α) [Fintype β] (F : Flag α q) (h : F.B (Fin.last q) ⊆ Finset.univ.image e) :
    (F.preimage e h).image e.toOrderHom = F := by
  apply ext'
  funext t
  ext x
  rw [image_B]
  simp only [preimage, Finset.mem_image, Finset.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (h (F.mono (Fin.le_last t) hx))
    exact ⟨y, hx, rfl⟩

lemma image_injective (e : β ↪o α) : Function.Injective (Flag.image (q := q) e.toOrderHom) := by
  intro F G h
  apply ext'
  funext t
  have := congrArg (fun H => H.B t) h
  exact Finset.image_injective e.injective this

/-! ### Contraction to a top element -/

variable [OrderTop α]

/-- The constant flag at `a`. -/
def const (a : α) (q : ℕ) : Flag α q where
  B _ := {a}
  mono _ _ _ := le_rfl
  r := a
  B0 := rfl
  ge _ x hx := (Finset.mem_singleton.1 hx).ge

/-- `B_t ∪ {⊤ | u_t = 1}` for `u₀ = 0`. -/
def addTop (F : Flag α q) (u : Fin (q + 1) →o Fin 2) (h0 : u 0 ≠ 1) : Flag α q where
  B t := if u t = 1 then insert ⊤ (F.B t) else F.B t
  mono t t' hle := by
    change (if u t = 1 then insert ⊤ (F.B t) else F.B t) ⊆ (if u t' = 1 then insert ⊤ (F.B t') else F.B t')
    split_ifs with h1 h2 h2
    · exact Finset.insert_subset_insert _ (F.mono hle)
    · exact absurd (h1 ▸ u.monotone hle) (by rw [Fin.le_def]; have := (u t').2; omega)
    · exact (F.mono hle).trans (Finset.subset_insert _ _)
    · exact F.mono hle
  r := F.r
  B0 := by
    change (if u 0 = 1 then insert ⊤ (F.B 0) else F.B 0) = _
    rw [ite_eq_right h0, F.B0]
  ge t x hx := by
    change x ∈ (if u t = 1 then insert ⊤ (F.B t) else F.B t) at hx
    split_ifs at hx
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact le_top
      · exact F.ge t x hx
    · exact F.ge t x hx

lemma addTop_B (F : Flag α q) (u : Fin (q + 1) →o Fin 2) (h0 : u 0 ≠ 1) (t : Fin (q + 1)) :
    (F.addTop u h0).B t = if u t = 1 then insert ⊤ (F.B t) else F.B t := rfl

open scoped Classical in
/-- **The contraction**: `B_t ∪ {⊤ | u_t = 1}`, collapsed to `{⊤}` when `u₀ = 1`. -/
noncomputable def contr (F : Flag α q) (u : Fin (q + 1) →o Fin 2) : Flag α q :=
  if h0 : u 0 = 1 then const ⊤ q else F.addTop u h0

lemma contr_zero (F : Flag α q) : F.contr (OrderHom.const _ 0) = F := by
  unfold contr
  rw [dite_eq_right (by simp)]
  apply ext'
  funext t
  rw [addTop_B, ite_eq_right (by simp)]

lemma contr_one (F : Flag α q) : F.contr (OrderHom.const _ 1) = const ⊤ q :=
  dite_eq_left rfl

lemma const_restrict {p : ℕ} (a : α) (v : Fin (p + 1) →o Fin (q + 1)) : (const a q).restrict v = const a p := by
  apply ext'
  funext t
  ext x
  rw [mem_restrict]
  simp only [const, Finset.mem_singleton, Finset.max'_singleton]
  constructor
  · exact fun h => h.1
  · rintro rfl; exact ⟨rfl, le_rfl⟩

lemma contr_restrict {p : ℕ} (F : Flag α q) (u : Fin (q + 1) →o Fin 2) (v : Fin (p + 1) →o Fin (q + 1)) :
    (F.contr u).restrict v = (F.restrict v).contr (u.comp v) := by
  have one_of_le : ∀ {a b : Fin (q + 1)}, a ≤ b → u a = 1 → u b = 1 := fun {a b} hab ha => by
    have := u.monotone hab; rw [ha] at this
    exact le_antisymm (by have := (u b).2; rw [Fin.le_def]; omega) this
  by_cases h0 : u 0 = 1
  · have hv : u (v 0) = 1 := one_of_le (Fin.zero_le _) h0
    unfold contr
    rw [dite_eq_left h0, dite_eq_left (show (u.comp v) 0 = 1 from hv)]
    exact const_restrict _ _
  · by_cases hv : u (v 0) = 1
    · unfold contr
      rw [dite_eq_right h0, dite_eq_left (show (u.comp v) 0 = 1 from hv)]
      apply ext'
      funext t
      have hvt : u (v t) = 1 := one_of_le (v.monotone (Fin.zero_le t)) hv
      ext x
      rw [mem_restrict]
      have hB : ∀ s, u (v s) = 1 → (F.addTop u h0).B (v s) = insert ⊤ (F.B (v s)) := fun s hs => by
        rw [addTop_B, ite_eq_left hs]
      have hmax : ((F.addTop u h0).B (v 0)).max' ((F.addTop u h0).nonempty _) = ⊤ :=
        le_antisymm le_top (Finset.le_max' _ _ (by rw [hB 0 hv]; exact Finset.mem_insert_self _ _))
      rw [hmax]
      change _ ↔ x ∈ ({⊤} : Finset α)
      rw [Finset.mem_singleton]
      constructor
      · rintro ⟨-, hx⟩
        exact top_le_iff.1 hx
      · rintro rfl
        exact ⟨by rw [hB t hvt]; exact Finset.mem_insert_self _ _, le_top⟩
    · unfold contr
      rw [dite_eq_right h0, dite_eq_right (show ¬ (u.comp v) 0 = 1 from fun h => hv h)]
      apply ext'
      funext t
      ext x
      rw [mem_restrict]
      have hB0 : (F.addTop u h0).B (v 0) = F.B (v 0) := by rw [addTop_B, ite_eq_right hv]
      have hm : ((F.addTop u h0).B (v 0)).max' ((F.addTop u h0).nonempty _) = (F.B (v 0)).max' (F.nonempty _) := by
        apply le_antisymm
        · exact Finset.max'_le _ _ _ fun y hy => Finset.le_max' _ _ (hB0 ▸ hy)
        · exact Finset.max'_le _ _ _ fun y hy => Finset.le_max' _ _ (hB0.symm ▸ hy)
      rw [hm]
      change (x ∈ (if u (v t) = 1 then insert ⊤ (F.B (v t)) else F.B (v t)) ∧ _ ≤ x) ↔
        x ∈ (if u (v t) = 1 then insert ⊤ ((F.restrict v).B t) else (F.restrict v).B t)
      split_ifs with ht
      · rw [Finset.mem_insert, Finset.mem_insert, mem_restrict]
        constructor
        · rintro ⟨rfl | hx, hle⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hx, hle⟩
        · rintro (rfl | ⟨hx, hle⟩)
          · exact ⟨Or.inl rfl, le_top⟩
          · exact ⟨Or.inr hx, hle⟩
      · rw [mem_restrict]

end Flag

/-! ### The face subcomplexes -/

variable {α β : Type u} [LinearOrder α] [LinearOrder β] [Fintype β]

instance (e : β ↪o α) : Mono (flagMap e.toOrderHom) := by
  rw [NatTrans.mono_iff_mono_app]
  exact fun U => (mono_iff_injective _).2 (Flag.image_injective e)

/-! ### The faces of `S₊` and `S₋` -/

/-! ### Contractibility -/

/-- The contraction homotopy `flagSSet α × Δ[1] → flagSSet α`. -/
noncomputable def contrHom [OrderTop α] : flagSSet α ⊗ Δ[1] ⟶ flagSSet α where
  app U := ↾fun z => z.1.contr (stdSimplex.objEquiv z.2).toOrderHom
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun z => (Flag.contr_restrict _ _ _).symm

/-- **Each normal-flag model is simplicially contractible**, to its top vertex. -/
noncomputable def contraction [OrderTop α] :
    Homotopy (𝟙 (flagSSet α)) (SSet.const (Flag.const (⊤ : α) 0 : (flagSSet α) _⦋0⦌)) where
  h := contrHom
  h₀ := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun F => Flag.contr_zero F)
  h₁ := NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun F => by
    refine (Flag.contr_one F).trans ?_
    exact (Flag.const_restrict _ _).symm)
  rel := by
    ext U ⟨x, _⟩
    exact absurd x.2 (Set.notMem_empty _)

/-- **`Sⁿ₊` contracts to vertex `n`.** -/
noncomputable def contractionPlus (n : ℕ) :
    Homotopy (𝟙 (Sp n)) (SSet.const (Flag.const (Fin.last n) 0 : (Sp n) _⦋0⦌)) :=
  contraction

/-- **`Sⁿ₋` contracts to vertex `0`** (the top of the reversed order). -/
noncomputable def contractionMinus (n : ℕ) :
    Homotopy (𝟙 (flagSSet (Fin (n + 1))ᵒᵈ))
      (SSet.const (Flag.const (OrderDual.toDual (0 : Fin (n + 1))) 0 : (flagSSet (Fin (n + 1))ᵒᵈ) _⦋0⦌)) :=
  contraction

end Pinched

end StableAdams.SectionedFibrationClassification
