module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Quasicategory.Slice.Basic

@[expose] public section

/-!
# The cells `Δ[r] ⋆ [Q]` and their horns

For a nonempty `Q ⊆ {0, …, m}` with `d + 1` elements, the order embedding
`[r + 1 + d] → [r + 1 + m]` (identity on the prefix, increasing enumeration of `Q` on the suffix)
identifies `Δ[r + 1 + d]` with the face `Δ[r] ⋆ [Q]`. Under it the horn `Λ^i[r + 1 + d]`, `i ≤ r`,
corresponds to the simplices whose prefix vertices miss some `j ≠ i` or whose suffix vertices miss
some vertex of `Q`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex Finset

variable {r m d : ℕ}

/-! ### Vertex sets and faces -/

/-- The vertex set of a simplex of `Δ[n]`. -/
noncomputable def vset {n : ℕ} {U : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj U) : Finset (Fin (n + 1)) :=
  univ.image (objEquiv x).toOrderHom

lemma mem_face_iff_vset {n : ℕ} (S : Finset (Fin (n + 1))) {U : SimplexCategoryᵒᵖ}
    (x : (Δ[n] : SSet.{u}).obj U) : x ∈ (face S).obj U ↔ vset x ⊆ S := Iff.rfl

lemma exists_vset {n : ℕ} (S : Finset (Fin (n + 1))) (hS : S.Nonempty) :
    ∃ (d : ℕ) (x : (Δ[n] : SSet.{u}) _⦋d⦌), vset x = S := by
  obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := ⟨S.card - 1, by have := hS.card_pos; omega⟩
  refine ⟨k, objMk (S.orderEmbOfFin hk).toOrderHom, ?_⟩
  ext j
  simp only [vset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨l, rfl⟩; exact Finset.orderEmbOfFin_mem S hk l
  · intro hj
    have : j ∈ Set.range (S.orderEmbOfFin hk) := by rw [Finset.range_orderEmbOfFin]; exact hj
    obtain ⟨l, hl⟩ := this
    exact ⟨l, hl⟩

lemma vset_nonempty {n : ℕ} {U : SimplexCategoryᵒᵖ} (x : (Δ[n] : SSet.{u}).obj U) : (vset x).Nonempty :=
  Finset.image_nonempty.2 Finset.univ_nonempty

/-- **A face lies in the horn `Λ^i[n]` iff it misses a vertex other than `i`.** -/
lemma face_le_horn_iff {n : ℕ} (hn : 1 ≤ n) (P : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    face P ≤ horn n i ↔ ∃ j, j ≠ i ∧ j ∉ P := by
  constructor
  · intro h
    rcases P.eq_empty_or_nonempty with rfl | hP
    · by_cases hi : i = 0
      · exact ⟨⟨1, by omega⟩, by subst hi; exact fun e => by simpa using congrArg Fin.val e, by simp⟩
      · exact ⟨0, Ne.symm hi, by simp⟩
    · obtain ⟨d, x, hx⟩ := exists_vset P hP
      have hmem := h _ ((mem_face_iff_vset _ _).2 hx.le)
      obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range x i).1 hmem
      refine ⟨j, hji, fun hjP => hj ?_⟩
      rw [← hx] at hjP
      obtain ⟨k, -, hk⟩ := Finset.mem_image.1 hjP
      exact ⟨k, hk⟩
  · rintro ⟨j, hji, hjP⟩
    refine le_trans ((face_le_face_iff _ _).2 ?_) (face_le_horn j i hji)
    intro k hk
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl; exact hjP hk

/-! ### The cell embedding -/

/-- The vertex `i ≤ r` of `[r + 1 + d]`. -/
def hornVertex (i : Fin (r + 1)) : Fin (r + 1 + d + 1) := ⟨i, by omega⟩


variable (Q : Finset (Fin (m + 1))) (hQ : Q.card = d + 1)

/-- The underlying map of `[r + 1 + d] → [r + 1 + m]`. -/
noncomputable def cellFun (v : Fin (r + 1 + d + 1)) : Fin (r + 1 + m + 1) :=
  if h : v.val < r + 1 then pre m ⟨v, h⟩ else suf r (Q.orderEmbOfFin hQ ⟨v - (r + 1), by omega⟩)

lemma cellFun_strictMono : StrictMono (cellFun (r := r) Q hQ) := by
  intro v w hvw
  have hvw' : v.val < w.val := hvw
  show (cellFun Q hQ v).val < (cellFun Q hQ w).val
  unfold cellFun
  split_ifs with h1 h2 h2
  · simp [pre]; omega
  · simp [pre, suf]; omega
  · omega
  · simp only [suf]
    have := (Q.orderEmbOfFin hQ).strictMono (show (⟨v - (r + 1), by omega⟩ : Fin (d + 1)) <
      ⟨w - (r + 1), by omega⟩ from show v.val - (r + 1) < w.val - (r + 1) by omega)
    have : ((Q.orderEmbOfFin hQ) ⟨v - (r + 1), by omega⟩).val < ((Q.orderEmbOfFin hQ) ⟨w - (r + 1), by omega⟩).val :=
      this
    omega

/-- The cell embedding `[r + 1 + d] → [r + 1 + m]`. -/
noncomputable def cellHom : ⦋r + 1 + d⦌ ⟶ ⦋r + 1 + m⦌ :=
  Hom.mk ⟨cellFun Q hQ, (cellFun_strictMono Q hQ).monotone⟩

lemma cellHom_apply (v : Fin (r + 1 + d + 1)) : (cellHom (r := r) Q hQ).toOrderHom v = cellFun Q hQ v := rfl

lemma cellFun_pre (j : Fin (r + 1)) : cellFun Q hQ ⟨j, by omega⟩ = pre m j := by
  simp [cellFun, j.2]

lemma cellFun_suf (s : Fin (d + 1)) :
    cellFun (r := r) Q hQ ⟨r + 1 + s, by omega⟩ = suf r (Q.orderEmbOfFin hQ s) := by
  simp only [cellFun, show ¬ (r + 1 + s.val < r + 1) by omega, dite_false]
  exact congrArg (fun t => suf r (Q.orderEmbOfFin hQ t)) (Fin.ext (by simp))

lemma cellFun_eq_pre_iff (v : Fin (r + 1 + d + 1)) (j : Fin (r + 1)) :
    cellFun Q hQ v = pre m j ↔ v.val = j.val := by
  unfold cellFun
  split_ifs with h
  · exact ⟨fun e => congrArg Fin.val (pre_injective e), fun e => congrArg (pre m) (Fin.ext e)⟩
  · exact ⟨fun e => absurd e.symm (pre_ne_suf _ _), fun e => absurd (e ▸ j.2) h⟩

lemma cellFun_eq_suf_iff (v : Fin (r + 1 + d + 1)) (s : Fin (d + 1)) :
    cellFun Q hQ v = suf r (Q.orderEmbOfFin hQ s) ↔ v.val = r + 1 + s.val := by
  unfold cellFun
  split_ifs with h
  · exact ⟨fun e => absurd e (pre_ne_suf _ _), fun e => by omega⟩
  · constructor
    · intro e
      have := (Q.orderEmbOfFin hQ).injective (suf_injective e)
      have := congrArg Fin.val this; simp at this; omega
    · intro e
      exact congrArg (fun t => suf r (Q.orderEmbOfFin hQ t)) (Fin.ext (by simp; omega))

lemma cellFun_surj (z : Fin (r + 1 + m + 1))
    (hz : ¬ z.val < r + 1 → (⟨z.val - (r + 1), by omega⟩ : Fin (m + 1)) ∈ Q) :
    ∃ v, cellFun (r := r) Q hQ v = z := by
  by_cases h : z.val < r + 1
  · exact ⟨⟨z, by omega⟩, by rw [cellFun_pre Q hQ ⟨z, h⟩]; exact Fin.ext rfl⟩
  · obtain ⟨s, hs⟩ : ∃ s, Q.orderEmbOfFin hQ s = ⟨z.val - (r + 1), by omega⟩ := by
      have : (⟨z.val - (r + 1), by omega⟩ : Fin (m + 1)) ∈ Set.range (Q.orderEmbOfFin hQ) := by
        rw [Finset.range_orderEmbOfFin]; exact hz h
      exact this
    refine ⟨⟨r + 1 + s, by omega⟩, ?_⟩
    rw [cellFun_suf, hs]
    exact Fin.ext (by simp [suf]; omega)

/-! ### The cell as a subcomplex -/

/-- The cell map `Δ[r + 1 + d] → Δ[r + 1 + m]`. -/
noncomputable abbrev cellMap : (Δ[r + 1 + d] : SSet.{u}) ⟶ Δ[r + 1 + m] :=
  stdSimplex.map (cellHom Q hQ)

instance : Mono (cellMap.{u} (r := r) Q hQ) := by
  have : ∀ U, Mono ((cellMap.{u} (r := r) Q hQ).app U) := fun U => by
    rw [CategoryTheory.mono_iff_injective]
    intro w w' h
    apply objEquiv.injective
    have e : objEquiv w ≫ cellHom Q hQ = objEquiv w' ≫ cellHom Q hQ := congrArg objEquiv h
    ext k : 3
    have := congrArg (fun z => z.toOrderHom k) e
    exact (cellFun_strictMono Q hQ).injective this
  exact NatTrans.mono_of_mono_app _

lemma sufSet_cell {U : SimplexCategoryᵒᵖ} (w : U.unop ⟶ ⦋r + 1 + d⦌) :
    sufSet (w ≫ cellHom Q hQ) ⊆ Q := by
  intro j hj
  obtain ⟨k, hk⟩ := (mem_sufSet _ _).1 hj
  change cellFun Q hQ (w.toOrderHom k) = suf r j at hk
  unfold cellFun at hk
  split_ifs at hk with h
  · exact absurd hk (pre_ne_suf _ _)
  · rw [← suf_injective hk]; exact Finset.orderEmbOfFin_mem _ _ _

lemma lift_cell {U : SimplexCategoryᵒᵖ} (z : U.unop ⟶ ⦋r + 1 + m⦌) (hz : sufSet z ⊆ Q) :
    ∃ w : U.unop ⟶ ⦋r + 1 + d⦌, w ≫ cellHom Q hQ = z := by
  have hex : ∀ k, ∃ v, cellFun (r := r) Q hQ v = z.toOrderHom k := fun k => by
    refine cellFun_surj Q hQ _ fun h => hz ((mem_sufSet _ _).2 ⟨k, Fin.ext ?_⟩)
    simp only [suf]; omega
  choose v hv using hex
  have hmono : Monotone v := fun k k' hkk' =>
    (cellFun_strictMono Q hQ).le_iff_le.1 (by rw [hv, hv]; exact z.toOrderHom.monotone hkk')
  exact ⟨Hom.mk ⟨v, hmono⟩, by ext k : 3; exact hv k⟩

/-- **The cell is `Δ[r] ⋆ [Q]`.** -/
lemma range_cellMap : Subcomplex.range (cellMap.{u} (r := r) Q hQ) =
    join (⊤ : (Δ[r] : SSet.{u}).Subcomplex) (face Q) := by
  ext U z
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨le_top, (face_le_face_iff _ _).2 ?_⟩
    exact sufSet_cell Q hQ (objEquiv w)
  · rintro ⟨-, hz⟩
    obtain ⟨w, hw⟩ := lift_cell Q hQ (objEquiv z) ((face_le_face_iff _ _).1 hz)
    exact ⟨objEquiv.symm w, objEquiv.injective (by rw [objEquiv_map_app, Equiv.apply_symm_apply, hw])⟩

/-- **The horn of the cell**: its image consists of the simplices of `Δ[r] ⋆ [Q]` that miss a prefix
vertex `j ≠ i` or a vertex of `Q`. -/
lemma mem_image_horn_iff (i : Fin (r + 1)) {U : SimplexCategoryᵒᵖ} (z : (Δ[r + 1 + m] : SSet.{u}).obj U) :
    z ∈ ((horn (r + 1 + d) (hornVertex (d := d) i)).image (cellMap.{u} Q hQ)).obj U ↔
      sufSet (objEquiv z) ⊆ Q ∧ ((∃ j, j ≠ i ∧ j ∉ preSet (objEquiv z)) ∨ ¬ Q ⊆ sufSet (objEquiv z)) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨sufSet_cell Q hQ (objEquiv w), ?_⟩
    obtain ⟨v, hvi, hv⟩ := (mem_horn_iff_notMem_range (d := U.unop.len) w _).1 hw
    by_cases hvr : v.val < r + 1
    · refine Or.inl ⟨⟨v, hvr⟩, fun e => hvi (Fin.ext (by simp [hornVertex, ← e])), fun hj => hv ?_⟩
      obtain ⟨k, hk⟩ := (mem_preSet _ _).1 hj
      change cellFun Q hQ ((objEquiv w).toOrderHom k) = pre m _ at hk
      exact ⟨k, Fin.ext ((cellFun_eq_pre_iff Q hQ _ _).1 hk)⟩
    · refine Or.inr fun hsub => hv ?_
      let s : Fin (d + 1) := ⟨v - (r + 1), by omega⟩
      obtain ⟨k, hk⟩ := (mem_sufSet _ _).1 (hsub (Finset.orderEmbOfFin_mem Q hQ s))
      change cellFun Q hQ ((objEquiv w).toOrderHom k) = _ at hk
      have e1 := (cellFun_eq_suf_iff Q hQ _ _).1 hk
      have hs : s.val = v.val - (r + 1) := rfl
      exact ⟨k, Fin.ext (by change ((objEquiv w).toOrderHom k).val = v.val; omega)⟩
  · rintro ⟨hsub, hz⟩
    obtain ⟨w, hw⟩ := lift_cell Q hQ (objEquiv z) hsub
    refine ⟨objEquiv.symm w, ?_, objEquiv.injective (by rw [objEquiv_map_app, Equiv.apply_symm_apply, hw])⟩
    rw [mem_horn_iff_notMem_range (d := U.unop.len)]
    rcases hz with ⟨j, hji, hj⟩ | hQs
    · refine ⟨⟨j, by omega⟩, fun e => hji (Fin.ext (by simpa [hornVertex] using congrArg Fin.val e)), ?_⟩
      rintro ⟨k, hk⟩
      refine hj ((mem_preSet _ _).2 ⟨k, ?_⟩)
      rw [← hw]
      change cellFun Q hQ (w.toOrderHom k) = _
      rw [(cellFun_eq_pre_iff Q hQ _ _).2]
      exact congrArg Fin.val hk
    · obtain ⟨q, hqQ, hq⟩ := Finset.not_subset.1 hQs
      have : q ∈ Set.range (Q.orderEmbOfFin hQ) := by rw [Finset.range_orderEmbOfFin]; exact hqQ
      obtain ⟨s, rfl⟩ := this
      refine ⟨⟨r + 1 + s, by omega⟩, fun e => by
        have := congrArg Fin.val e; simp [hornVertex] at this; omega, ?_⟩
      rintro ⟨k, hk⟩
      refine hq ((mem_sufSet _ _).2 ⟨k, ?_⟩)
      rw [← hw]
      change cellFun Q hQ (w.toOrderHom k) = _
      rw [(cellFun_eq_suf_iff Q hQ _ _).2]
      exact congrArg Fin.val hk

end OrdJoin

end StableAdams.SectionedFibrationClassification
