module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.CutParameter
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial

universe u v

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {P : Type u} [LinearOrder P] (colour : P →o Fin 2)

private def sourceCuts (a : P) (selected : Finset P) : Finset P :=
  insert a (selected.filter fun b => colour b = 0)

/-- The last selected source-coloured index, using the source start as
the default. -/
def mayCotensorLastSourceCut (a : P) (selected : Finset P) : P :=
  (sourceCuts colour a selected).max' ⟨a, Finset.mem_insert_self _ _⟩

/-- The mixed cut is the greatest selected source vertex or the start. -/
theorem mayCotensorLastSourceCut_spec (a : P) (selected : Finset P) :
    let cut := mayCotensorLastSourceCut colour a selected
    (cut = a ∨ cut ∈ selected ∧ colour cut = 0) ∧
      ∀ x, (x = a ∨ x ∈ selected ∧ colour x = 0) → x ≤ cut := by
  have hmem :
      mayCotensorLastSourceCut colour a selected ∈ sourceCuts colour a selected :=
    Finset.max'_mem _ _
  refine ⟨?_, fun x hx => ?_⟩
  · simpa only [sourceCuts, Finset.mem_insert, Finset.mem_filter] using hmem
  · apply Finset.le_max'
    simpa only [sourceCuts, Finset.mem_insert, Finset.mem_filter] using hx

private theorem start_le_lastSourceCut (a : P) (selected : Finset P) :
    a ≤ mayCotensorLastSourceCut colour a selected :=
  Finset.le_max' _ _ (Finset.mem_insert_self _ _)

theorem mayCotensorLastSourceCut_mono (a : P) :
    Monotone (mayCotensorLastSourceCut colour a) := by
  intro selected larger subset
  apply Finset.max'_le
  intro x hx
  apply Finset.le_max'
  unfold sourceCuts at hx ⊢
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact Finset.mem_insert_self _ _
  · obtain ⟨hs, hc⟩ := Finset.mem_filter.mp h
    exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨subset hs, hc⟩)

/-- A forced intermediate source vertex makes the last cut come from
the right-hand selection, including that intermediate vertex. -/
theorem mayCotensorLastSourceCut_glue_zero {a c : P} (hac : a ≤ c)
    (hc : colour c = 0) (left right : Finset P) (leftBound : ∀ x ∈ left, x ≤ c) :
    mayCotensorLastSourceCut colour a (insert c (left ∪ right)) =
      mayCotensorLastSourceCut colour c right := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    have bound := start_le_lastSourceCut colour c right
    simp only [sourceCuts, Finset.mem_insert, Finset.mem_filter, Finset.mem_union] at hx
    rcases hx with rfl | ⟨rfl | hleft | hright, hx⟩
    · exact hac.trans bound
    · exact bound
    · exact (leftBound x hleft).trans bound
    · exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hright, hx⟩))
  · apply Finset.max'_le
    intro x hx
    apply Finset.le_max'
    simp only [sourceCuts, Finset.mem_insert, Finset.mem_filter, Finset.mem_union] at hx ⊢
    rcases hx with rfl | ⟨hright, hcolour⟩
    · exact Or.inr ⟨Or.inl rfl, hc⟩
    · exact Or.inr ⟨Or.inr (Or.inr hright), hcolour⟩

/-- A forced intermediate target vertex leaves the last source cut in
the left-hand selection. -/
theorem mayCotensorLastSourceCut_glue_one (a : P) {c : P}
    (hc : colour c ≠ 0) (left right : Finset P) (rightBound : ∀ x ∈ right, c ≤ x) :
    mayCotensorLastSourceCut colour a (insert c (left ∪ right)) =
      mayCotensorLastSourceCut colour a left := by
  have selections : sourceCuts colour a (insert c (left ∪ right)) = sourceCuts colour a left := by
    ext x
    simp only [sourceCuts, Finset.mem_insert, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro (rfl | ⟨rfl | hleft | hright, hcolour⟩)
      · exact Or.inl rfl
      · exact (hc hcolour).elim
      · exact Or.inr ⟨hleft, hcolour⟩
      · have bound : colour c ≤ 0 := hcolour ▸ colour.monotone (rightBound x hright)
        exact (hc (le_antisymm bound (Fin.zero_le _))).elim
    · rintro (rfl | ⟨hleft, hcolour⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Or.inr (Or.inl hleft), hcolour⟩
  unfold mayCotensorLastSourceCut
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    exact Finset.le_max' _ _ (selections ▸ hx)
  · apply Finset.max'_le
    intro x hx
    exact Finset.le_max' _ _ (selections.symm ▸ hx)

private def mayCotensorLastSourceCutOrderHom (a : P) : Finset P →o Set.Ici a where
  toFun selected := ⟨mayCotensorLastSourceCut colour a selected,
    start_le_lastSourceCut colour a selected⟩
  monotone' := mayCotensorLastSourceCut_mono colour a

/-- A monotone family of cube selections yields the mixed evaluation
parameter read in the starting simplex. -/
def mayCotensorMixedParameter (F : Pᵒᵖ ⥤ SimplexCategory) (a : P) {n : ℕ}
    (selected : Fin (n+1) →o Finset P) : ⦋n⦌ ⟶ F.obj (op a) :=
  mayCotensorCutParameter F a ((mayCotensorLastSourceCutOrderHom colour a).comp selected)

theorem mayCotensorMixedParameter_precomp (F : Pᵒᵖ ⥤ SimplexCategory) (a : P)
    {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (selected : Fin (n+1) →o Finset P) :
    θ ≫ mayCotensorMixedParameter colour F a selected =
      mayCotensorMixedParameter colour F a (selected.comp θ.toOrderHom) :=
  mayCotensorCutParameter_precomp F a θ _

/-- Composition forces the intermediate vertex in each cube selection. -/
def mayCotensorGlueSelections (c : P) {n : ℕ}
    (left right : Fin (n+1) →o Finset P) : Fin (n+1) →o Finset P where
  toFun i := insert c (left i ∪ right i)
  monotone' := by
    intro i j hij x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.mp hx with hl | hr
      · exact Finset.mem_union_left _ (left.monotone hij hl)
      · exact Finset.mem_union_right _ (right.monotone hij hr)

theorem mayCotensorMixedParameter_glue_zero (F : Pᵒᵖ ⥤ SimplexCategory)
    {a c : P} (hac : a ≤ c) (hc : colour c = 0) {n : ℕ}
    (left right : Fin (n+1) →o Finset P) (bound : ∀ i x, x ∈ left i → x ≤ c) :
    mayCotensorMixedParameter colour F a (mayCotensorGlueSelections c left right) =
      mayCotensorMixedParameter colour F c right ≫ F.map (homOfLE hac).op := by
  unfold mayCotensorMixedParameter
  rw [← mayCotensorCutParameter_restrict F hac]
  apply congrArg (mayCotensorCutParameter F a)
  ext i
  exact mayCotensorLastSourceCut_glue_zero colour hac hc (left i) (right i) (bound i)

theorem mayCotensorMixedParameter_glue_one (F : Pᵒᵖ ⥤ SimplexCategory)
    (a : P) {c : P} (hc : colour c ≠ 0) {n : ℕ}
    (left right : Fin (n+1) →o Finset P) (bound : ∀ i x, x ∈ right i → c ≤ x) :
    mayCotensorMixedParameter colour F a (mayCotensorGlueSelections c left right) =
      mayCotensorMixedParameter colour F a left := by
  unfold mayCotensorMixedParameter
  apply congrArg (mayCotensorCutParameter F a)
  ext i
  exact mayCotensorLastSourceCut_glue_one colour a hc (left i) (right i) (bound i)

section Reindex

variable {Q : Type v} [LinearOrder Q] (α : Q →o P)

private theorem sourceCuts_image (a : Q) (selected : Finset Q) :
    (sourceCuts (colour.comp α) a selected).image α =
      sourceCuts colour (α a) (selected.image α) := by
  ext z
  simp only [sourceCuts, Finset.image_insert, Finset.mem_insert, Finset.mem_image,
    Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨x, ⟨hx, hc⟩, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨x, hx, rfl⟩, hc⟩
  · rintro (rfl | ⟨⟨x, hx, rfl⟩, hc⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨x, ⟨hx, hc⟩, rfl⟩

/-- A monotone reindexing carries the last cut to the last cut of the
image selection, including when two indices are identified. -/
theorem mayCotensorLastSourceCut_image (a : Q) (selected : Finset Q) :
    α (mayCotensorLastSourceCut (colour.comp α) a selected) =
      mayCotensorLastSourceCut colour (α a) (selected.image α) := by
  unfold mayCotensorLastSourceCut
  apply le_antisymm
  · apply Finset.le_max'
    rw [← sourceCuts_image colour α]
    exact Finset.mem_image_of_mem α (Finset.max'_mem _ _)
  · apply Finset.max'_le
    intro z hz
    rw [← sourceCuts_image colour α] at hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact α.monotone (Finset.le_max' _ _ hx)

/-- Reindex a monotone family of finite selections. -/
def mayCotensorImageSelections {n : ℕ} (selected : Fin (n+1) →o Finset Q) :
    Fin (n+1) →o Finset P where
  toFun i := (selected i).image α
  monotone' _ _ h := Finset.image_mono α (selected.monotone h)

theorem mayCotensorMixedParameter_reindex (F : Pᵒᵖ ⥤ SimplexCategory)
    (a : Q) {n : ℕ} (selected : Fin (n+1) →o Finset Q) :
    mayCotensorMixedParameter (colour.comp α) (α.monotone.functor.op ⋙ F) a selected =
      mayCotensorMixedParameter colour F (α a) (mayCotensorImageSelections α selected) := by
  ext i
  let read (t : Set.Ici (α a)) :=
    (mayCotensorFirstVertex F t.property).val
  let x : Set.Ici (α a) :=
    ⟨α (mayCotensorLastSourceCut (colour.comp α) a (selected i)),
      α.monotone (start_le_lastSourceCut (colour.comp α) a (selected i))⟩
  let y := mayCotensorLastSourceCutOrderHom colour (α a) ((selected i).image α)
  change read x = read y
  exact congrArg read (Subtype.ext (mayCotensorLastSourceCut_image colour α a (selected i)))

end Reindex

private theorem lastSourceCut_eq_of_selections {a : P} {s t : Finset P}
    (h : sourceCuts colour a s = sourceCuts colour a t) :
    mayCotensorLastSourceCut colour a s = mayCotensorLastSourceCut colour a t := by
  apply le_antisymm
  · apply Finset.max'_le
    intro x hx
    exact Finset.le_max' _ _ (h ▸ hx)
  · apply Finset.max'_le
    intro x hx
    exact Finset.le_max' _ _ (h.symm ▸ hx)

theorem mayCotensorLastSourceCut_insert_start (a : P) (selected : Finset P) :
    mayCotensorLastSourceCut colour a (insert a selected) =
      mayCotensorLastSourceCut colour a selected := by
  apply lastSourceCut_eq_of_selections colour
  ext x
  simp only [sourceCuts, Finset.mem_insert, Finset.mem_filter]
  tauto

theorem mayCotensorLastSourceCut_insert_target (a b : P) (hb : colour b ≠ 0)
    (selected : Finset P) :
    mayCotensorLastSourceCut colour a (insert b selected) =
      mayCotensorLastSourceCut colour a selected := by
  apply lastSourceCut_eq_of_selections colour
  ext x
  simp only [sourceCuts, Finset.mem_insert, Finset.mem_filter]
  constructor
  · rintro (rfl | ⟨rfl | h, label⟩)
    · exact Or.inl rfl
    · exact (hb label).elim
    · exact Or.inr ⟨h, label⟩
  · rintro (rfl | ⟨h, label⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨Or.inr h, label⟩

end StableAdams.EvenPicardSpectrum.MayRectification
