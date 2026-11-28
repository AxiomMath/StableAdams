module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RankedCellAttachment
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornCell
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sigma
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.StaircaseFiltration
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Right-endpoint finite cylinder lifting

For a face complex `K ⊆ Δ[N]` the inclusion `K × {1} ↪ K × Δ[1]` is obtained by attaching, face by face
of `K` in increasing dimension, the increasing staircase of each face cylinder: for a face `F` with
vertices `f_0 < ⋯ < f_m` and `0 ≤ i ≤ m`, the simplex with vertices
`(f_0,0), …, (f_i,0), (f_i,1), …, (f_m,1)` is attached along its horn `Λ^{i+1}[m+1]`, a right horn.
Hence a right fibration `q : E → B` lifts every `H : K × Δ[1] → B` from a lift of `H(-,1)`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace RightCyl

universe u

open SSet Staircase

variable {N : ℕ}

/-! ### Face staircases in `[N] × [1]` -/

/-- The `k`-th vertex of the `i`-th staircase of the face `F`. -/
noncomputable def cfun (F : Finset (Fin (N + 1))) (i : Fin F.card) (k : Fin (F.card + 1)) : Fin (N + 1) × Fin 2 :=
  if h : k.val ≤ i.val then (F.orderEmbOfFin rfl ⟨k, by omega⟩, 0)
  else (F.orderEmbOfFin rfl ⟨k - 1, by omega⟩, 1)

lemma cfun_of_le (F : Finset (Fin (N + 1))) (i : Fin F.card) (k : Fin (F.card + 1)) (h : k.val ≤ i.val) :
    cfun F i k = (F.orderEmbOfFin rfl ⟨k, by omega⟩, 0) := by simp [cfun, h]

lemma cfun_of_lt (F : Finset (Fin (N + 1))) (i : Fin F.card) (k : Fin (F.card + 1)) (h : i.val < k.val) :
    cfun F i k = (F.orderEmbOfFin rfl ⟨k - 1, by omega⟩, 1) := by simp [cfun, show ¬ k.val ≤ i.val by omega]

lemma cfun_strictMono (F : Finset (Fin (N + 1))) (i : Fin F.card) : StrictMono (cfun F i) := by
  intro k k' h
  have h' : k.val < k'.val := h
  rw [Prod.lt_iff]
  have hm := (F.orderEmbOfFin rfl).strictMono
  by_cases h1 : k.val ≤ i.val <;> by_cases h2 : k'.val ≤ i.val
  · rw [cfun_of_le _ _ _ h1, cfun_of_le _ _ _ h2]
    exact Or.inl ⟨hm (show (⟨k, _⟩ : Fin F.card) < ⟨k', _⟩ from h'), le_rfl⟩
  · rw [cfun_of_le _ _ _ h1, cfun_of_lt _ _ _ (by omega)]
    exact Or.inr ⟨hm.monotone (show (⟨k, _⟩ : Fin F.card) ≤ ⟨k' - 1, _⟩ from show k.val ≤ k'.val - 1 by omega),
      show (0 : Fin 2) < 1 by decide⟩
  · omega
  · rw [cfun_of_lt _ _ _ (by omega), cfun_of_lt _ _ _ (by omega)]
    exact Or.inl ⟨hm (show (⟨k - 1, _⟩ : Fin F.card) < ⟨k' - 1, _⟩ from show k.val - 1 < k'.val - 1 by omega),
      le_rfl⟩

/-- The staircase chain as an order embedding. -/
noncomputable def cemb (F : Finset (Fin (N + 1))) (i : Fin F.card) : Fin (F.card + 1) ↪o Fin (N + 1) × Fin 2 :=
  OrderEmbedding.ofStrictMono _ (cfun_strictMono F i)

/-- The vertex set of the cell `(F, i)`. -/
noncomputable def cell (F : Finset (Fin (N + 1))) (i : Fin F.card) : Finset (Fin (N + 1) × Fin 2) :=
  Finset.univ.image (cemb F i)

lemma mem_cell (F : Finset (Fin (N + 1))) (i : Fin F.card) (w : Fin (N + 1) × Fin 2) :
    w ∈ cell F i ↔ ∃ k : Fin F.card, w.1 = F.orderEmbOfFin rfl k ∧
      ((w.2 = 0 ∧ k ≤ i) ∨ (w.2 = 1 ∧ i ≤ k)) := by
  simp only [cell, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩
    show ∃ t : Fin F.card, (cfun F i k).1 = F.orderEmbOfFin rfl t ∧
      (((cfun F i k).2 = 0 ∧ t ≤ i) ∨ ((cfun F i k).2 = 1 ∧ i ≤ t))
    by_cases h : k.val ≤ i.val
    · rw [cfun_of_le _ _ _ h]; exact ⟨⟨k, by omega⟩, rfl, Or.inl ⟨rfl, show k.val ≤ i.val from h⟩⟩
    · rw [cfun_of_lt _ _ _ (by omega)]
      exact ⟨⟨k - 1, by omega⟩, rfl, Or.inr ⟨rfl, show i.val ≤ k.val - 1 by omega⟩⟩
  · rintro ⟨t, h1, ⟨h2, ht⟩ | ⟨h2, ht⟩⟩
    · have ht' : t.val ≤ i.val := ht
      refine ⟨⟨t, by omega⟩, ?_⟩
      change cfun F i _ = w
      rw [cfun_of_le _ _ _ ht']
      exact Prod.ext h1.symm h2.symm
    · have ht' : i.val ≤ t.val := ht
      refine ⟨⟨t + 1, by omega⟩, ?_⟩
      change cfun F i _ = w
      rw [cfun_of_lt _ _ _ (by simp; omega)]
      exact Prod.ext (h1.trans (congrArg _ (Fin.ext (by simp)))).symm h2.symm

/-- The map `Δ[|F|] → Δ[N] × Δ[1]` of the cell `(F, i)`. -/
noncomputable def cmap (F : Finset (Fin (N + 1))) (i : Fin F.card) : (Δ[F.card] : SSet.{u}) ⟶ Δ[N] ⊗ Δ[1] :=
  yonedaEquiv.symm (prodStdSimplex.objEquiv.symm (cemb F i).toOrderHom)

lemma objEquiv_cmap (F : Finset (Fin (N + 1))) (i : Fin F.card) {n : ℕ} (w : (Δ[F.card] : SSet.{u}) _⦋n⦌) :
    prodStdSimplex.objEquiv ((cmap F i).app _ w) =
      (cemb F i).toOrderHom.comp (stdSimplex.objEquiv w).toOrderHom := rfl

lemma vtx_cmap (F : Finset (Fin (N + 1))) (i : Fin F.card) {n : ℕ} (w : (Δ[F.card] : SSet.{u}) _⦋n⦌) :
    vtx ((cmap F i).app _ w) = (Finset.univ.image (stdSimplex.objEquiv w).toOrderHom).image (cemb F i) := by
  rw [vtx, objEquiv_cmap, Finset.image_image]; rfl

instance cmap_mono (F : Finset (Fin (N + 1))) (i : Fin F.card) : Mono (cmap.{u} F i) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  refine (mono_iff_injective _).2 fun w w' h => ?_
  apply stdSimplex.objEquiv.injective
  ext k : 3
  have := congrArg (fun z => prodStdSimplex.objEquiv z k) h
  simp only [objEquiv_cmap] at this
  exact (cemb F i).injective this

lemma mem_range_cmap (F : Finset (Fin (N + 1))) (i : Fin F.card) {n : ℕ} (z : (Δ[N] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ (Subcomplex.range (cmap F i)).obj _ ↔ vtx z ⊆ cell F i := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [vtx_cmap]
    intro v hv
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro h
    have hex : ∀ k, ∃ a, cemb F i a = prodStdSimplex.objEquiv z k := fun k => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ((mem_vtx z _).2 ⟨k, rfl⟩))
      exact ⟨a, ha⟩
    choose g hg using hex
    have hmono : Monotone g := fun k k' hkk' =>
      (cemb F i).le_iff_le.1 (by rw [hg, hg]; exact (prodStdSimplex.objEquiv z).monotone hkk')
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨g, hmono⟩), ?_⟩
    apply prodStdSimplex.objEquiv.injective
    rw [objEquiv_cmap, Equiv.apply_symm_apply]
    refine OrderHom.ext _ _ (funext fun k => ?_)
    exact hg k

lemma mem_image_horn_cmap (F : Finset (Fin (N + 1))) (i : Fin F.card) (l : Fin (F.card + 1)) {n : ℕ}
    (z : (Δ[N] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ ((horn F.card l).image (cmap F i)).obj _ ↔ vtx z ⊆ cell F i ∧ ∃ v ∈ cell F i, v ≠ cemb F i l ∧ v ∉ vtx z := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(mem_range_cmap F i _).1 ⟨w, rfl⟩, ?_⟩
    obtain ⟨k, hk, hkw⟩ := (mem_horn_iff_notMem_range (d := n) w l).1 hw
    refine ⟨cemb F i k, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun e => hk ((cemb F i).injective e),
      fun h => hkw ?_⟩
    rw [vtx_cmap] at h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨t, (cemb F i).injective e⟩
  · rintro ⟨hz, v, hv, hvl, hvz⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨w, rfl⟩ := (mem_range_cmap F i z).2 hz
    refine ⟨w, ?_, rfl⟩
    rw [mem_horn_iff_notMem_range (d := n)]
    refine ⟨k, fun e => hvl (e ▸ rfl), fun ⟨t, ht⟩ => hvz ?_⟩
    rw [vtx_cmap]
    exact Finset.mem_image.2 ⟨k, Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩, rfl⟩

lemma cemb_succ (F : Finset (Fin (N + 1))) (i : Fin F.card) :
    cemb F i ⟨i.val + 1, by omega⟩ = (F.orderEmbOfFin rfl i, 1) := by
  change cfun F i _ = _
  rw [cfun_of_lt _ _ _ (show i.val < i.val + 1 by omega)]
  exact Prod.ext (congrArg (F.orderEmbOfFin rfl) (Fin.ext (show i.val + 1 - 1 = i.val by omega))) rfl

/-! ### Vertex combinatorics of face staircases -/

/-- The position of `a ∈ F` in its increasing enumeration. -/
noncomputable def pos (F : Finset (Fin (N + 1))) {a : Fin (N + 1)} (ha : a ∈ F) : Fin F.card :=
  (F.orderIsoOfFin rfl).symm ⟨a, ha⟩

lemma emb_pos (F : Finset (Fin (N + 1))) {a : Fin (N + 1)} (ha : a ∈ F) : F.orderEmbOfFin rfl (pos F ha) = a := by
  rw [pos, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]

lemma emb_mem (F : Finset (Fin (N + 1))) (k : Fin F.card) : F.orderEmbOfFin rfl k ∈ F :=
  Finset.orderEmbOfFin_mem _ _ _

/-- A nonempty chain of vertices lies in a staircase of the face spanned by its first coordinates. -/
lemma exists_cell (W : Finset (Fin (N + 1) × Fin 2)) (hne : W.Nonempty)
    (hch : ∀ w ∈ W, ∀ w' ∈ W, w ≤ w' ∨ w' ≤ w) :
    ∃ i : Fin (W.image Prod.fst).card, W ⊆ cell (W.image Prod.fst) i := by
  classical
  set S := W.image Prod.fst
  have hS : ∀ w ∈ W, w.1 ∈ S := fun w hw => Finset.mem_image_of_mem _ hw
  have hSpos : 0 < S.card := Finset.card_pos.2 (hne.image _)
  let L := (W.filter fun w => w.2 = 0).image Prod.fst
  by_cases hL : L.Nonempty
  · obtain ⟨w₀, hw₀, he₀⟩ := Finset.mem_image.1 (L.max'_mem hL)
    obtain ⟨hw₀W, hw₀0⟩ := Finset.mem_filter.1 hw₀
    refine ⟨pos S (hS w₀ hw₀W), fun w hw => (mem_cell _ _ _).2 ⟨pos S (hS w hw), (emb_pos S _).symm, ?_⟩⟩
    rcases fin2_cases w.2 with h0 | h1
    · refine Or.inl ⟨h0, ?_⟩
      apply (S.orderEmbOfFin rfl).le_iff_le.1
      rw [emb_pos, emb_pos, he₀]
      exact L.le_max' _ (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, h0⟩, rfl⟩)
    · refine Or.inr ⟨h1, ?_⟩
      apply (S.orderEmbOfFin rfl).le_iff_le.1
      rw [emb_pos, emb_pos]
      rcases hch w₀ hw₀W w hw with h | h
      · exact h.1
      · exact absurd h.2 (by rw [h1, hw₀0]; decide)
  · refine ⟨⟨0, hSpos⟩, fun w hw => (mem_cell _ _ _).2 ⟨pos S (hS w hw), (emb_pos S _).symm, Or.inr ⟨?_, ?_⟩⟩⟩
    · rcases fin2_cases w.2 with h0 | h1
      · exact absurd ⟨w.1, Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, h0⟩, rfl⟩⟩ hL
      · exact h1
    · exact Fin.le_def.2 (Nat.zero_le _)

lemma fst_subset_of_cell {F : Finset (Fin (N + 1))} {i : Fin F.card} {W : Finset (Fin (N + 1) × Fin 2)}
    (h : W ⊆ cell F i) : W.image Prod.fst ⊆ F := by
  intro a ha
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 ha
  obtain ⟨k, hk, -⟩ := (mem_cell _ _ _).1 (h hw)
  rw [hk]; exact emb_mem F k

/-- **The attaching condition**: for `W ⊆ (F, i)`, lying in the top layer or in a cell of lower
rank is exactly missing a vertex other than `(f_i, 1)`. -/
lemma inc_cond (F : Finset (Fin (N + 1))) (i : Fin F.card) (W : Finset (Fin (N + 1) × Fin 2))
    (hW : W ⊆ cell F i) (hne : W.Nonempty) (hch : ∀ w ∈ W, ∀ w' ∈ W, w ≤ w' ∨ w' ≤ w)
    (P : Finset (Fin (N + 1)) → Prop) (hP : ∀ S, S ⊆ F → P S) :
    ((∀ w ∈ W, w.2 = 1) ∨ ∃ (F' : Finset (Fin (N + 1))) (i' : Fin F'.card), P F' ∧
        (F'.card < F.card ∨ (F'.card = F.card ∧ i'.val < i.val)) ∧ W ⊆ cell F' i') ↔
      ∃ v ∈ cell F i, v ≠ (F.orderEmbOfFin rfl i, 1) ∧ v ∉ W := by
  classical
  let e := F.orderEmbOfFin rfl
  have he : ∀ k, e k ∈ F := emb_mem F
  -- a vertex of `F` missing from the first coordinates gives a missing cell vertex
  have miss : ∀ k : Fin F.card, e k ∉ W.image Prod.fst →
      ∃ v ∈ cell F i, v ≠ (e i, 1) ∧ v ∉ W := by
    intro k hk
    by_cases hki : k ≤ i
    · refine ⟨(e k, 0), (mem_cell _ _ _).2 ⟨k, rfl, Or.inl ⟨rfl, hki⟩⟩, fun h => by simpa using congrArg Prod.snd h,
        fun h => hk (Finset.mem_image_of_mem _ h)⟩
    · refine ⟨(e k, 1), (mem_cell _ _ _).2 ⟨k, rfl, Or.inr ⟨rfl, le_of_lt (not_le.1 hki)⟩⟩, fun h => ?_,
        fun h => hk (Finset.mem_image_of_mem _ h)⟩
      have := e.injective (congrArg Prod.fst h)
      subst this; exact hki le_rfl
  -- a proper subface of `F` covering `W` gives a lower cell
  have lower : W.image Prod.fst ⊂ F → ∃ (F' : Finset (Fin (N + 1))) (i' : Fin F'.card), P F' ∧
      (F'.card < F.card ∨ (F'.card = F.card ∧ i'.val < i.val)) ∧ W ⊆ cell F' i' := by
    intro hss
    obtain ⟨i', hi'⟩ := exists_cell W hne hch
    exact ⟨_, i', hP _ hss.subset, Or.inl (Finset.card_lt_card hss), hi'⟩
  have hfst := fst_subset_of_cell hW
  constructor
  · rintro (h1 | ⟨F', i', -, hlt, hW'⟩)
    · refine ⟨(e i, 0), (mem_cell _ _ _).2 ⟨i, rfl, Or.inl ⟨rfl, le_rfl⟩⟩,
        fun h => by simpa using congrArg Prod.snd h, fun h => by simpa using h1 _ h⟩
    · have hfst' := fst_subset_of_cell hW'
      by_cases hFF : F' = F
      · subst hFF
        rcases hlt with hlt | ⟨-, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · refine ⟨(e i, 0), (mem_cell _ _ _).2 ⟨i, rfl, Or.inl ⟨rfl, le_rfl⟩⟩,
            fun h => by simpa using congrArg Prod.snd h, fun h => ?_⟩
          obtain ⟨k, hk, hk'⟩ := (mem_cell _ _ _).1 (hW' h)
          have := e.injective hk
          subst this
          rcases hk' with ⟨-, hk'⟩ | ⟨h', -⟩
          · exact absurd (Fin.le_def.1 hk') (by omega)
          · simp at h'
      · have hnot : ¬ F ⊆ F' := fun hsub => hFF (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨a, haF, haF'⟩ := Finset.not_subset.1 hnot
        refine miss (pos F haF) ?_
        rw [emb_pos]
        exact fun h => haF' (hfst' h)
  · rintro ⟨⟨a, b⟩, hv, hvne, hvW⟩
    obtain ⟨k, hk, hk'⟩ := (mem_cell _ _ _).1 hv
    simp only at hk hk'
    subst hk
    rcases hk' with ⟨rfl, hki⟩ | ⟨rfl, hik⟩
    · rcases hki.lt_or_eq with hki | rfl
      · -- the vertex `e k` occurs only as `(e k, 0)`
        refine Or.inr (lower ⟨hfst, fun hsub => ?_⟩)
        obtain ⟨w, hw, hwk⟩ := Finset.mem_image.1 (hsub (he k))
        obtain ⟨t, ht, ht'⟩ := (mem_cell _ _ _).1 (hW hw)
        have := (F.orderEmbOfFin rfl).injective (ht.symm.trans hwk)
        subst this
        rcases ht' with ⟨h0, -⟩ | ⟨-, h⟩
        · exact hvW (by rwa [show w = (e t, 0) from Prod.ext hwk h0] at hw)
        · exact absurd hki (not_lt.2 h)
      · by_cases hk0 : k.val = 0
        · refine Or.inl fun w hw => ?_
          obtain ⟨t, ht, ht'⟩ := (mem_cell _ _ _).1 (hW hw)
          rcases ht' with ⟨h0, htk⟩ | ⟨h1, -⟩
          · have : t = k := Fin.ext (by have := Fin.le_def.1 htk; omega)
            subst this
            exact absurd (by rwa [show w = (e t, 0) from Prod.ext ht h0] at hw) hvW
          · exact h1
        · refine Or.inr ⟨F, ⟨k.val - 1, by omega⟩, hP F subset_rfl, Or.inr ⟨rfl, show k.val - 1 < k.val by omega⟩,
            fun w hw => ?_⟩
          obtain ⟨t, ht, ht'⟩ := (mem_cell _ _ _).1 (hW hw)
          refine (mem_cell _ _ _).2 ⟨t, ht, ?_⟩
          rcases ht' with ⟨h0, htk⟩ | ⟨h1, hkt⟩
          · have htk' : t ≠ k := fun e' => hvW (by rw [e'] at ht; rwa [show w = (e k, 0) from Prod.ext ht h0] at hw)
            exact Or.inl ⟨h0, Fin.le_def.2 (by
              have := Fin.le_def.1 htk; have := Fin.val_ne_of_ne htk'; simp; omega)⟩
          · exact Or.inr ⟨h1, Fin.le_def.2 (by have := Fin.le_def.1 hkt; simp; omega)⟩
    · have hik' : i < k := lt_of_le_of_ne hik fun h => hvne (by rw [h])
      refine Or.inr (lower ⟨hfst, fun hsub => ?_⟩)
      obtain ⟨w, hw, hwk⟩ := Finset.mem_image.1 (hsub (he k))
      obtain ⟨t, ht, ht'⟩ := (mem_cell _ _ _).1 (hW hw)
      have := (F.orderEmbOfFin rfl).injective (ht.symm.trans hwk)
      subst this
      rcases ht' with ⟨-, h⟩ | ⟨h1, -⟩
      · exact absurd hik' (not_lt.2 h)
      · exact hvW (by rwa [show w = (e t, 1) from Prod.ext hwk h1] at hw)

/-! ### The cylinder `K × Δ[1]` and its cells -/

lemma vtx_chain {n : ℕ} (z : (Δ[N] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : ∀ w ∈ vtx z, ∀ w' ∈ vtx z, w ≤ w' ∨ w' ≤ w := by
  intro w hw w' hw'
  obtain ⟨k, rfl⟩ := (mem_vtx z w).1 hw
  obtain ⟨k', rfl⟩ := (mem_vtx z w').1 hw'
  rcases le_total k k' with h | h
  · exact Or.inl ((prodStdSimplex.objEquiv z).monotone h)
  · exact Or.inr ((prodStdSimplex.objEquiv z).monotone h)

lemma image_fst_vtx {n : ℕ} (z : (Δ[N] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    (vtx z).image Prod.fst = OrdJoin.vset z.1 := by
  rw [vtx, Finset.image_image]; rfl

variable (K : (Δ[N] : SSet.{u}).Subcomplex)

/-- `K × Δ[1]`. -/
abbrev cyl : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex := K.prod ⊤

lemma mem_K_of_cell {F : Finset (Fin (N + 1))} (hF : stdSimplex.face F ≤ K) {i : Fin F.card} {n : ℕ}
    {z : (Δ[N] ⊗ Δ[1] : SSet.{u}) _⦋n⦌} (hz : vtx z ⊆ cell F i) : z.1 ∈ K.obj _ :=
  hF _ ((OrdJoin.mem_face_iff_vset _ _).2 (by rw [← image_fst_vtx]; exact fst_subset_of_cell hz))

lemma range_cmap_le {F : Finset (Fin (N + 1))} (hF : stdSimplex.face F ≤ K) (i : Fin F.card) :
    Subcomplex.range (cmap.{u} F i) ≤ cyl K := by
  rintro ⟨⟨n⟩⟩ z hz
  exact ⟨mem_K_of_cell K hF ((mem_range_cmap F i z).1 hz), trivial⟩

/-- The cells: staircases of faces of `K`. -/
abbrev Cell := {c : Σ F : Finset (Fin (N + 1)), Fin F.card // stdSimplex.face c.1 ≤ K}

noncomputable instance : Fintype (Cell K) := by classical exact Subtype.fintype _

noncomputable instance : DecidableEq (Cell K) := Classical.decEq _

/-- The cell maps into `K × Δ[1]`. -/
noncomputable def gmap (c : Cell K) : Σ d, (Δ[d] : SSet.{u}) ⟶ ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  ⟨c.1.1.card, Subcomplex.lift (cmap c.1.1 c.1.2) (range_cmap_le K c.2 c.1.2)⟩

instance (c : Cell K) : Mono (gmap.{u} K c).2 := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  refine (mono_iff_injective _).2 fun w w' h => ?_
  have hc := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app (cmap.{u} c.1.1 c.1.2)).1
    (cmap_mono.{u} c.1.1 c.1.2) (op ⦋n⦌))
  exact hc (congrArg Subtype.val h)

lemma gmap_fst (c : Cell K) : (gmap.{u} K c).1 = c.1.1.card := rfl

/-- The rank `(|F|, i)`, lexicographically. -/
def rank (c : Cell K) : ℕ := c.1.1.card * (N + 2) + c.1.2

lemma card_le (F : Finset (Fin (N + 1))) : F.card ≤ N + 1 := by
  simpa using Finset.card_le_univ F

lemma lex_lt_iff (a b c d M : ℕ) (hc : c < M) (hd : d < M) :
    a * M + c < b * M + d ↔ a < b ∨ (a = b ∧ c < d) := by
  constructor
  · intro h
    rcases lt_trichotomy a b with hab | rfl | hab
    · exact Or.inl hab
    · exact Or.inr ⟨rfl, by omega⟩
    · have := Nat.mul_le_mul_right M (show b + 1 ≤ a by omega)
      rw [Nat.succ_mul] at this
      omega
  · rintro (hab | ⟨rfl, hcd⟩)
    · have := Nat.mul_le_mul_right M (show a + 1 ≤ b by omega)
      rw [Nat.succ_mul] at this
      omega
    · omega

lemma rank_lt_iff (c c' : Cell K) : rank K c' < rank K c ↔
    (c'.1.1.card < c.1.1.card ∨ (c'.1.1.card = c.1.1.card ∧ c'.1.2.val < c.1.2.val)) := by
  have h1 := c.1.2.2; have h2 := c'.1.2.2; have h3 := card_le c.1.1; have h4 := card_le c'.1.1
  exact lex_lt_iff _ _ _ _ _ (by omega) (by omega)

/-- The top layer `K × {1}` inside `K × Δ[1]`. -/
abbrev top₁ : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).Subcomplex :=
  (layer N 1).preimage (cyl K).ι

lemma mem_range_gmap (c : Cell K) {n : ℕ} (z : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋n⦌) :
    z ∈ (Subcomplex.range (gmap K c).2).obj _ ↔ vtx z.1 ⊆ cell c.1.1 c.1.2 := by
  rw [← mem_range_cmap]
  constructor
  · rintro ⟨w, rfl⟩; exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩

lemma mem_image_horn_gmap (c : Cell K) (l : Fin ((gmap K c).1 + 1)) {n : ℕ}
    (z : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) _⦋n⦌) :
    z ∈ ((horn (gmap K c).1 l).image (gmap K c).2).obj _ ↔ z.1 ∈ ((horn c.1.1.card l).image (cmap c.1.1 c.1.2)).obj _ := by
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  · rintro ⟨w, hw, e⟩; exact ⟨w, hw, Subtype.ext e⟩

lemma rightLift {E B : SSet.{u}} (q : E ⟶ B) (hq : rightFibrations q) {d : ℕ} (k : Fin (d + 1)) (hk : 0 < k)
    (a : (horn d k : SSet.{u}) ⟶ E) (b : (Δ[d] : SSet.{u}) ⟶ B) (w : a ≫ q = (horn d k).ι ≫ b) :
    ∃ l, (horn d k).ι ≫ l = a ∧ l ≫ q = b := by
  obtain _ | m := d
  · exact absurd hk (by simp [Fin.lt_def])
  · have : HasLiftingProperty (horn (m + 1) k).ι q := hq _ (rightHornInclusions.intro k hk)
    let sq : CommSq a (horn (m + 1) k).ι q b := ⟨w⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

lemma cyl_H1 : ∀ c ∈ (Finset.univ : Finset (Cell K)), ∀ (U : SimplexCategoryᵒᵖ)
    (z : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj U),
    z ∈ (Subcomplex.range (gmap K c).2).obj U →
      ((z ∈ (top₁ K).obj U ∨ ∃ c' ∈ (Finset.univ : Finset (Cell K)), rank K c' < rank K c ∧
          z ∈ (Subcomplex.range (gmap K c').2).obj U) ↔
        z ∈ ((horn (gmap K c).1 ⟨c.1.2.val + 1, by rw [gmap_fst]; have := c.1.2.2; omega⟩).image
          (gmap K c).2).obj U) := by
  rintro ⟨⟨F, i⟩, hF⟩ - ⟨⟨n⟩⟩ z hz
  rw [mem_range_gmap] at hz
  rw [mem_image_horn_gmap]
  dsimp only at hz
  refine Iff.trans ?_ (mem_image_horn_cmap F i ⟨i.val + 1, by omega⟩ z.1).symm
  rw [cemb_succ]
  change (z.1 ∈ (layer N 1).obj _ ∨ _) ↔ _
  rw [mem_layer, ← inc_cond F i _ hz (vtx_nonempty _) (vtx_chain _) (fun S => stdSimplex.face S ≤ K)
    (fun S hS => ((stdSimplex.face_le_face_iff _ _).2 hS).trans hF)]
  simp only [hz, true_and]
  constructor
  · rintro (h | ⟨c', -, hlt, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c'.1.1, c'.1.2, c'.2, (rank_lt_iff K ⟨⟨F, i⟩, hF⟩ c').1 hlt, (mem_range_gmap K c' z).1 h⟩
  · rintro (h | ⟨F', i', hF', hlt, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨⟨F', i'⟩, hF'⟩, Finset.mem_univ _, (rank_lt_iff K ⟨⟨F, i⟩, hF⟩ ⟨⟨F', i'⟩, hF'⟩).2 hlt,
        (mem_range_gmap K _ z).2 h⟩

lemma cyl_H2 : ∀ c ∈ (Finset.univ : Finset (Cell K)), ∀ c' ∈ (Finset.univ : Finset (Cell K)), rank K c' = rank K c →
    c' ≠ c → ∀ (U : SimplexCategoryᵒᵖ) (z : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}).obj U),
    z ∈ (Subcomplex.range (gmap K c).2).obj U → z ∈ (Subcomplex.range (gmap K c').2).obj U →
    z ∈ (top₁ K).obj U ∨ ∃ c'' ∈ (Finset.univ : Finset (Cell K)), rank K c'' < rank K c ∧
      z ∈ (Subcomplex.range (gmap K c'').2).obj U := by
  rintro ⟨⟨F, i⟩, hF⟩ - ⟨⟨F', i'⟩, hF'⟩ - hρ hne ⟨⟨n⟩⟩ z hz hz'
  rw [mem_range_gmap] at hz hz'
  dsimp only at hz hz'
  have h1 := i.2; have h2 := i'.2; have h3 := card_le F; have h4 := card_le F'
  have hc : F'.card = F.card ∧ i'.val = i.val := by
    unfold rank at hρ
    simp only at hρ
    have l1 := (lex_lt_iff F'.card F.card i'.val i.val (N + 2) (by omega) (by omega)).not.1 (by omega)
    have l2 := (lex_lt_iff F.card F'.card i.val i'.val (N + 2) (by omega) (by omega)).not.1 (by omega)
    push_neg at l1 l2
    omega
  have hFF : F' ≠ F := by
    rintro rfl
    exact hne (Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.ext hc.2))))
  have hsub : (vtx z.1).image Prod.fst ⊂ F := by
    refine ⟨fst_subset_of_cell hz, fun hsub => hFF ?_⟩
    have hF'F : F ⊆ F' := hsub.trans (fst_subset_of_cell hz')
    exact (Finset.eq_of_subset_of_card_le hF'F (by omega)).symm
  obtain ⟨i'', hi''⟩ := exists_cell (vtx z.1) (vtx_nonempty _) (vtx_chain _)
  exact Or.inr ⟨⟨⟨_, i''⟩, ((stdSimplex.face_le_face_iff _ _).2 hsub.subset).trans hF⟩, Finset.mem_univ _,
    (rank_lt_iff K ⟨⟨F, i⟩, hF⟩ _).2 (Or.inl (Finset.card_lt_card hsub)), (mem_range_gmap K _ z).2 hi''⟩

lemma cyl_dom_top :
    CellStage.dom (top₁ K) (gmap K) ((Finset.univ : Finset (Cell K)) : Set (Cell K)) = ⊤ := by
  ext ⟨⟨n⟩⟩ z
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  rw [CellStage.mem_dom]
  obtain ⟨i'', hi''⟩ := exists_cell (vtx z.1) (vtx_nonempty _) (vtx_chain _)
  have hK : stdSimplex.face ((vtx z.1).image Prod.fst) ≤ K := by
    rw [image_fst_vtx]; exact OrdJoin.face_image_le z.2.1
  exact Or.inr ⟨⟨⟨_, i''⟩, hK⟩, Finset.mem_coe.2 (Finset.mem_univ _), (mem_range_gmap K _ z).2 hi''⟩

/-- **Right-endpoint finite cylinder lifting** (subcomplex form): for a face complex `K ⊆ Δ[N]` and a
right fibration `q`, a map `H : K × Δ[1] → B` with a lift `u` of its restriction to `K × {1}` lifts,
extending `u`. -/
theorem cyl_lift {E B : SSet.{u}} (q : E ⟶ B) (hq : rightFibrations q)
    (H : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ B) (u : (top₁ K : SSet.{u}) ⟶ E)
    (hu : u ≫ q = (top₁ K).ι ≫ H) :
    ∃ L : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E, L ≫ q = H ∧ (top₁ K).ι ≫ L = u := by
  have hext := CellStage.stage q H (top₁ K) u (Finset.univ : Finset (Cell K)) (rank K) (gmap K)
    (fun c => ⟨c.1.2.val + 1, by rw [gmap_fst]; have := c.1.2.2; omega⟩) (cyl_H1 K) (cyl_H2 K) hu
    (fun c _ D _ φ _ _ hD => rightLift q hq _ (Fin.lt_def.2 (by simp)) _ _
      (by rw [Category.assoc, ‹φ ≫ q = D.ι ≫ H›, ← Category.assoc]; rfl))
  obtain ⟨hle, φ, hφ, hr⟩ := hext
  have htop := cyl_dom_top K
  refine ⟨(Subcomplex.topIso _).inv ≫ Subcomplex.homOfLE htop.ge ≫ φ, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hφ, ← Category.assoc (Subcomplex.homOfLE _), Subcomplex.homOfLE_ι,
      ← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]
  · rw [← Category.assoc, ← Category.assoc, ← hr]
    congr 1

/-! ### The literal form with `K` as a simplicial set -/

/-- `K × Δ[1] ⊆ Δ[N] × Δ[1]` to `K ⊗ Δ[1]`. -/
noncomputable def cylHom : ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (K : SSet.{u}) ⊗ Δ[1] :=
  lift (Subcomplex.lift ((cyl K).ι ≫ fst _ _) (by rintro U _ ⟨z, rfl⟩; exact z.2.1)) ((cyl K).ι ≫ snd _ _)

/-- `K ⊗ Δ[1]` to `K × Δ[1] ⊆ Δ[N] × Δ[1]`. -/
noncomputable def cylInv : (K : SSet.{u}) ⊗ Δ[1] ⟶ ((cyl K : (Δ[N] ⊗ Δ[1] : SSet.{u}).Subcomplex) : SSet.{u}) :=
  Subcomplex.lift (K.ι ▷ Δ[1]) (by rintro U _ ⟨z, rfl⟩; exact ⟨z.1.2, trivial⟩)

lemma cylInv_cylHom : cylInv K ≫ cylHom K = 𝟙 _ := by
  ext U ⟨a, b⟩ <;> rfl

/-- The final endpoint `1 : K → Δ[1]`. -/
noncomputable def end₁ : (K : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.const 1 1 _)

@[reassoc]
lemma top₁_cylHom : (top₁ K).ι ≫ cylHom K ≫ fst _ _ ≫ lift (𝟙 _) (end₁ K) = (top₁ K).ι ≫ cylHom K := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lift_fst, Category.comp_id]
  · simp only [Category.assoc, lift_snd]
    ext ⟨⟨n⟩⟩ z t
    have hz := (mem_layer 1 z.1.1).1 z.2
    exact congrArg Fin.val (hz _ ((mem_vtx z.1.1 _).2 ⟨t, rfl⟩)).symm

/-- **Right-endpoint finite cylinder lifting.** For a face complex `K ⊆ Δ[N]`, a right fibration
`q : E → B`, a map `H : K × Δ[1] → B` and a lift `u : K → E` of `H(-, 1)`, there is a lift
`H̃ : K × Δ[1] → E` over `H` with `H̃(-, 1) = u`. -/
theorem rightEndpoint_lift {E B : SSet.{u}} (q : E ⟶ B) (hq : rightFibrations q)
    (H : (K : SSet.{u}) ⊗ Δ[1] ⟶ B) (u : (K : SSet.{u}) ⟶ E) (hu : u ≫ q = lift (𝟙 _) (end₁ K) ≫ H) :
    ∃ Ht : (K : SSet.{u}) ⊗ Δ[1] ⟶ E, Ht ≫ q = H ∧ lift (𝟙 _) (end₁ K) ≫ Ht = u := by
  obtain ⟨L, hL₁, hL₂⟩ := cyl_lift K q hq (cylHom K ≫ H) ((top₁ K).ι ≫ cylHom K ≫ fst _ _ ≫ u) (by
    rw [Category.assoc, Category.assoc, Category.assoc, hu, top₁_cylHom_assoc])
  have hs : Subcomplex.range (lift (𝟙 _) (end₁ K) ≫ cylInv K) ≤ top₁ K := by
    rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
    show ((cyl K).ι.app _ _) ∈ (layer N 1).obj _
    rw [mem_layer]
    intro w hw
    obtain ⟨t, rfl⟩ := (mem_vtx _ w).1 hw
    rfl
  let sec : (K : SSet.{u}) ⟶ (top₁ K : SSet.{u}) := Subcomplex.lift _ hs
  have hsec : sec ≫ (top₁ K).ι = lift (𝟙 _) (end₁ K) ≫ cylInv K := rfl
  refine ⟨cylInv K ≫ L, ?_, ?_⟩
  · rw [Category.assoc, hL₁, ← Category.assoc, cylInv_cylHom, Category.id_comp]
  · rw [← Category.assoc, ← hsec, Category.assoc, hL₂, ← Category.assoc, hsec, Category.assoc,
      ← Category.assoc (cylInv K), cylInv_cylHom, Category.id_comp, ← Category.assoc, lift_fst, Category.id_comp]

end RightCyl

end StableAdams.SectionedFibrationClassification
