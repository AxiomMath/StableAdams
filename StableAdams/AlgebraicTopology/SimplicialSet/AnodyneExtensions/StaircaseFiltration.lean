module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Staircase filtrations of `Δ[m] × Δ[1]`

`P_i ⊆ Δ[m] × Δ[1]` is the image of the simplex with vertices
`(0,0), …, (i,0), (i,1), …, (m,1)`. These are embedded `(m+1)`-simplices covering the prism, and for
`i < j` they meet in the face on `(0,0), …, (i,0), (j,1), …, (m,1)`. Starting from
`S_m ∪ (Δ[m] × {1})`, `S_m = ∂Δ[m] × Δ[1]`, and adjoining `P_0, …, P_m`, each `P_i` meets the old
subcomplex in its horn `Λ^{i+1}[m+1]` (missing facet deletes `(i,1)`); starting from
`S_m ∪ (Δ[m] × {0})` and adjoining `P_m, …, P_0`, in `Λ^i[m+1]` (missing facet deletes `(i,0)`).
Each step is a pushout of the horn inclusion. `m = 0` is included (`S_0 = ∅`).
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

namespace StableAdams.SectionedFibrationClassification

namespace Staircase

universe u

open SSet

variable {m : ℕ}

/-! ### The staircase chains -/

/-- The `k`-th vertex of the `i`-th staircase simplex. -/
def chainFun (i : Fin (m + 1)) (k : Fin (m + 2)) : Fin (m + 1) × Fin 2 :=
  if h : k.val ≤ i.val then (⟨k, by have := i.2; omega⟩, 0) else (⟨k - 1, by have := k.2; omega⟩, 1)

lemma chainFun_of_le (i : Fin (m + 1)) (k : Fin (m + 2)) (h : k.val ≤ i.val) :
    chainFun i k = (⟨k, by have := i.2; omega⟩, 0) := by simp [chainFun, h]

lemma chainFun_of_lt (i : Fin (m + 1)) (k : Fin (m + 2)) (h : i.val < k.val) :
    chainFun i k = (⟨k - 1, by have := k.2; omega⟩, 1) := by simp [chainFun, show ¬ k.val ≤ i.val by omega]

lemma chainFun_strictMono (i : Fin (m + 1)) : StrictMono (chainFun i) := by
  intro k k' h
  have h' : k.val < k'.val := h
  rw [Prod.lt_iff]
  by_cases h1 : k.val ≤ i.val <;> by_cases h2 : k'.val ≤ i.val
  · rw [chainFun_of_le _ _ h1, chainFun_of_le _ _ h2]
    exact Or.inl ⟨show k.val < k'.val from h', le_rfl⟩
  · rw [chainFun_of_le _ _ h1, chainFun_of_lt _ _ (by omega)]
    exact Or.inr ⟨show k.val ≤ k'.val - 1 by omega, show (0 : Fin 2) < 1 by decide⟩
  · omega
  · rw [chainFun_of_lt _ _ (by omega), chainFun_of_lt _ _ (by omega)]
    exact Or.inl ⟨show k.val - 1 < k'.val - 1 by omega, le_rfl⟩

/-- The `i`-th staircase chain, an order embedding `[m + 1] ↪ [m] × [1]`. -/
noncomputable def chain (i : Fin (m + 1)) : Fin (m + 2) ↪o Fin (m + 1) × Fin 2 :=
  OrderEmbedding.ofStrictMono _ (chainFun_strictMono i)

lemma chain_apply (i : Fin (m + 1)) (k : Fin (m + 2)) : chain i k = chainFun i k := rfl

/-- The vertices of `P_i`. -/
noncomputable def Vert (i : Fin (m + 1)) : Finset (Fin (m + 1) × Fin 2) := Finset.univ.image (chain i)

lemma mem_Vert (i : Fin (m + 1)) (w : Fin (m + 1) × Fin 2) :
    w ∈ Vert i ↔ (w.2 = 0 ∧ w.1 ≤ i) ∨ (w.2 = 1 ∧ i ≤ w.1) := by
  simp only [Vert, Finset.mem_image, Finset.mem_univ, true_and, chain_apply]
  constructor
  · rintro ⟨k, rfl⟩
    by_cases h : k.val ≤ i.val
    · rw [chainFun_of_le _ _ h]; exact Or.inl ⟨rfl, show k.val ≤ i.val from h⟩
    · rw [chainFun_of_lt _ _ (by omega)]; exact Or.inr ⟨rfl, show i.val ≤ k.val - 1 by omega⟩
  · rintro (⟨h2, h1⟩ | ⟨h2, h1⟩)
    · have h1' : w.1.val ≤ i.val := h1
      refine ⟨⟨w.1, by omega⟩, ?_⟩
      rw [chainFun_of_le _ _ h1']
      exact Prod.ext rfl h2.symm
    · have h1' : i.val ≤ w.1.val := h1
      refine ⟨⟨w.1 + 1, by omega⟩, ?_⟩
      rw [chainFun_of_lt _ _ (by simp; omega)]
      exact Prod.ext (Fin.ext (by simp)) h2.symm

lemma chain_castSucc (i : Fin (m + 1)) : chain i i.castSucc = (i, 0) := by
  rw [chain_apply, chainFun_of_le _ _ (by simp)]; rfl

/-! ### Vertex sets of simplices of the prism -/

/-- The vertex set of a simplex of `Δ[m] × Δ[1]`. -/
noncomputable def vtx {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : Finset (Fin (m + 1) × Fin 2) :=
  Finset.univ.image (prodStdSimplex.objEquiv z)

lemma mem_vtx {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) (w : Fin (m + 1) × Fin 2) :
    w ∈ vtx z ↔ ∃ k, prodStdSimplex.objEquiv z k = w := by
  simp [vtx]

lemma vtx_nonempty {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : (vtx z).Nonempty :=
  Finset.image_nonempty.2 Finset.univ_nonempty

/-- The map `Δ[m + 1] → Δ[m] × Δ[1]` of the `i`-th staircase simplex. -/
noncomputable def Pmap (i : Fin (m + 1)) : (Δ[m + 1] : SSet.{u}) ⟶ Δ[m] ⊗ Δ[1] :=
  yonedaEquiv.symm (prodStdSimplex.objEquiv.symm (chain i).toOrderHom)

lemma objEquiv_Pmap (i : Fin (m + 1)) {n : ℕ} (w : (Δ[m + 1] : SSet.{u}) _⦋n⦌) :
    prodStdSimplex.objEquiv ((Pmap i).app _ w) = (chain i).toOrderHom.comp (stdSimplex.objEquiv w).toOrderHom :=
  rfl

lemma vtx_Pmap (i : Fin (m + 1)) {n : ℕ} (w : (Δ[m + 1] : SSet.{u}) _⦋n⦌) :
    vtx ((Pmap i).app _ w) = (Finset.univ.image (stdSimplex.objEquiv w).toOrderHom).image (chain i) := by
  rw [vtx, objEquiv_Pmap, Finset.image_image]; rfl

lemma Pmap_app_injective (i : Fin (m + 1)) (n : ℕ) :
    Function.Injective ((Pmap.{u} i).app (op ⦋n⦌)) := by
  intro w w' h
  apply stdSimplex.objEquiv.injective
  ext k : 3
  have := congrArg (fun z => prodStdSimplex.objEquiv z k) h
  simp only [objEquiv_Pmap] at this
  exact (chain i).injective this

/-- `z` lies in `P_i` iff its vertices are vertices of `P_i`. -/
lemma mem_range_Pmap (i : Fin (m + 1)) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ (Subcomplex.range (Pmap i)).obj _ ↔ vtx z ⊆ Vert i := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [vtx_Pmap]
    intro v hv
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro h
    have hex : ∀ k, ∃ a, chain i a = prodStdSimplex.objEquiv z k := fun k => by
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (h ((mem_vtx z _).2 ⟨k, rfl⟩))
      exact ⟨a, ha⟩
    choose g hg using hex
    have hmono : Monotone g := fun k k' hkk' =>
      (chain i).le_iff_le.1 (by rw [hg, hg]; exact (prodStdSimplex.objEquiv z).monotone hkk')
    refine ⟨stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨g, hmono⟩), ?_⟩
    apply prodStdSimplex.objEquiv.injective
    rw [objEquiv_Pmap, Equiv.apply_symm_apply]
    refine OrderHom.ext _ _ (funext fun k => ?_)
    exact hg k

lemma mem_image_horn (i : Fin (m + 1)) (l : Fin (m + 2)) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ ((horn (m + 1) l).image (Pmap i)).obj _ ↔ vtx z ⊆ Vert i ∧ ∃ k ≠ l, chain i k ∉ vtx z := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨(mem_range_Pmap i _).1 ⟨w, rfl⟩, ?_⟩
    obtain ⟨k, hk, hkw⟩ := (mem_horn_iff_notMem_range (d := n) w l).1 hw
    refine ⟨k, hk, fun h => hkw ?_⟩
    rw [vtx_Pmap] at h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.1 h
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨t, (chain i).injective e⟩
  · rintro ⟨hz, k, hk, hkz⟩
    obtain ⟨w, rfl⟩ := (mem_range_Pmap i z).2 hz
    refine ⟨w, ?_, rfl⟩
    rw [mem_horn_iff_notMem_range (d := n)]
    refine ⟨k, hk, fun ⟨t, ht⟩ => hkz ?_⟩
    rw [vtx_Pmap]
    exact Finset.mem_image.2 ⟨k, Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩, rfl⟩

/-- The side `S_m = ∂Δ[m] × Δ[1]`. -/
abbrev side (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex := (boundary m).prod ⊤

lemma mem_side {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ (side.{u} m).obj _ ↔ ∃ c : Fin (m + 1), ∀ w ∈ vtx z, w.1 ≠ c := by
  change z.1 ∈ (boundary m).obj _ ∧ z.2 ∈ (⊤ : (Δ[1] : SSet.{u}).Subcomplex).obj _ ↔ _
  rw [mem_boundary_iff_notMem_range]
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, and_true]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, fun w hw e => hc ?_⟩
    obtain ⟨k, rfl⟩ := (mem_vtx z w).1 hw
    exact ⟨k, e⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, fun ⟨k, hk⟩ => hc _ ((mem_vtx z _).2 ⟨k, rfl⟩) hk⟩

/-- The layer `Δ[m] × {e}`. -/
abbrev layer (m : ℕ) (e : Fin 2) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  (⊤ : (Δ[m] : SSet.{u}).Subcomplex).prod (stdSimplex.face {e})

lemma mem_layer (e : Fin 2) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ (layer.{u} m e).obj _ ↔ ∀ w ∈ vtx z, w.2 = e := by
  change z.1 ∈ (⊤ : (Δ[m] : SSet.{u}).Subcomplex).obj _ ∧ z.2 ∈ (stdSimplex.face {e}).obj _ ↔ _
  rw [stdSimplex.mem_face_iff]
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h w hw
    obtain ⟨k, rfl⟩ := (mem_vtx z w).1 hw
    exact h k
  · intro h k
    exact h _ ((mem_vtx z _).2 ⟨k, rfl⟩)

/-! ### Vertex combinatorics -/

lemma fin2_cases (e : Fin 2) : e = 0 ∨ e = 1 := by fin_cases e <;> simp

lemma exists_ne_iff (i : Fin (m + 1)) (l : Fin (m + 2)) (W : Finset (Fin (m + 1) × Fin 2)) :
    (∃ k ≠ l, chain i k ∉ W) ↔ ∃ v ∈ Vert i, v ≠ chain i l ∧ v ∉ W := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact ⟨chain i k, Finset.mem_image_of_mem _ (Finset.mem_univ _), fun e => hk ((chain i).injective e), h⟩
  · rintro ⟨v, hv, hvl, h⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨k, fun e => hvl (e ▸ rfl), h⟩

/-- The decreasing attachment: `P_i` meets the old subcomplex in `Λ^i`. -/
lemma dec_comb (i : Fin (m + 1)) (W : Finset (Fin (m + 1) × Fin 2)) (hW : W ⊆ Vert i) :
    ((∃ c : Fin (m + 1), ∀ w ∈ W, w.1 ≠ c) ∨ (∀ w ∈ W, w.2 = 0) ∨ ∃ l, i < l ∧ W ⊆ Vert l) ↔
      ∃ v ∈ Vert i, v ≠ (i, 0) ∧ v ∉ W := by
  have hi1 : (i, (1 : Fin 2)) ∈ Vert i := (mem_Vert _ _).2 (Or.inr ⟨rfl, le_rfl⟩)
  have hne1 : (i, (1 : Fin 2)) ≠ (i, 0) := fun e => by simpa using congrArg Prod.snd e
  constructor
  · rintro (⟨c, hc⟩ | h0 | ⟨l, hl, hWl⟩)
    · rcases lt_trichotomy c i with hci | rfl | hci
      · exact ⟨(c, 0), (mem_Vert _ _).2 (Or.inl ⟨rfl, hci.le⟩), fun e => hci.ne (congrArg Prod.fst e),
          fun h => hc _ h rfl⟩
      · exact ⟨_, hi1, hne1, fun h => hc _ h rfl⟩
      · exact ⟨(c, 1), (mem_Vert _ _).2 (Or.inr ⟨rfl, hci.le⟩), fun e => by simpa using congrArg Prod.snd e,
          fun h => hc _ h rfl⟩
    · exact ⟨_, hi1, hne1, fun h => by simpa using h0 _ h⟩
    · refine ⟨_, hi1, hne1, fun h => ?_⟩
      rcases (mem_Vert _ _).1 (hWl h) with ⟨h', -⟩ | ⟨-, h'⟩
      · simp at h'
      · exact absurd hl (not_lt.2 h')
  · rintro ⟨⟨a, e⟩, hv, hvne, hvW⟩
    rcases (mem_Vert _ _).1 hv with ⟨he, ha⟩ | ⟨he, ha⟩
    · simp only at he ha
      subst he
      have hai : a < i := lt_of_le_of_ne ha fun h => hvne (by rw [h])
      refine Or.inl ⟨a, fun ⟨b, f⟩ hw hb => ?_⟩
      simp only at hb
      subst hb
      rcases (mem_Vert _ _).1 (hW hw) with ⟨hf, -⟩ | ⟨-, hf⟩
      · exact hvW (by simp only at hf; rwa [hf] at hw)
      · exact absurd hai (not_lt.2 hf)
    · simp only at he ha
      subst he
      rcases ha.lt_or_eq with ha | rfl
      · refine Or.inl ⟨a, fun ⟨b, f⟩ hw hb => ?_⟩
        simp only at hb
        subst hb
        rcases (mem_Vert _ _).1 (hW hw) with ⟨-, hf⟩ | ⟨hf, -⟩
        · exact absurd ha (not_lt.2 hf)
        · exact hvW (by simp only at hf; rwa [hf] at hw)
      · by_cases hm : i.val = m
        · refine Or.inr (Or.inl fun ⟨b, f⟩ hw => ?_)
          rcases (mem_Vert _ _).1 (hW hw) with ⟨hf, -⟩ | ⟨hf, hb⟩
          · exact hf
          · simp only at hf hb
            have : b = i := Fin.ext (by have := Fin.le_def.1 hb; have := b.2; omega)
            subst hf this
            exact absurd hw hvW
        · refine Or.inr (Or.inr ⟨⟨i.val + 1, by have := i.2; omega⟩, Fin.lt_def.2 (by simp), fun ⟨b, f⟩ hw => ?_⟩)
          rcases (mem_Vert _ _).1 (hW hw) with ⟨hf, hb⟩ | ⟨hf, hb⟩
          · simp only at hf hb
            have := Fin.le_def.1 hb
            exact (mem_Vert _ _).2 (Or.inl ⟨hf, Fin.le_def.2 (by simp; omega)⟩)
          · simp only at hf hb
            have hba : b ≠ i := fun hba => by subst hf hba; exact hvW hw
            have := Fin.le_def.1 hb
            have := Fin.val_ne_of_ne hba
            exact (mem_Vert _ _).2 (Or.inr ⟨hf, Fin.le_def.2 (by simp; omega)⟩)

/-! ### The staircase simplices cover the prism and meet in faces -/

instance (i : Fin (m + 1)) : Mono (Pmap.{u} i) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨n⟩⟩
  exact (mono_iff_injective _).2 (Pmap_app_injective i n)

/-- Every simplex of the prism lies in some staircase simplex. -/
lemma exists_Vert {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) : ∃ i, vtx z ⊆ Vert i := by
  classical
  have hcmp : ∀ w ∈ vtx z, ∀ w' ∈ vtx z, w ≤ w' ∨ w' ≤ w := by
    intro w hw w' hw'
    obtain ⟨k, rfl⟩ := (mem_vtx z w).1 hw
    obtain ⟨k', rfl⟩ := (mem_vtx z w').1 hw'
    rcases le_total k k' with h | h
    · exact Or.inl ((prodStdSimplex.objEquiv z).monotone h)
    · exact Or.inr ((prodStdSimplex.objEquiv z).monotone h)
  let L := ((vtx z).filter fun w => w.2 = 0).image Prod.fst
  by_cases hL : L.Nonempty
  · refine ⟨L.max' hL, fun w hw => (mem_Vert _ _).2 ?_⟩
    rcases fin2_cases w.2 with h0 | h1
    · exact Or.inl ⟨h0, L.le_max' _ (Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, h0⟩, rfl⟩)⟩
    · refine Or.inr ⟨h1, ?_⟩
      obtain ⟨w', hw', he⟩ := Finset.mem_image.1 (L.max'_mem hL)
      obtain ⟨hw'z, hw'0⟩ := Finset.mem_filter.1 hw'
      rw [← he]
      rcases hcmp w' hw'z w hw with h | h
      · exact h.1
      · exact absurd (h.2) (by rw [h1, hw'0]; decide)
  · refine ⟨0, fun w hw => (mem_Vert _ _).2 (Or.inr ⟨?_, Fin.zero_le _⟩)⟩
    rcases fin2_cases w.2 with h0 | h1
    · exact absurd ⟨w.1, Finset.mem_image.2 ⟨w, Finset.mem_filter.2 ⟨hw, h0⟩, rfl⟩⟩ hL
    · exact h1

/-- **The staircase simplices cover `Δ[m] × Δ[1]`.** -/
theorem iSup_range_Pmap : ⨆ i : Fin (m + 1), Subcomplex.range (Pmap.{u} i) = ⊤ := by
  ext ⟨⟨n⟩⟩ z
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  obtain ⟨i, hi⟩ := exists_Vert z
  exact ⟨i, (mem_range_Pmap i z).2 hi⟩

/-! ### The two filtrations -/

/-- The decreasing filtration before adjoining `P_i`: `S_m ∪ (Δ[m] × {0}) ∪ ⋃_{l > i} P_l`. -/
noncomputable def Ddec (i : Fin (m + 1)) : (Δ[m] ⊗ Δ[1] : SSet.{u}).Subcomplex :=
  side m ⊔ layer m 0 ⊔ ⨆ (l : Fin (m + 1)) (_ : i < l), Subcomplex.range (Pmap l)

lemma mem_Ddec (i : Fin (m + 1)) {n : ℕ} (z : (Δ[m] ⊗ Δ[1] : SSet.{u}) _⦋n⦌) :
    z ∈ (Ddec.{u} i).obj _ ↔ (∃ c : Fin (m + 1), ∀ w ∈ vtx z, w.1 ≠ c) ∨ (∀ w ∈ vtx z, w.2 = 0) ∨
      ∃ l, i < l ∧ vtx z ⊆ Vert l := by
  change (z ∈ (side m).obj _ ∨ z ∈ (layer m 0).obj _) ∨
    z ∈ (⨆ (l : Fin (m + 1)) (_ : i < l), Subcomplex.range (Pmap l)).obj _ ↔ _
  rw [mem_side, mem_layer, or_assoc]
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop, mem_range_Pmap]

/-- **Decreasing order**: `P_i` meets `S_m ∪ (Δ[m] × {0}) ∪ ⋃_{l > i} P_l` exactly in its horn
`Λ^i[m+1]`; the missing facet deletes `(i,0)`. -/
theorem Ddec_inf (i : Fin (m + 1)) :
    Ddec.{u} i ⊓ Subcomplex.range (Pmap i) = (horn (m + 1) i.castSucc).image (Pmap i) := by
  ext ⟨⟨n⟩⟩ z
  change z ∈ (Ddec i).obj _ ∧ z ∈ (Subcomplex.range (Pmap i)).obj _ ↔ _
  rw [mem_Ddec, mem_range_Pmap, mem_image_horn, exists_ne_iff, chain_castSucc]
  constructor
  · rintro ⟨h, hW⟩; exact ⟨hW, (dec_comb i _ hW).1 h⟩
  · rintro ⟨hW, h⟩; exact ⟨(dec_comb i _ hW).2 h, hW⟩

/-! ### Each step is a pushout of the horn inclusion -/

/-- Attaching a simplex along a horn that is its exact intersection with `D` is a pushout. -/
theorem isPushout_of_inf {X : SSet.{u}} (D : X.Subcomplex) {d : ℕ} (g : (Δ[d] : SSet.{u}) ⟶ X) [Mono g]
    (H : (Δ[d] : SSet.{u}).Subcomplex) (h : D ⊓ Subcomplex.range g = H.image g) :
    ∃ (hD : Subcomplex.range (H.ι ≫ g) ≤ D) (hS : Subcomplex.range g ≤ D ⊔ Subcomplex.range g),
      IsPushout (Subcomplex.lift (H.ι ≫ g) hD) H.ι
        (Subcomplex.homOfLE (le_sup_left : D ≤ D ⊔ Subcomplex.range g)) (Subcomplex.lift g hS) := by
  let I := D ⊓ Subcomplex.range g
  have hle : Subcomplex.range (H.ι ≫ g) ≤ I := by
    rintro U _ ⟨x, rfl⟩
    have : (H.ι ≫ g).app U x ∈ (H.image g).obj U := ⟨x.1, x.2, rfl⟩
    rwa [← h] at this
  let φ : (H : SSet.{u}) ⟶ (I : SSet.{u}) := Subcomplex.lift (H.ι ≫ g) hle
  have hinj : ∀ U, Function.Injective (g.app U) := fun U =>
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance U)
  have : IsIso φ := by
    have : ∀ U, IsIso (φ.app U) := fun U =>
      (isIso_iff_bijective _).2 ⟨fun x y e => Subtype.ext (hinj U (congrArg Subtype.val e)), fun z => by
        have hz : z.1 ∈ (H.image g).obj U := by rw [← h]; exact z.2
        obtain ⟨x, hx, e⟩ := hz
        exact ⟨⟨x, hx⟩, Subtype.ext e⟩⟩
    exact NatIso.isIso_of_isIso_app _
  let sq : Subcomplex.BicartSq I D (Subcomplex.range g) (D ⊔ Subcomplex.range g) := { sup_eq := rfl, inf_eq := rfl }
  refine ⟨hle.trans inf_le_left, le_sup_right, ?_⟩
  refine sq.isPushout.of_iso (asIso φ).symm (Iso.refl _) (asIso (Subcomplex.toRange g)).symm (Iso.refl _)
    ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp, ← cancel_mono D.ι]
    rfl
  · rw [Iso.symm_hom, Iso.symm_hom, asIso_inv, asIso_inv, IsIso.eq_inv_comp, ← Category.assoc,
      IsIso.comp_inv_eq, ← cancel_mono (Subcomplex.range g).ι]
    rfl
  · simp
  · rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, asIso_inv, IsIso.eq_inv_comp,
      ← cancel_mono (D ⊔ Subcomplex.range g).ι]
    rfl

/-! ### The filtrations exhaust the prism -/

lemma Ddec_sup (i : Fin (m + 1)) (hi : 0 < i.val) :
    Ddec.{u} i ⊔ Subcomplex.range (Pmap i) = Ddec ⟨i - 1, by omega⟩ := by
  ext ⟨⟨n⟩⟩ z
  change z ∈ (Ddec i).obj _ ∨ z ∈ (Subcomplex.range (Pmap i)).obj _ ↔ _
  rw [mem_Ddec, mem_Ddec, mem_range_Pmap]
  constructor
  · rintro ((h | h | ⟨l, hl, h⟩) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨l, Fin.lt_def.2 (by have := Fin.lt_def.1 hl; simp; omega), h⟩)
    · exact Or.inr (Or.inr ⟨i, Fin.lt_def.2 (show i.val - 1 < i.val by omega), h⟩)
  · rintro (h | h | ⟨l, hl, h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (Or.inl h))
    · have hl' : i.val - 1 < l.val := Fin.lt_def.1 hl
      by_cases hli : i.val < l.val
      · exact Or.inl (Or.inr (Or.inr ⟨l, Fin.lt_def.2 hli, h⟩))
      · exact Or.inr (by rwa [show l = i from Fin.ext (by omega)] at h)

lemma Ddec_zero_sup : Ddec.{u} (0 : Fin (m + 1)) ⊔ Subcomplex.range (Pmap 0) = ⊤ := by
  refine top_le_iff.1 (le_trans (le_of_eq iSup_range_Pmap.symm) (iSup_le fun l => ?_))
  rcases (Fin.zero_le l).lt_or_eq with hl | rfl
  · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le l hl le_rfl))
  · exact le_sup_right

end Staircase

end StableAdams.SectionedFibrationClassification
