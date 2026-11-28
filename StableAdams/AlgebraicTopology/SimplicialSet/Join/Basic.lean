module

public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Finite ordered joins of face complexes

For face complexes `A ⊆ Δ[r]` and `K ⊆ Δ[m]` the join `A ⋆ K ⊆ Δ[r + 1 + m]` consists of the
simplices whose prefix vertices (those `< r + 1`) span a face of `A` and whose suffix vertices
(`r + 1 + j`) span a face of `K`; an empty part imposes no condition. For a monotone
`g : [p] → [r]`, `g ⋆ id : [p + 1 + m] → [r + 1 + m]` applies `g` on the prefix and fixes the suffix.
-/

open CategoryTheory Simplicial Opposite SimplexCategory

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex Finset

variable {p q r m : ℕ}

/-! ### Vertices and the ordinal join of maps -/

/-- The prefix vertex `i`. -/
def pre (m : ℕ) (i : Fin (r + 1)) : Fin (r + 1 + m + 1) := ⟨i, by omega⟩

/-- The suffix vertex `r + 1 + j`. -/
def suf (r : ℕ) (j : Fin (m + 1)) : Fin (r + 1 + m + 1) := ⟨r + 1 + j, by omega⟩

lemma pre_ne_suf (i : Fin (r + 1)) (j : Fin (m + 1)) : pre m i ≠ suf r j := by
  intro h; have := congrArg Fin.val h; simp [pre, suf] at this; omega

lemma pre_injective : Function.Injective (pre (r := r) m) := fun i i' h => by
  have := congrArg Fin.val h; simp [pre] at this; exact Fin.ext this

lemma suf_injective : Function.Injective (suf (m := m) r) := fun j j' h => by
  have := congrArg Fin.val h; simp [suf] at this; exact Fin.ext this

/-- The underlying function of `g ⋆ id`. -/
def joinFun (m : ℕ) (g : Fin (p + 1) → Fin (r + 1)) (v : Fin (p + 1 + m + 1)) : Fin (r + 1 + m + 1) :=
  if h : v.val < p + 1 then pre m (g ⟨v, h⟩) else suf r ⟨v - (p + 1), by omega⟩

lemma joinFun_pre (g : Fin (p + 1) → Fin (r + 1)) (i : Fin (p + 1)) :
    joinFun m g (pre m i) = pre m (g i) := by
  simp [joinFun, pre, i.2]

lemma joinFun_suf (g : Fin (p + 1) → Fin (r + 1)) (j : Fin (m + 1)) :
    joinFun m g (suf p j) = suf r j := by
  simp [joinFun, suf]

lemma joinFun_monotone {g : Fin (p + 1) → Fin (r + 1)} (hg : Monotone g) : Monotone (joinFun m g) := by
  intro v w hvw
  have hvw' : v.val ≤ w.val := hvw
  unfold joinFun
  split_ifs with h1 h2 h2
  · have := hg (show (⟨v, h1⟩ : Fin (p + 1)) ≤ ⟨w, h2⟩ from hvw')
    exact show (g ⟨v, h1⟩).val ≤ (g ⟨w, h2⟩).val from this
  · show (g ⟨v, h1⟩).val ≤ r + 1 + (w.val - (p + 1)); have := (g ⟨v, h1⟩).2; omega
  · omega
  · show r + 1 + (v.val - (p + 1)) ≤ r + 1 + (w.val - (p + 1)); omega

/-- `g ⋆ id : [p + 1 + m] → [r + 1 + m]`. -/
def joinHom (m : ℕ) (g : ⦋p⦌ ⟶ ⦋r⦌) : ⦋p + 1 + m⦌ ⟶ ⦋r + 1 + m⦌ :=
  Hom.mk ⟨joinFun m g.toOrderHom, joinFun_monotone g.toOrderHom.monotone⟩

lemma joinHom_apply (g : ⦋p⦌ ⟶ ⦋r⦌) (v : Fin (p + 1 + m + 1)) :
    (joinHom m g).toOrderHom v = joinFun m g.toOrderHom v := rfl

lemma joinFun_eq_iff_pre (g : Fin (p + 1) → Fin (r + 1)) (v : Fin (p + 1 + m + 1)) (i : Fin (r + 1)) :
    joinFun m g v = pre m i ↔ ∃ i' : Fin (p + 1), v = pre m i' ∧ g i' = i := by
  unfold joinFun
  split_ifs with h
  · refine ⟨fun e => ⟨⟨v, h⟩, Fin.ext rfl, pre_injective e⟩, ?_⟩
    rintro ⟨i', rfl, rfl⟩; rfl
  · refine ⟨fun e => absurd e.symm (pre_ne_suf _ _), ?_⟩
    rintro ⟨i', rfl, -⟩; simp [pre] at h

lemma joinFun_eq_iff_suf (g : Fin (p + 1) → Fin (r + 1)) (v : Fin (p + 1 + m + 1)) (j : Fin (m + 1)) :
    joinFun m g v = suf r j ↔ v = suf p j := by
  unfold joinFun
  split_ifs with h
  · refine ⟨fun e => absurd e (pre_ne_suf _ _), ?_⟩
    rintro rfl; simp [suf] at h
  · constructor
    · intro e
      have := congrArg Fin.val e; simp [suf] at this
      exact Fin.ext (by simp [suf]; omega)
    · rintro rfl; exact Fin.ext (by simp [suf])

lemma joinHom_comp (g : ⦋p⦌ ⟶ ⦋q⦌) (h : ⦋q⦌ ⟶ ⦋r⦌) :
    joinHom m g ≫ joinHom m h = joinHom m (g ≫ h) := by
  ext v : 3
  change joinFun m h.toOrderHom (joinFun m g.toOrderHom v) = joinFun m (g ≫ h).toOrderHom v
  unfold joinFun
  by_cases hv : v.val < p + 1
  · simp only [hv, dite_true, pre, Fin.is_lt, dite_true]
    rfl
  · simp only [hv, dite_false, suf]
    rw [dite_eq_right (by simp)]
    exact Fin.ext (by simp only; omega)

lemma joinHom_id : joinHom m (𝟙 ⦋p⦌) = 𝟙 _ := by
  ext v : 3
  change joinFun m id v = v
  unfold joinFun
  split_ifs with h
  · rfl
  · exact Fin.ext (by simp [suf]; omega)

/-- The prefix face `[r] → [r + 1 + m]`. -/
def preHom (m : ℕ) : ⦋r⦌ ⟶ ⦋r + 1 + m⦌ :=
  Hom.mk ⟨pre m, fun i i' h => show i.val ≤ i'.val from h⟩

/-- The suffix face `[m] → [r + 1 + m]`. -/
def sufHom (r : ℕ) : ⦋m⦌ ⟶ ⦋r + 1 + m⦌ :=
  Hom.mk ⟨suf r, fun j j' h => show r + 1 + j.val ≤ r + 1 + j'.val by have : j.val ≤ j'.val := h; omega⟩

lemma sufHom_joinHom (g : ⦋p⦌ ⟶ ⦋r⦌) : sufHom (m := m) p ≫ joinHom m g = sufHom r := by
  ext j : 3
  exact joinFun_suf _ j

lemma preHom_joinHom (g : ⦋p⦌ ⟶ ⦋r⦌) : preHom (r := p) m ≫ joinHom m g = g ≫ preHom m := by
  ext i : 3
  exact joinFun_pre _ i

/-! ### Prefix and suffix vertex sets -/

open scoped Classical in
/-- The prefix vertices of a simplex of `Δ[r + 1 + m]`. -/
noncomputable def preSet {U : SimplexCategory} (f : U ⟶ ⦋r + 1 + m⦌) : Finset (Fin (r + 1)) :=
  univ.filter fun i => ∃ k, f.toOrderHom k = pre m i

open scoped Classical in
/-- The suffix vertices of a simplex of `Δ[r + 1 + m]`. -/
noncomputable def sufSet {U : SimplexCategory} (f : U ⟶ ⦋r + 1 + m⦌) : Finset (Fin (m + 1)) :=
  univ.filter fun j => ∃ k, f.toOrderHom k = suf r j

lemma mem_preSet {U : SimplexCategory} (f : U ⟶ ⦋r + 1 + m⦌) (i : Fin (r + 1)) :
    i ∈ preSet f ↔ ∃ k, f.toOrderHom k = pre m i := by
  simp [preSet]

lemma mem_sufSet {U : SimplexCategory} (f : U ⟶ ⦋r + 1 + m⦌) (j : Fin (m + 1)) :
    j ∈ sufSet f ↔ ∃ k, f.toOrderHom k = suf r j := by
  simp [sufSet]

lemma preSet_comp {U V : SimplexCategory} (φ : V ⟶ U) (f : U ⟶ ⦋r + 1 + m⦌) :
    preSet (φ ≫ f) ⊆ preSet f := fun i hi => by
  obtain ⟨k, hk⟩ := (mem_preSet _ _).1 hi
  exact (mem_preSet _ _).2 ⟨φ.toOrderHom k, hk⟩

lemma sufSet_comp {U V : SimplexCategory} (φ : V ⟶ U) (f : U ⟶ ⦋r + 1 + m⦌) :
    sufSet (φ ≫ f) ⊆ sufSet f := fun j hj => by
  obtain ⟨k, hk⟩ := (mem_sufSet _ _).1 hj
  exact (mem_sufSet _ _).2 ⟨φ.toOrderHom k, hk⟩

lemma preSet_joinHom {U : SimplexCategory} (f : U ⟶ ⦋p + 1 + m⦌) (g : ⦋p⦌ ⟶ ⦋r⦌) :
    preSet (f ≫ joinHom m g) = (preSet f).image g.toOrderHom := by
  ext i
  simp only [mem_preSet, Finset.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨i', hv, rfl⟩ := (joinFun_eq_iff_pre _ _ _).1 hk
    exact ⟨i', ⟨k, hv⟩, rfl⟩
  · rintro ⟨i', ⟨k, hk⟩, rfl⟩
    exact ⟨k, show joinFun m _ _ = _ by rw [hk, joinFun_pre]⟩

lemma sufSet_joinHom {U : SimplexCategory} (f : U ⟶ ⦋p + 1 + m⦌) (g : ⦋p⦌ ⟶ ⦋r⦌) :
    sufSet (f ≫ joinHom m g) = sufSet f := by
  ext j
  simp only [mem_sufSet]
  exact exists_congr fun k => joinFun_eq_iff_suf _ _ _

lemma preSet_sufHom {U : SimplexCategory} (f : U ⟶ ⦋m⦌) : preSet (f ≫ sufHom (m := m) r) = ∅ := by
  ext i
  simp only [mem_preSet, Finset.notMem_empty, iff_false, not_exists]
  exact fun k e => pre_ne_suf _ _ e.symm

lemma sufSet_sufHom {U : SimplexCategory} (f : U ⟶ ⦋m⦌) :
    sufSet (f ≫ sufHom (m := m) r) = univ.image f.toOrderHom := by
  ext j
  simp only [mem_sufSet, Finset.mem_image, Finset.mem_univ, true_and]
  exact exists_congr fun k => ⟨fun e => suf_injective e, fun e => by rw [← e]; rfl⟩

lemma sufSet_preHom {U : SimplexCategory} (f : U ⟶ ⦋r⦌) : sufSet (f ≫ preHom (r := r) m) = ∅ := by
  ext j
  simp only [mem_sufSet, Finset.notMem_empty, iff_false, not_exists]
  exact fun k e => pre_ne_suf _ _ e

/-! ### Faces spanned by a simplex -/

/-- **A face complex contains every simplex spanned by vertices of one of its simplices.** -/
lemma face_image_le {A : (Δ[r] : SSet.{u}).Subcomplex} {d : ℕ} {a : Δ[r] _⦋d⦌}
    (ha : a ∈ A.obj _) : face (univ.image (objEquiv a).toOrderHom) ≤ A := by
  intro U z hz
  obtain ⟨e, he⟩ : ∃ e : Fin (U.unop.len + 1) → Fin (d + 1),
      ∀ k, (objEquiv a).toOrderHom (e k) = (objEquiv z).toOrderHom k := by
    choose e he using fun k => (Finset.mem_image.1 (hz (Finset.mem_image_of_mem _ (Finset.mem_univ k))))
    exact ⟨e, fun k => (he k).2⟩
  classical
  let F : Fin (U.unop.len + 1) → Finset (Fin (d + 1)) := fun k =>
    univ.filter fun l => (objEquiv a).toOrderHom l = (objEquiv z).toOrderHom k
  have hF : ∀ k, (F k).Nonempty := fun k => ⟨e k, Finset.mem_filter.2 ⟨Finset.mem_univ _, he k⟩⟩
  let e' : Fin (U.unop.len + 1) → Fin (d + 1) := fun k => (F k).min' (hF k)
  have he' : ∀ k, (objEquiv a).toOrderHom (e' k) = (objEquiv z).toOrderHom k := fun k =>
    (Finset.mem_filter.1 (Finset.min'_mem (F k) (hF k))).2
  have hmono : Monotone e' := by
    intro k k' hkk'
    rcases (objEquiv z).toOrderHom.monotone hkk' |>.lt_or_eq with hlt | heq
    · by_contra hc
      rw [not_le] at hc
      have := (objEquiv a).toOrderHom.monotone hc.le
      rw [he', he'] at this
      exact absurd hlt (not_lt.2 this)
    · exact Finset.min'_le (F k) _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [he', heq]⟩)
  have hz' : z = (Δ[r] : SSet.{u}).map (Quiver.Hom.op (Hom.mk ⟨e', hmono⟩ : U.unop ⟶ ⦋d⦌)) a := by
    apply objEquiv.injective
    ext k : 3
    exact (he' k).symm
  rw [hz']
  exact A.map _ ha

/-! ### Joins of face complexes -/

/-- The join `A ⋆ K ⊆ Δ[r + 1 + m]`. -/
def join (A : (Δ[r] : SSet.{u}).Subcomplex) (K : (Δ[m] : SSet.{u}).Subcomplex) :
    (Δ[r + 1 + m] : SSet.{u}).Subcomplex where
  obj _ := {x | face (preSet (objEquiv x)) ≤ A ∧ face (sufSet (objEquiv x)) ≤ K}
  map {_ _} φ _ hx :=
    ⟨le_trans ((face_le_face_iff _ _).2 (preSet_comp φ.unop _)) hx.1,
      le_trans ((face_le_face_iff _ _).2 (sufSet_comp φ.unop _)) hx.2⟩

lemma mem_join {A : (Δ[r] : SSet.{u}).Subcomplex} {K : (Δ[m] : SSet.{u}).Subcomplex}
    {U : SimplexCategoryᵒᵖ} (x : (Δ[r + 1 + m] : SSet.{u}).obj U) :
    x ∈ (join A K).obj U ↔ face (preSet (objEquiv x)) ≤ A ∧ face (sufSet (objEquiv x)) ≤ K := Iff.rfl

lemma join_mono {A A' : (Δ[r] : SSet.{u}).Subcomplex} {K K' : (Δ[m] : SSet.{u}).Subcomplex}
    (hA : A ≤ A') (hK : K ≤ K') : join A K ≤ join A' K' :=
  fun _ _ hx => ⟨hx.1.trans hA, hx.2.trans hK⟩

end OrdJoin

end StableAdams.SectionedFibrationClassification
