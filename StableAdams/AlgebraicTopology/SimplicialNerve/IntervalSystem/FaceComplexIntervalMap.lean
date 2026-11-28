module

public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.SimplexIntervalMap
public import Mathlib.Algebra.Group.End
public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.FaceFiltration
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Interval maps of a map from a face complex into a coherent nerve

For a face complex `L ⊆ Δ[N]` and `v : L → N_hc C`: the coherent simplex `Ds e` of a simplex
`e : [n] → [N]` of `L`, the vertex objects `ob a`, and for vertex sets `{a, b} ∪ M` of faces of `L`
with `a ≤ b` and `M ⊆ (a, b)` the interval map
`Iv a b M : (Δ[1])^M → C(ob a, ob b)`, the cube map of the face simplex on `{a, b} ∪ M` from its first
to its last vertex in the global coordinates `M`.

Laws: the representation by any larger face (coordinates outside `M` read as `0`), the negative face
(`t_k = 0` deletes `k`), the positive face (`t_k = 1` composes the intervals `[a, k]`, `[k, b]`), and
the collapsed interval (identity).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Global coordinates -/

/-- The coordinates labelled by a finite set of vertices. -/
abbrev Crd {N : ℕ} (M : Finset (Fin (N + 1))) : Type v := {k : ULift.{v} (Fin (N + 1)) // k.down ∈ M}

/-- The cube `(Δ[1])^M`. -/
abbrev Cb {N : ℕ} (M : Finset (Fin (N + 1))) : SSet.{v} := Cube (Crd.{v} M)

/-- The coordinate `k ∈ M`. -/
abbrev crd {N : ℕ} {M : Finset (Fin (N + 1))} (k : Fin (N + 1)) (hk : k ∈ M) : Crd.{v} M := ⟨ULift.up k, hk⟩

/-- Restriction of cube points to a smaller coordinate set. -/
def resC {N : ℕ} {M M' : Finset (Fin (N + 1))} (h : M' ⊆ M) : Cb.{v} M ⟶ Cb.{v} M' :=
  reindex (fun k : Crd.{v} M' => ⟨k.1, h k.2⟩)

@[simp]
lemma resC_app {N : ℕ} {M M' : Finset (Fin (N + 1))} (h : M' ⊆ M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) (k : Crd.{v} M') : cv ((resC h).app U c) k = cv c ⟨k.1, h k.2⟩ := rfl

/-! ### Simplices of a face complex and their coherent simplices -/

section Faces

universe w

variable {N : ℕ} (L : (Δ[N] : SSet.{w}).Subcomplex)

lemma mem_of_face {n : ℕ} (e : ⦋n⦌ ⟶ ⦋N⦌) (S : Finset (Fin (N + 1))) (hS : stdSimplex.face S ≤ L)
    (he : ∀ k, e.toOrderHom k ∈ S) : stdSimplex.objEquiv.symm e ∈ L.obj (op ⦋n⦌) :=
  hS _ ((stdSimplex.mem_face_iff S _).2 he)

lemma vert_mem (a : Fin (N + 1)) (ha : stdSimplex.face {a} ≤ L) :
    stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋N⦌ a) ∈ L.obj (op ⦋0⦌) :=
  mem_of_face L _ {a} ha (fun _ => Finset.mem_singleton_self a)

variable {L}

lemma vert_le {S : Finset (Fin (N + 1))} (hS : stdSimplex.face S ≤ L) {a : Fin (N + 1)} (ha : a ∈ S) :
    stdSimplex.face {a} ≤ L :=
  le_trans ((stdSimplex.face_le_face_iff _ _).2 (Finset.singleton_subset_iff.2 ha)) hS

variable (L)

/-- **Admissible intervals**: `a ≤ b`, `M ⊆ (a, b)`, and `{a, b} ∪ M` spans a face of `L`. -/
structure IAdm (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) : Prop where
  le : a ≤ b
  btw : ∀ i ∈ M, a < i ∧ i < b
  face : stdSimplex.face (insert a (insert b M)) ≤ L

variable {L}

lemma IAdm.va {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) : stdSimplex.face {a} ≤ L :=
  vert_le h.face (Finset.mem_insert_self _ _)

lemma IAdm.vb {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) : stdSimplex.face {b} ≤ L :=
  vert_le h.face (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))

/-- The vertex set of an interval. -/
abbrev Fv (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) := insert a (insert b M)

lemma Fv_card_pos (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) : 0 < (Fv a b M).card :=
  Finset.card_pos.2 ⟨a, Finset.mem_insert_self _ _⟩

lemma Fv_card (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) : (Fv a b M).card = (Fv a b M).card - 1 + 1 :=
  (Nat.sub_add_cancel (Fv_card_pos a b M)).symm

/-- The increasing enumeration of the vertex set of an interval. -/
abbrev ev (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) : ⦋(Fv a b M).card - 1⦌ ⟶ ⦋N⦌ :=
  FaceFill.emb (Fv a b M) (Fv_card a b M)

lemma ev_mem (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (k) : (ev a b M).toOrderHom k ∈ Fv a b M :=
  Finset.orderEmbOfFin_mem _ (Fv_card a b M) _

lemma ev_strictMono (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) : StrictMono (ev a b M).toOrderHom :=
  (Finset.orderEmbOfFin _ (Fv_card a b M)).strictMono

lemma ev_surj (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) {x : Fin (N + 1)} (hx : x ∈ Fv a b M) :
    ∃ k, (ev a b M).toOrderHom k = x := by
  have : x ∈ Set.range (Finset.orderEmbOfFin _ (Fv_card a b M)) := by
    rw [Finset.range_orderEmbOfFin]; exact hx
  obtain ⟨k, hk⟩ := this
  exact ⟨k, hk⟩

lemma ev_zero {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) : (ev a b M).toOrderHom 0 = a := by
  change Finset.orderEmbOfFin _ (Fv_card a b M) ⟨0, Nat.succ_pos _⟩ = a
  rw [Finset.orderEmbOfFin_zero _ (Nat.succ_pos _)]
  refine le_antisymm (Finset.min'_le _ _ (Finset.mem_insert_self _ _)) (Finset.le_min' _ _ _ ?_)
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact le_rfl
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact h.le
  · exact (h.btw y hy).1.le

lemma ev_last {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) :
    (ev a b M).toOrderHom (Fin.last _) = b := by
  change Finset.orderEmbOfFin _ (Fv_card a b M) ⟨(Fv a b M).card - 1, by omega⟩ = b
  rw [show (⟨(Fv a b M).card - 1, by omega⟩ : Fin ((Fv a b M).card - 1 + 1)) =
    ⟨(Fv a b M).card - 1 + 1 - 1, by omega⟩ from Fin.ext (by simp),
    Finset.orderEmbOfFin_last (Fv_card a b M) (Nat.succ_pos _)]
  refine le_antisymm (Finset.max'_le _ _ _ ?_) (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact h.le
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact le_rfl
  · exact (h.btw y hy).2.le

lemma ev_inner {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) (w : Fin ((Fv a b M).card - 1 + 1))
    (h₁ : 0 < w) (h₂ : w < Fin.last _) : (ev a b M).toOrderHom w ∈ M := by
  have hm := ev_mem a b M w
  have l1 := ev_strictMono a b M h₁
  have l2 := ev_strictMono a b M h₂
  rw [ev_zero h] at l1
  rw [ev_last h] at l2
  rcases Finset.mem_insert.1 hm with e | hm
  · exact absurd e (ne_of_gt l1)
  rcases Finset.mem_insert.1 hm with e | hm
  · exact absurd e (ne_of_lt l2)
  · exact hm

lemma ev_memL {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) :
    stdSimplex.objEquiv.symm (ev a b M) ∈ L.obj (op ⦋(Fv a b M).card - 1⦌) :=
  mem_of_face L _ _ h.face (ev_mem a b M)

lemma IAdm.erase {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) (k : Fin (N + 1)) :
    IAdm L a b (M.erase k) where
  le := h.le
  btw i hi := h.btw i (Finset.mem_of_mem_erase hi)
  face := le_trans ((stdSimplex.face_le_face_iff _ _).2
    (Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.erase_subset _ _)))) h.face

lemma Fv_mem_inner {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) {x : Fin (N + 1)}
    (hx : x ∈ M) : ∃ w, 0 < w ∧ w < Fin.last _ ∧ (ev a b M).toOrderHom w = x := by
  obtain ⟨w, hw⟩ := ev_surj a b M (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx) : x ∈ Fv a b M)
  refine ⟨w, ?_, ?_, hw⟩
  · rw [← (ev_strictMono a b M).lt_iff_lt, ev_zero h, hw]; exact (h.btw x hx).1
  · rw [← (ev_strictMono a b M).lt_iff_lt, ev_last h, hw]; exact (h.btw x hx).2

lemma IAdm.pre {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) {k : Fin (N + 1)} (hk : k ∈ M) :
    IAdm L a k (M.filter (· < k)) where
  le := (h.btw k hk).1.le
  btw i hi := ⟨(h.btw i (Finset.mem_filter.1 hi).1).1, (Finset.mem_filter.1 hi).2⟩
  face := by
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 ?_) h.face
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.1 hx).1)

lemma IAdm.suf {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) {k : Fin (N + 1)} (hk : k ∈ M) :
    IAdm L k b (M.filter (k < ·)) where
  le := (h.btw k hk).2.le
  btw i hi := ⟨(Finset.mem_filter.1 hi).2, (h.btw i (Finset.mem_filter.1 hi).1).2⟩
  face := by
    refine le_trans ((stdSimplex.face_le_face_iff _ _).2 ?_) h.face
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hk)
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.1 hx).1)

end Faces

/-! ### Coherent simplices of a map from a face complex -/

variable {N : ℕ} (L : (Δ[N] : SSet.{max u v}).Subcomplex) (v : (L : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- **The coherent simplex** of the simplex `e` of `L`. -/
abbrev Ds {n : ℕ} (e : ⦋n⦌ ⟶ ⦋N⦌) (he : stdSimplex.objEquiv.symm e ∈ L.obj (op ⦋n⦌)) :
    EnrichedFunctor SSet.{v} (T.{v} n) O :=
  v.app (op ⦋n⦌) ⟨stdSimplex.objEquiv.symm e, he⟩

/-- **The object at a vertex** `a` of `L`. -/
abbrev ob (a : Fin (N + 1)) (ha : stdSimplex.face {a} ≤ L) : O :=
  (Ds L v (SimplexCategory.const ⦋0⦌ ⦋N⦌ a) (vert_mem L a ha)).obj (tt 0)

variable {L v}

lemma Ds_congr {n : ℕ} {e e' : ⦋n⦌ ⟶ ⦋N⦌} (h : e = e') (he : stdSimplex.objEquiv.symm e ∈ L.obj (op ⦋n⦌))
    (he' : stdSimplex.objEquiv.symm e' ∈ L.obj (op ⦋n⦌)) : Ds L v e he = Ds L v e' he' := by
  subst h; rfl

/-- **Operators on coherent simplices**: the simplex of `θ ≫ e` is the restriction along `T(θ)`. -/
lemma Ds_pull {n n' : ℕ} (e : ⦋n⦌ ⟶ ⦋N⦌) (he : stdSimplex.objEquiv.symm e ∈ L.obj (op ⦋n⦌))
    (θ : ⦋n'⦌ ⟶ ⦋n⦌) (he' : stdSimplex.objEquiv.symm (θ ≫ e) ∈ L.obj (op ⦋n'⦌)) :
    Ds L v (θ ≫ e) he' = (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{v} (Ds L v e he) :=
  NatTrans.naturality_apply v θ.op ⟨stdSimplex.objEquiv.symm e, he⟩

lemma ob_congr {a a' : Fin (N + 1)} (h : a = a') (ha : stdSimplex.face {a} ≤ L)
    (ha' : stdSimplex.face {a'} ≤ L) : ob L v a ha = ob L v a' ha' := by
  subst h; rfl

/-- **The objects of a coherent simplex are the vertex objects.** -/
lemma Ds_obj {n : ℕ} (e : ⦋n⦌ ⟶ ⦋N⦌) (he : stdSimplex.objEquiv.symm e ∈ L.obj (op ⦋n⦌)) (k : Fin (n + 1))
    (hk : stdSimplex.face {e.toOrderHom k} ≤ L) : (Ds L v e he).obj (tt k) = ob L v (e.toOrderHom k) hk := by
  have h1 : SimplexCategory.const ⦋0⦌ ⦋n⦌ k ≫ e = SimplexCategory.const ⦋0⦌ ⦋N⦌ (e.toOrderHom k) := by
    ext i : 3; rfl
  have := Ds_pull (L := L) (v := v) e he (SimplexCategory.const ⦋0⦌ ⦋n⦌ k) (by rw [h1]; exact vert_mem L _ hk)
  rw [Ds_congr h1 _ (vert_mem L _ hk)] at this
  exact (congrArg (fun G : EnrichedFunctor SSet.{v} (T.{v} 0) O => G.obj (tt 0)) this).symm

lemma ev_obj_zero {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) :
    (Ds L v (ev a b M) (ev_memL h)).obj (tt 0) = ob L v a h.va :=
  (Ds_obj _ _ 0 (by rw [ev_zero h]; exact h.va)).trans (ob_congr (ev_zero h) _ _)

lemma ev_obj_last {a b : Fin (N + 1)} {M : Finset (Fin (N + 1))} (h : IAdm L a b M) :
    (Ds L v (ev a b M) (ev_memL h)).obj (tt (Fin.last _)) = ob L v b h.vb :=
  (Ds_obj _ _ _ (by rw [ev_last h]; exact h.vb)).trans (ob_congr (ev_last h) _ _)

variable (L v)

/-- **The interval map** `(Δ[1])^M → C(ob a, ob b)` of `v` on the face `{a, b} ∪ M`. -/
noncomputable def Iv (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) :
    Cb.{v} M ⟶ EnrichedCategory.Hom (V := SSet.{v}) (ob L v a h.va) (ob L v b h.vb) :=
  E (Ds L v (ev a b M) (ev_memL h)) 0 (Fin.last _) (Fin.zero_le _)
    (fun w h₁ h₂ => crd ((ev a b M).toOrderHom w) (ev_inner h w h₁ h₂)) (ev_obj_zero h) (ev_obj_last h)

variable {L v}

lemma Iv_app (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) {U : SimplexCategoryᵒᵖ}
    (c : (Cb.{v} M).obj U) : (Iv L v a b M h).app U c = (E (Ds L v (ev a b M) (ev_memL h)) 0 (Fin.last _)
      (Fin.zero_le _) (fun w h₁ h₂ => crd ((ev a b M).toOrderHom w) (ev_inner h w h₁ h₂)) (ev_obj_zero h)
      (ev_obj_last h)).app U c := rfl

/-! ### The representation by a larger face -/

/-- **Interval maps are computed in any larger face**: coordinates of the larger face outside `M'`
read as `0`. -/
theorem Iv_eq_E {n : ℕ} (e : ⦋n⦌ ⟶ ⦋N⦌) (hes : StrictMono e.toOrderHom)
    (he : stdSimplex.objEquiv.symm e ∈ L.obj (op ⦋n⦌)) (i j : Fin (n + 1)) (hij : i ≤ j) {a b : Fin (N + 1)}
    {M' : Finset (Fin (N + 1))} (h' : IAdm L a b M') (ha : e.toOrderHom i = a) (hb : e.toOrderHom j = b)
    (hcov : ∀ x ∈ M', ∃ w, i < w ∧ w < j ∧ e.toOrderHom w = x) {ι : Type v}
    (ρ : ∀ w : Fin (n + 1), i < w → w < j → ι) (hX : (Ds L v e he).obj (tt i) = ob L v a h'.va)
    (hY : (Ds L v e he).obj (tt j) = ob L v b h'.vb) {U : SimplexCategoryᵒᵖ} (c' : (Cb.{v} M').obj U)
    (c : (Cube ι).obj U)
    (h₁ : ∀ w hw₁ hw₂ (hw : e.toOrderHom w ∈ M'), cv c (ρ w hw₁ hw₂) = cv c' (crd _ hw))
    (h₀ : ∀ w hw₁ hw₂, e.toOrderHom w ∉ M' → cv c (ρ w hw₁ hw₂) = cst 0 U) :
    (Iv L v a b M' h').app U c' = (E (Ds L v e he) i j hij ρ hX hY).app U c := by
  classical
  set e' := ev a b M'
  have hsub : ∀ s, ∃ w, e.toOrderHom w = e'.toOrderHom s := by
    intro s
    have hm := ev_mem a b M' s
    rcases Finset.mem_insert.1 hm with h | hm
    · exact ⟨i, ha.trans h.symm⟩
    rcases Finset.mem_insert.1 hm with h | hm
    · exact ⟨j, hb.trans h.symm⟩
    · obtain ⟨w, -, -, hw⟩ := hcov _ hm
      exact ⟨w, hw⟩
  let θf : Fin ((Fv a b M').card - 1 + 1) → Fin (n + 1) := fun s => (hsub s).choose
  have hθf : ∀ s, e.toOrderHom (θf s) = e'.toOrderHom s := fun s => (hsub s).choose_spec
  have hθs : StrictMono θf := by
    intro s s' hss'
    have := ev_strictMono a b M' hss'
    rw [← hθf, ← hθf] at this
    exact hes.lt_iff_lt.1 this
  let θ : ⦋(Fv a b M').card - 1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨θf, hθs.monotone⟩
  have hθe : θ ≫ e = e' := by
    ext s : 3
    exact hθf s
  have hθ0 : θ.toOrderHom 0 = i := hes.injective ((hθf 0).trans ((ev_zero h').trans ha.symm))
  have hθl : θ.toOrderHom (Fin.last _) = j := hes.injective ((hθf _).trans ((ev_last h').trans hb.symm))
  have he' : stdSimplex.objEquiv.symm (θ ≫ e) ∈ L.obj (op ⦋(Fv a b M').card - 1⦌) := by
    rw [hθe]; exact ev_memL h'
  have hD : Ds L v e' (ev_memL h') = (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{v}
      (Ds L v e he) := (Ds_congr hθe.symm _ he').trans (Ds_pull e he θ he')
  have hX' : (Ds L v e he).obj (tt (θ.toOrderHom 0)) = ob L v a h'.va := by rw [hθ0]; exact hX
  have hY' : (Ds L v e he).obj (tt (θ.toOrderHom (Fin.last _))) = ob L v b h'.vb := by rw [hθl]; exact hY
  rw [Iv_app, E_congr_D hD _ _ _ _ (ev_obj_zero h') (ev_obj_last h') hX' hY']
  rw [E_pull (Ds L v e he) θ hθs 0 (Fin.last _) (Fin.zero_le _) _
    (fun w h₁ h₂ => ρ w (hθ0 ▸ h₁) (hθl ▸ h₂)) hX' hY' c' c]
  · exact congrArg (fun φ => φ.app U c) (E_congr (Ds L v e he) hθ0 hθl
      (θ.toOrderHom.monotone (Fin.zero_le _)) hij (fun w h₁ h₂ => ρ w (hθ0 ▸ h₁) (hθl ▸ h₂)) ρ
      (fun _ _ _ _ _ => rfl) hX' hY' hX hY)
  · intro s hs₁ hs₂
    have hm : e.toOrderHom (θ.toOrderHom s) ∈ M' := by
      change e.toOrderHom (θf s) ∈ M'
      rw [hθf]; exact ev_inner h' s hs₁ hs₂
    rw [h₁ _ _ _ hm]
    congr 1
    exact Subtype.ext (congrArg ULift.up (hθf s))
  · intro w hw₁ hw₂ hw
    refine h₀ w _ _ fun hm => ?_
    have hF : e.toOrderHom w ∈ Fv a b M' := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)
    obtain ⟨s, hs⟩ := ev_surj a b M' hF
    exact hw s (hes.injective ((hθf s).trans hs))

/-! ### The laws -/

/-- **The negative face**: on `t_k = 0`, the interval map forgets the vertex `k`. -/
theorem Iv_neg (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) (k : Fin (N + 1)) (hk : k ∈ M)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (hc : cv c (crd k hk) = cst 0 U) :
    (Iv L v a b M h).app U c = (Iv L v a b (M.erase k) (h.erase k)).app U ((resC (Finset.erase_subset k M)).app U c) := by
  rw [Iv_app]
  refine (Iv_eq_E (ev a b M) (ev_strictMono a b M) (ev_memL h) 0 (Fin.last _) (Fin.zero_le _) (h.erase k)
    (ev_zero h) (ev_last h) (fun x hx => Fv_mem_inner h (Finset.mem_of_mem_erase hx)) _ _ _ _ _
    (fun _ _ _ _ => rfl) ?_).symm
  intro w hw₁ hw₂ hw
  have hm := ev_inner h w hw₁ hw₂
  have : (ev a b M).toOrderHom w = k := by
    by_contra hne; exact hw (Finset.mem_erase.2 ⟨hne, hm⟩)
  change cv c (crd _ hm) = _
  rw [← hc]
  congr 1
  exact Subtype.ext (congrArg ULift.up this)

/-- **The positive face**: on `t_k = 1`, the interval map is the composite of the intervals `[a, k]`
and `[k, b]`. -/
theorem Iv_pos (a b : Fin (N + 1)) (M : Finset (Fin (N + 1))) (h : IAdm L a b M) (k : Fin (N + 1)) (hk : k ∈ M)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (hc : cv c (crd k hk) = cst 1 U) :
    (Iv L v a b M h).app U c = (eComp SSet.{v} (ob L v a h.va) (ob L v k (h.pre hk).vb) (ob L v b h.vb)).app U
      ((Iv L v a k _ (h.pre hk)).app U ((resC (Finset.filter_subset _ M)).app U c),
        (Iv L v k b _ (h.suf hk)).app U ((resC (Finset.filter_subset _ M)).app U c)) := by
  obtain ⟨p, hp₁, hp₂, hp⟩ := Fv_mem_inner h hk
  have hpo : (Ds L v (ev a b M) (ev_memL h)).obj (tt p) = ob L v k (h.pre hk).vb :=
    (Ds_obj _ _ p (by rw [hp]; exact (h.pre hk).vb)).trans (ob_congr hp _ _)
  rw [Iv_app]
  rw [E_glue (Ds L v (ev a b M) (ev_memL h)) 0 p (Fin.last _) hp₁.le hp₂.le _
    (fun w h₁ h₂ => crd ((ev a b M).toOrderHom w) (ev_inner h w h₁ (lt_trans h₂ hp₂)))
    (fun w h₁ h₂ => crd ((ev a b M).toOrderHom w) (ev_inner h w (lt_trans hp₁ h₁) h₂)) (ev_obj_zero h) hpo
    (ev_obj_last h) c c c (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  · congr 2
    · refine (Iv_eq_E (ev a b M) (ev_strictMono a b M) (ev_memL h) 0 p hp₁.le (h.pre hk) (ev_zero h) hp
        (fun x hx => ?_) _ _ _ _ _ (fun _ _ _ _ => rfl) ?_).symm
      · obtain ⟨w, hw₁, hw₂, hw⟩ := Fv_mem_inner h (Finset.mem_filter.1 hx).1
        refine ⟨w, hw₁, ?_, hw⟩
        rw [← (ev_strictMono a b M).lt_iff_lt, hw, hp]; exact (Finset.mem_filter.1 hx).2
      · intro w hw₁ hw₂ hw
        refine absurd (Finset.mem_filter.2 ⟨ev_inner h w hw₁ (lt_trans hw₂ hp₂), ?_⟩) hw
        rw [← hp]; exact ev_strictMono a b M hw₂
    · refine (Iv_eq_E (ev a b M) (ev_strictMono a b M) (ev_memL h) p (Fin.last _) hp₂.le (h.suf hk) hp
        (ev_last h) (fun x hx => ?_) _ _ _ _ _ (fun _ _ _ _ => rfl) ?_).symm
      · obtain ⟨w, hw₁, hw₂, hw⟩ := Fv_mem_inner h (Finset.mem_filter.1 hx).1
        refine ⟨w, ?_, hw₂, hw⟩
        rw [← (ev_strictMono a b M).lt_iff_lt, hw, hp]; exact (Finset.mem_filter.1 hx).2
      · intro w hw₁ hw₂ hw
        refine absurd (Finset.mem_filter.2 ⟨ev_inner h w (lt_trans hp₁ hw₁) hw₂, ?_⟩) hw
        rw [← hp]; exact ev_strictMono a b M hw₁
  · intro _ _
    rw [← hc]
    congr 1
    exact Subtype.ext (congrArg ULift.up hp)

/-- **Collapsed intervals give identities.** -/
theorem Iv_self (a : Fin (N + 1)) (h : IAdm L a a ∅) :
    Iv L v a a ∅ h = toUnit _ ≫ eId SSet.{v} (ob L v a h.va) := by
  have hl : (Fin.last ((Fv a a (∅ : Finset (Fin (N + 1)))).card - 1)) = 0 := Fin.ext (by simp [Fv])
  unfold Iv
  rw [E_congr _ rfl hl (Fin.zero_le _) le_rfl _ (fun w h₁ h₂ => absurd (lt_trans h₁ h₂) (lt_irrefl _))
    (fun w h₁ h₂ _ _ => absurd (lt_trans h₁ (lt_of_lt_of_eq h₂ hl)) (lt_irrefl _)) _ _ (ev_obj_zero h) (ev_obj_zero h), E_self]

/-- **Congruence in the coordinate set.** -/
lemma Iv_congr {a b : Fin (N + 1)} {M M' : Finset (Fin (N + 1))} (hM : M = M') (h : IAdm L a b M) (h' : IAdm L a b M')
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) (c' : (Cb.{v} M').obj U)
    (hc : ∀ k (hk : k ∈ M) (hk' : k ∈ M'), cv c (crd k hk) = cv c' (crd k hk')) :
    (Iv L v a b M h).app U c = (Iv L v a b M' h').app U c' := by
  subst hM
  congr 1
  funext k
  exact hc k.1.down k.2 k.2

end SufCone

end StableAdams.SectionedFibrationClassification
