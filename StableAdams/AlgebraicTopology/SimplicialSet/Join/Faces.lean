module

public import StableAdams.AlgebraicTopology.SimplicialNerve.IntervalSystem.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeOfVertex
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Faces of the joins `Δ[r] ⋆ K`

Vertices of `Δ[r] ⋆ K ⊆ Δ[r + 1 + m]` are the prefix vertices `pv i` and the suffix vertices `sv j`;
a vertex set spans a face exactly when its suffix part spans a face of `K`. Interval systems can be
transported along equalities of their vertex objects (`ISys.tr`).
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufComma

universe v u

open SSet CubeNerve Binerve SufCone OrdJoin

section Faces

universe w

variable {r m : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex}

/-- The prefix vertex `i`. -/
abbrev pv (m : ℕ) (i : Fin (r + 1)) : Fin (r + 1 + m + 1) := OrdJoin.pre m i

/-- The suffix vertex `j`. -/
abbrev sv (r : ℕ) (j : Fin (m + 1)) : Fin (r + 1 + m + 1) := OrdJoin.suf r j

lemma pv_lt_pv {i i' : Fin (r + 1)} : pv m i < pv m i' ↔ i < i' := by
  simp only [pv, OrdJoin.pre, Fin.lt_def]

lemma pv_le_pv {i i' : Fin (r + 1)} : pv m i ≤ pv m i' ↔ i ≤ i' := by
  simp only [pv, OrdJoin.pre, Fin.le_def]

lemma sv_lt_sv {j j' : Fin (m + 1)} : sv r j < sv r j' ↔ j < j' := by
  simp only [sv, OrdJoin.suf, Fin.lt_def]; omega

lemma sv_le_sv {j j' : Fin (m + 1)} : sv r j ≤ sv r j' ↔ j ≤ j' := by
  simp only [sv, OrdJoin.suf, Fin.le_def]; omega

lemma pv_lt_sv (i : Fin (r + 1)) (j : Fin (m + 1)) : pv m i < sv r j := by
  simp only [pv, sv, OrdJoin.pre, OrdJoin.suf, Fin.lt_def]; omega

lemma not_sv_le_pv (i : Fin (r + 1)) (j : Fin (m + 1)) : ¬ sv r j ≤ pv m i := not_le.2 (pv_lt_sv i j)

lemma pv_ne_sv (i : Fin (r + 1)) (j : Fin (m + 1)) : pv m i ≠ sv r j := (pv_lt_sv i j).ne

lemma pv_inj {i i' : Fin (r + 1)} : pv m i = pv m i' ↔ i = i' := ⟨fun h => pre_injective h, fun h => h ▸ rfl⟩

lemma sv_inj {j j' : Fin (m + 1)} : sv r j = sv r j' ↔ j = j' := ⟨fun h => suf_injective h, fun h => h ▸ rfl⟩

/-- **Every vertex of the join is a prefix or a suffix vertex.** -/
lemma vcases (a : Fin (r + 1 + m + 1)) : (∃ i, a = pv m i) ∨ ∃ j, a = sv r j := by
  by_cases h : a.val < r + 1
  · exact Or.inl ⟨⟨a.val, h⟩, Fin.ext rfl⟩
  · exact Or.inr ⟨⟨a.val - (r + 1), by omega⟩, Fin.ext (by simp [sv, OrdJoin.suf]; omega)⟩

lemma le_pv_iff {a : Fin (r + 1 + m + 1)} {i : Fin (r + 1)} (h : a ≤ pv m i) : ∃ i', a = pv m i' ∧ i' ≤ i := by
  rcases vcases (m := m) a with ⟨i', rfl⟩ | ⟨j, rfl⟩
  · exact ⟨i', rfl, pv_le_pv.1 h⟩
  · exact absurd h (not_sv_le_pv i j)

lemma sv_le_iff {a : Fin (r + 1 + m + 1)} {j : Fin (m + 1)} (h : sv r j ≤ a) : ∃ j', a = sv r j' ∧ j ≤ j' := by
  rcases vcases (m := m) a with ⟨i, rfl⟩ | ⟨j', rfl⟩
  · exact absurd h (not_sv_le_pv i j)
  · exact ⟨j', rfl, sv_le_sv.1 h⟩

open scoped Classical in
/-- The suffix part of a vertex set. -/
noncomputable def sfP (F : Finset (Fin (r + 1 + m + 1))) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j => sv r j ∈ F

lemma mem_sfP {F : Finset (Fin (r + 1 + m + 1))} {j : Fin (m + 1)} : j ∈ sfP F ↔ sv r j ∈ F := by
  classical
  simp [sfP]

/-- **A vertex set spans a face of `Δ[r] ⋆ K` when its suffix part spans a face of `K`.** -/
lemma face_join_of' {F : Finset (Fin (r + 1 + m + 1))} (hF : stdSimplex.face (sfP F) ≤ K) :
    stdSimplex.face F ≤ join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K := by
  intro U x hx
  refine ⟨le_top, le_trans ((stdSimplex.face_le_face_iff _ _).2 fun j hj => ?_) hF⟩
  obtain ⟨k, hk⟩ := (mem_sufSet _ _).1 hj
  refine mem_sfP.2 ?_
  change suf r j ∈ F
  rw [← hk]
  obtain ⟨n⟩ := U
  induction n using SimplexCategory.rec with | _ n
  exact (stdSimplex.mem_face_iff F x).1 hx k

/-- **Conversely, the suffix part of a face of `Δ[r] ⋆ K` spans a face of `K`.** -/
lemma face_of_face_join' {F : Finset (Fin (r + 1 + m + 1))}
    (hF : stdSimplex.face F ≤ join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K) : stdSimplex.face (sfP F) ≤ K := by
  intro U z hz
  obtain ⟨n⟩ := U
  induction n using SimplexCategory.rec with | _ n
  have hz' : ∀ k, (stdSimplex.objEquiv z).toOrderHom k ∈ sfP F := (stdSimplex.mem_face_iff _ z).1 hz
  let x : (Δ[r + 1 + m] : SSet.{w}) _⦋n⦌ := stdSimplex.objEquiv.symm (stdSimplex.objEquiv z ≫ sufHom r)
  have hx : x ∈ (stdSimplex.face F).obj _ := (stdSimplex.mem_face_iff F x).2 fun k => mem_sfP.1 (hz' k)
  have hsuf := (hF _ hx).2
  have hzs : z ∈ (stdSimplex.face (sufSet (stdSimplex.objEquiv x))).obj _ := by
    refine (stdSimplex.mem_face_iff _ z).2 fun k => (mem_sufSet _ _).2 ⟨k, ?_⟩
    rfl
  exact hsuf _ hzs

lemma sfP_insert_pv (i : Fin (r + 1)) (F : Finset (Fin (r + 1 + m + 1))) :
    sfP (insert (pv m i) F) = sfP F := by
  ext j; rw [mem_sfP, mem_sfP, Finset.mem_insert]
  exact ⟨fun h => h.resolve_left (pv_ne_sv i j).symm, Or.inr⟩

lemma sfP_insert_sv (j : Fin (m + 1)) (F : Finset (Fin (r + 1 + m + 1))) :
    sfP (insert (sv r j) F) = insert j (sfP F) := by
  ext i; rw [mem_sfP, Finset.mem_insert, Finset.mem_insert, mem_sfP]
  exact ⟨fun h => h.imp_left fun e => suf_injective e, fun h => h.imp_left (congrArg (sv r))⟩

lemma sfP_erase_pv (i : Fin (r + 1)) (F : Finset (Fin (r + 1 + m + 1))) : sfP (F.erase (pv m i)) = sfP F := by
  ext j; rw [mem_sfP, mem_sfP, Finset.mem_erase]
  exact ⟨fun h => h.2, fun h => ⟨(pv_ne_sv i j).symm, h⟩⟩

lemma sfP_erase_sv (j : Fin (m + 1)) (F : Finset (Fin (r + 1 + m + 1))) : sfP (F.erase (sv r j)) = (sfP F).erase j := by
  ext i; rw [mem_sfP, Finset.mem_erase, Finset.mem_erase, mem_sfP, sv_inj.ne]

lemma sfP_image_sv (S : Finset (Fin (m + 1))) : sfP (S.image (sv r)) = S := by
  ext j
  rw [mem_sfP, Finset.mem_image]
  exact ⟨fun ⟨i, hi, e⟩ => suf_injective e ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩

lemma sfP_filter_lt_sv (F : Finset (Fin (r + 1 + m + 1))) (j : Fin (m + 1)) :
    sfP (F.filter (· < sv r j)) = (sfP F).filter (· < j) := by
  ext i
  rw [mem_sfP, Finset.mem_filter, Finset.mem_filter, mem_sfP, sv_lt_sv]

lemma sfP_filter_gt_sv (F : Finset (Fin (r + 1 + m + 1))) (j : Fin (m + 1)) :
    sfP (F.filter (sv r j < ·)) = (sfP F).filter (j < ·) := by
  ext i
  rw [mem_sfP, Finset.mem_filter, Finset.mem_filter, mem_sfP, sv_lt_sv]

lemma sfP_filter_gt_pv (F : Finset (Fin (r + 1 + m + 1))) (i : Fin (r + 1)) :
    sfP (F.filter (pv m i < ·)) = sfP F := by
  ext j
  rw [mem_sfP, Finset.mem_filter, mem_sfP]
  exact ⟨fun h => h.1, fun h => ⟨h, pv_lt_sv i j⟩⟩

lemma vert_pv (i : Fin (r + 1)) : stdSimplex.face {pv m i} ≤ join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K := by
  refine face_join_of' ?_
  have : sfP ({pv m i} : Finset (Fin (r + 1 + m + 1))) = ∅ := by
    ext j; rw [mem_sfP, Finset.mem_singleton]
    exact ⟨fun h => absurd h.symm (pv_ne_sv i j), fun h => absurd h (Finset.notMem_empty _)⟩
  rw [this, stdSimplex.face_empty]; exact bot_le

lemma vert_of_sv {j : Fin (m + 1)} (h : stdSimplex.face {sv r j} ≤ join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K) :
    stdSimplex.face {j} ≤ K := by
  have := face_of_face_join' h
  rwa [show ({sv r j} : Finset (Fin (r + 1 + m + 1))) = insert (sv r j) ∅ from rfl, sfP_insert_sv,
    show sfP (∅ : Finset (Fin (r + 1 + m + 1))) = ∅ from by ext; simp [mem_sfP]] at this

lemma vert_sv {j : Fin (m + 1)} (h : stdSimplex.face {j} ≤ K) :
    stdSimplex.face {sv r j} ≤ join (⊤ : (Δ[r] : SSet.{w}).Subcomplex) K := by
  refine face_join_of' ?_
  rwa [show ({sv r j} : Finset (Fin (r + 1 + m + 1))) = insert (sv r j) ∅ from rfl, sfP_insert_sv,
    show sfP (∅ : Finset (Fin (r + 1 + m + 1))) = ∅ from by ext; simp [mem_sfP]]

end Faces

/-! ### Transport of interval systems -/

section Transport

variable {O : Type u} [EnrichedCategory SSet.{v} O] {N : ℕ} {L : (Δ[N] : SSet.{max u v}).Subcomplex}

/-- **An interval system with its vertex objects transported.** -/
noncomputable def isysTr (S : ISys O L) (X' : ∀ a : Fin (N + 1), stdSimplex.face {a} ≤ L → O)
    (e : ∀ a ha, S.X a ha = X' a ha) : ISys O L where
  X := X'
  Φ a b M h := S.Φ a b M h ≫ eqToHom (homEq (e a h.va) (e b h.vb))
  neg a b M h k hk U c hc := by
    change (eqToHom (homEq (e a h.va) (e b h.vb))).app U ((S.Φ a b M h).app U c) =
      (eqToHom (homEq (e a h.va) (e b h.vb))).app U ((S.Φ a b _ (h.erase k)).app U _)
    rw [S.neg a b M h k hk U c hc]
  pos a b M h k hk U c hc := by
    change (eqToHom (homEq (e a h.va) (e b h.vb))).app U ((S.Φ a b M h).app U c) = (eComp SSet.{v} _ _ _).app U
      ((eqToHom (homEq (e a h.va) (e k (h.pre hk).vb))).app U ((S.Φ a k _ (h.pre hk)).app U _),
        (eqToHom (homEq (e k (h.pre hk).vb) (e b h.vb))).app U ((S.Φ k b _ (h.suf hk)).app U _))
    rw [S.pos a b M h k hk U c hc, eComp_eqToHom_app (e a h.va) (e k (h.pre hk).vb) (e b h.vb)]
  self a h := by
    have h1 := S.self a h
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    change (eqToHom (homEq (e a h.va) (e a h.va))).app U ((S.Φ a a ∅ h).app U x) =
      (eId SSet.{v} (X' a h.va)).app U PUnit.unit
    rw [h1]
    exact eId_eqToHom_app (e a h.va) (e a h.va) U

lemma isysTr_Φ_app (S : ISys O L) (X' : ∀ a : Fin (N + 1), stdSimplex.face {a} ≤ L → O) (e) (a b M h)
    {U : SimplexCategoryᵒᵖ} (c : (Cb.{v} M).obj U) :
    ((isysTr S X' e).Φ a b M h).app U c = (eqToHom (homEq (e a h.va) (e b h.vb))).app U ((S.Φ a b M h).app U c) := rfl

end Transport

end SufComma

end StableAdams.SectionedFibrationClassification
