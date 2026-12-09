module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Slice.ConeComplex
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Faces of the cone `Δ[0] ⋆ K`

`J_0(K) = Δ[0] ⋆ K ⊆ Δ[1 + m]` with apex `* = 0` and suffix vertices `sf j = 1 + j`. A vertex set spans a
face of `J_0(K)` exactly when its suffix part spans a face of `K` (or is empty). Interval maps of a map
`x : J_0(K) → N_hc C` on suffix intervals are those of its restriction `x|_K`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace SufCone

universe v u

open SSet CubeNerve Binerve OrdJoin

section Faces

universe w

variable {m : ℕ} {K : (Δ[m] : SSet.{w}).Subcomplex}

/-- The apex. -/
abbrev apex (m : ℕ) : Fin (0 + 1 + m + 1) := OrdJoin.pre m (0 : Fin 1)

/-- The suffix vertex `1 + j`. -/
abbrev sf {m : ℕ} (j : Fin (m + 1)) : Fin (0 + 1 + m + 1) := suf 0 j

lemma sf_lt_sf {i j : Fin (m + 1)} : sf i < sf j ↔ i < j := by
  simp only [sf, suf, Fin.lt_def]; omega

lemma sf_le_sf {i j : Fin (m + 1)} : sf i ≤ sf j ↔ i ≤ j := by
  simp only [sf, suf, Fin.le_def]; omega

lemma apex_lt_sf (j : Fin (m + 1)) : apex m < sf j := by
  simp only [apex, sf, OrdJoin.pre, suf, Fin.lt_def]; omega

lemma sf_ne_apex (j : Fin (m + 1)) : sf j ≠ apex m := (apex_lt_sf j).ne'

open scoped Classical in
/-- The suffix part of a vertex set. -/
noncomputable def sfPart (F : Finset (Fin (0 + 1 + m + 1))) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun j => sf j ∈ F

lemma mem_sfPart {F : Finset (Fin (0 + 1 + m + 1))} {j : Fin (m + 1)} : j ∈ sfPart F ↔ sf j ∈ F := by
  classical
  simp [sfPart]

lemma sfPart_image (S : Finset (Fin (m + 1))) : sfPart (S.image sf) = S := by
  ext j
  rw [mem_sfPart, Finset.mem_image]
  exact ⟨fun ⟨i, hi, e⟩ => suf_injective e ▸ hi, fun hj => ⟨j, hj, rfl⟩⟩

/-- **A vertex set spans a face of `Δ[0] ⋆ K` when its suffix part spans a face of `K`.** -/
lemma face_join_of {F : Finset (Fin (0 + 1 + m + 1))} (hF : stdSimplex.face (sfPart F) ≤ K) :
    stdSimplex.face F ≤ join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K := by
  intro U x hx
  refine ⟨le_top, le_trans ((stdSimplex.face_le_face_iff _ _).2 fun j hj => ?_) hF⟩
  obtain ⟨k, hk⟩ := (mem_sufSet _ _).1 hj
  refine mem_sfPart.2 ?_
  change suf 0 j ∈ F
  rw [← hk]
  obtain ⟨n⟩ := U
  induction n using SimplexCategory.rec with | _ n
  exact (stdSimplex.mem_face_iff F x).1 hx k

/-- **Conversely, the suffix part of a face of `Δ[0] ⋆ K` spans a face of `K`.** -/
lemma face_of_face_join {F : Finset (Fin (0 + 1 + m + 1))}
    (hF : stdSimplex.face F ≤ join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K) : stdSimplex.face (sfPart F) ≤ K := by
  intro U z hz
  obtain ⟨n⟩ := U
  induction n using SimplexCategory.rec with | _ n
  have hz' : ∀ k, (stdSimplex.objEquiv z).toOrderHom k ∈ sfPart F := (stdSimplex.mem_face_iff _ z).1 hz
  let x : (Δ[0 + 1 + m] : SSet.{w}) _⦋n⦌ := stdSimplex.objEquiv.symm (stdSimplex.objEquiv z ≫ sufHom 0)
  have hx : x ∈ (stdSimplex.face F).obj _ := (stdSimplex.mem_face_iff F x).2 fun k => mem_sfPart.1 (hz' k)
  have hsuf := (hF _ hx).2
  have hzs : z ∈ (stdSimplex.face (sufSet (stdSimplex.objEquiv x))).obj _ := by
    refine (stdSimplex.mem_face_iff _ z).2 fun k => (mem_sufSet _ _).2 ⟨k, ?_⟩
    rfl
  exact hsuf _ hzs

lemma sfPart_insert_apex (F : Finset (Fin (0 + 1 + m + 1))) : sfPart (insert (apex m) F) = sfPart F := by
  ext j; rw [mem_sfPart, mem_sfPart, Finset.mem_insert]
  exact ⟨fun h => h.resolve_left (sf_ne_apex j), Or.inr⟩

lemma sfPart_insert_sf (j : Fin (m + 1)) (F : Finset (Fin (0 + 1 + m + 1))) :
    sfPart (insert (sf j) F) = insert j (sfPart F) := by
  ext i; rw [mem_sfPart, Finset.mem_insert, Finset.mem_insert, mem_sfPart]
  exact ⟨fun h => h.imp_left fun e => suf_injective e, fun h => h.imp_left (congrArg sf)⟩

/-- The apex is a vertex of the cone. -/
lemma vert_apex : stdSimplex.face {apex m} ≤ join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K := by
  refine face_join_of ?_
  have : sfPart ({apex m} : Finset (Fin (0 + 1 + m + 1))) = ∅ := by
    ext j; rw [mem_sfPart, Finset.mem_singleton]
    exact ⟨fun h => absurd h (sf_ne_apex j), fun h => absurd h (Finset.notMem_empty _)⟩
  rw [this, stdSimplex.face_empty]; exact bot_le

/-- The cone interval of a face `B ∪ {t}` of `K`. -/
lemma IAdm.cone {t : Fin (m + 1)} {B : Finset (Fin (m + 1))} (h : Adm K t B) :
    IAdm (join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K) (apex m) (sf t) (B.image sf) where
  le := (apex_lt_sf t).le
  btw i hi := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨apex_lt_sf j, sf_lt_sf.2 (h.lt j hj)⟩
  face := by
    refine face_join_of ?_
    rw [sfPart_insert_apex, sfPart_insert_sf, sfPart_image]
    exact h.face

/-- A suffix interval of `K` as an interval of the cone. -/
lemma IAdm.sufL {a b : Fin (m + 1)} {M : Finset (Fin (m + 1))} (h : IAdm K a b M) :
    IAdm (join (⊤ : (Δ[0] : SSet.{w}).Subcomplex) K) (sf a) (sf b) (M.image sf) where
  le := sf_le_sf.2 h.le
  btw i hi := by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    exact ⟨sf_lt_sf.2 (h.btw j hj).1, sf_lt_sf.2 (h.btw j hj).2⟩
  face := by
    refine face_join_of ?_
    rw [sfPart_insert_sf, sfPart_insert_sf, sfPart_image]
    exact h.face

end Faces

end SufCone

end StableAdams.SectionedFibrationClassification
