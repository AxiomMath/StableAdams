module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Join.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornCell

@[expose] public section

/-!
# The right-horn inner filtration of finite joins

For face complexes `K ⊆ L ⊆ Δ[m]`, `r ≥ 1` and `0 < i ≤ r`, the inclusion
`(Λ^i[r] ⋆ L) ∪ (Δ[r] ⋆ K) ↪ Δ[r] ⋆ L` is obtained by attaching, one at a time and in increasing
cardinality, the cells `Δ[r] ⋆ [Q]` for the faces `Q` of `L` not in `K`. Each cell meets the current
union in `(Λ^i[r] ⋆ [Q]) ∪ (Δ[r] ⋆ ∂[Q])`, which is the strictly inner horn `Λ^i[r + |Q|]`, and the
square is a pushout of subcomplexes. Hence the inclusion lies in every class of maps that contains
the inner horn inclusions and is closed under isomorphisms, composition and cobase change; in
particular it is inner anodyne, and inner fibrations have the right lifting property against it.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex Finset

variable {r m : ℕ}

lemma face_le_sup_face_iff (S Q : Finset (Fin (m + 1))) (K : (Δ[m] : SSet.{u}).Subcomplex) :
    face S ≤ K ⊔ face Q ↔ face S ≤ K ∨ S ⊆ Q := by
  constructor
  · intro h
    rcases S.eq_empty_or_nonempty with rfl | hS
    · left; rw [face_empty]; exact bot_le
    · obtain ⟨d, x, hx⟩ := exists_vset S hS
      rcases h _ ((mem_face_iff_vset _ _).2 hx.le) with hK | hQ
      · left; rw [← hx]; exact face_image_le hK
      · right; rw [← hx]; exact hQ
  · rintro (h | h)
    · exact h.trans le_sup_left
    · exact ((face_le_face_iff _ _).2 h).trans le_sup_right

/-- Subcomplex inclusions between equal pairs are the same morphism up to transport. -/
lemma homOfLE_congr (W : MorphismProperty SSet.{u}) {X : SSet.{u}} {A A' B B' : X.Subcomplex}
    (hA : A = A') (hB : B = B') (h : A ≤ B) (h' : A' ≤ B') :
    W (Subcomplex.homOfLE h) ↔ W (Subcomplex.homOfLE h') := by
  subst hA hB; rfl

section Filtration

variable (i : Fin (r + 1)) (hi : 0 < i) (L : (Δ[m] : SSet.{u}).Subcomplex)

/-- The domain `(Λ^i[r] ⋆ L) ∪ (Δ[r] ⋆ K)`. -/
def hornDom (K : (Δ[m] : SSet.{u}).Subcomplex) : (Δ[r + 1 + m] : SSet.{u}).Subcomplex :=
  join (horn r i) L ⊔ join ⊤ K

lemma hornDom_le {K : (Δ[m] : SSet.{u}).Subcomplex} (hKL : K ≤ L) : hornDom i L K ≤ join ⊤ L :=
  sup_le (join_mono le_top le_rfl) (join_mono le_rfl hKL)

lemma mem_hornDom {K : (Δ[m] : SSet.{u}).Subcomplex} {U : SimplexCategoryᵒᵖ}
    (z : (Δ[r + 1 + m] : SSet.{u}).obj U) :
    z ∈ (hornDom i L K).obj U ↔ (face.{u} (preSet (objEquiv z)) ≤ horn.{u} r i ∧ face (sufSet (objEquiv z)) ≤ L) ∨
      face (sufSet (objEquiv z)) ≤ K :=
  or_congr (mem_join z) ((mem_join z).trans ⟨fun h => h.2, fun h => ⟨le_top, h⟩⟩)

variable (W : MorphismProperty SSet.{u}) [W.RespectsIso] [W.IsStableUnderCobaseChange] [W.IsMultiplicative]
  (hW : ∀ (n : ℕ) (j : Fin (n + 1)), 0 < j → j < Fin.last n → W (horn.{u} n j).ι)

omit [W.IsMultiplicative] in
include hi hW in
/-- **Attaching one cell** `Δ[r] ⋆ [Q]` for a face `Q` of `L` not in `K` whose proper faces lie in `K`. -/
lemma cell_step {K : (Δ[m] : SSet.{u}).Subcomplex} {d : ℕ} (Q : Finset (Fin (m + 1))) (hQ : Q.card = d + 1)
    (hQL : face Q ≤ L) (hQK : ¬ face Q ≤ K) (hsub : ∀ S, S ⊂ Q → face S ≤ K) :
    W (Subcomplex.homOfLE (show hornDom i L K ≤ hornDom i L (K ⊔ face Q) from
      sup_le_sup_left (join_mono le_rfl le_sup_left) _)) := by
  have hr : 1 ≤ r := by have := i.2; have : 0 < i.val := hi; omega
  let cell := join (⊤ : (Δ[r] : SSet.{u}).Subcomplex) (face Q)
  have h1 : hornDom i L K ⊔ cell = hornDom i L (K ⊔ face Q) := by
    ext U z
    change (z ∈ (hornDom i L K).obj U ∨ (face (preSet (objEquiv z)) ≤ (⊤ : (Δ[r] : SSet.{u}).Subcomplex) ∧ face (sufSet (objEquiv z)) ≤ face Q)) ↔
      z ∈ (hornDom i L (K ⊔ face Q)).obj U
    rw [mem_hornDom, mem_hornDom, face_le_sup_face_iff, face_le_face_iff]
    constructor
    · rintro ((h | h) | ⟨-, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨le_top, h⟩
  have hKiff : ∀ S, S ⊆ Q → (face S ≤ K ↔ ¬ Q ⊆ S) := fun S hS =>
    ⟨fun h hQS => hQK (by rw [Finset.Subset.antisymm hS hQS] at h; exact h),
      fun h => hsub S (Finset.ssubset_iff_subset_ne.2 ⟨hS, fun e => h (e ▸ subset_rfl)⟩)⟩
  have h2 : hornDom i L K ⊓ cell = (horn (r + 1 + d) (hornVertex (d := d) i)).image (cellMap.{u} Q hQ) := by
    ext U z
    rw [mem_image_horn_iff]
    change z ∈ (hornDom i L K).obj U ∧ (face (preSet (objEquiv z)) ≤ (⊤ : (Δ[r] : SSet.{u}).Subcomplex) ∧ face (sufSet (objEquiv z)) ≤ face Q) ↔ _
    rw [mem_hornDom, face_le_face_iff, face_le_horn_iff hr]
    constructor
    · rintro ⟨h, -, hS⟩
      refine ⟨hS, ?_⟩
      rcases h with ⟨hP, -⟩ | hK
      · exact Or.inl hP
      · exact Or.inr ((hKiff _ hS).1 hK)
    · rintro ⟨hS, h⟩
      refine ⟨?_, le_top, hS⟩
      rcases h with hP | hQS
      · exact Or.inl ⟨hP, ((face_le_face_iff _ _).2 hS).trans hQL⟩
      · exact Or.inr ((hKiff _ hS).2 hQS)
  have h3 : cell = Subcomplex.range (cellMap.{u} (r := r) Q hQ) := (range_cellMap Q hQ).symm
  let sq : Subcomplex.BicartSq (hornDom i L K ⊓ cell) (hornDom i L K) cell (hornDom i L K ⊔ cell) :=
    { sup_eq := rfl, inf_eq := rfl }
  have hcell : W (Subcomplex.homOfLE sq.le₁₃) := by
    rw [homOfLE_congr W h2 h3 sq.le₁₃ (by rw [← h2, ← h3]; exact sq.le₁₃)]
    let E := cellMap.{u} (r := r) Q hQ
    let H := horn.{u} (r + 1 + d) (hornVertex (d := d) i)
    have : Mono (H.toImage E) := mono_of_mono_fac (H.toImage_ι E)
    have : IsIso (H.toImage E) := isIso_of_mono_of_epi _
    let e : Arrow.mk H.ι ≅ Arrow.mk (Subcomplex.homOfLE (by rw [← h2, ← h3]; exact sq.le₁₃ :
        H.image E ≤ Subcomplex.range E)) :=
      Arrow.isoMk (asIso (H.toImage E)) (asIso (Subcomplex.toRange E)) (by
        rw [← cancel_mono (Subcomplex.range E).ι]
        rfl)
    refine (W.arrow_mk_iso_iff e).1 (hW _ _ ?_ ?_)
    · exact show 0 < i.val from hi
    · show i.val < r + 1 + d; have := i.2; omega
  have hstep := MorphismProperty.of_isPushout (P := W) sq.isPushout hcell
  exact (homOfLE_congr W rfl h1 _ _).1 hstep

open Classical in
/-- The faces of `L` not in `K`. -/
noncomputable def missing (K : (Δ[m] : SSet.{u}).Subcomplex) : Finset (Finset (Fin (m + 1))) :=
  univ.filter fun S => face S ≤ L ∧ ¬ face S ≤ K

include hi hW in
/-- **The filtration**: the inclusion lies in every class containing the inner horn inclusions and
closed under isomorphisms, composition and cobase change. -/
theorem hornDom_mem (K : (Δ[m] : SSet.{u}).Subcomplex) (hKL : K ≤ L) :
    W (Subcomplex.homOfLE (hornDom_le i L hKL)) := by
  classical
  induction h : (missing L K).card using Nat.strong_induction_on generalizing K with
  | _ n ih =>
  rcases (missing L K).eq_empty_or_nonempty with he | hne
  · have hLK : L ≤ K := by
      intro U x hx
      have hxL : face (vset x) ≤ L := face_image_le (d := U.unop.len) hx
      have : face (vset x) ≤ K := by
        by_contra hc
        have : vset x ∈ missing L K := Finset.mem_filter.2 ⟨Finset.mem_univ _, hxL, hc⟩
        rw [he] at this; exact Finset.notMem_empty _ this
      exact this _ ((mem_face_iff_vset _ _).2 subset_rfl)
    have heq : hornDom i L K = join ⊤ L :=
      le_antisymm (hornDom_le i L hKL) ((join_mono le_rfl hLK).trans le_sup_right)
    rw [homOfLE_congr W heq rfl _ le_rfl, Subcomplex.homOfLE_refl]
    exact W.id_mem _
  · obtain ⟨Q, hQm, hmin⟩ := Finset.exists_min_image (missing L K) Finset.card hne
    obtain ⟨-, hQL, hQK⟩ := Finset.mem_filter.1 hQm
    have hQne : Q.Nonempty := by
      rcases Q.eq_empty_or_nonempty with rfl | h'
      · exact absurd (by rw [face_empty]; exact bot_le) hQK
      · exact h'
    obtain ⟨d, hQ⟩ : ∃ d, Q.card = d + 1 := ⟨Q.card - 1, by have := hQne.card_pos; omega⟩
    have hsub : ∀ S, S ⊂ Q → face S ≤ K := fun S hS => by
      by_contra hc
      have hSm : S ∈ missing L K := Finset.mem_filter.2 ⟨Finset.mem_univ _,
        ((face_le_face_iff _ _).2 hS.subset).trans hQL, hc⟩
      exact absurd (hmin S hSm) (not_le.2 (Finset.card_lt_card hS))
    have hK'L : K ⊔ face Q ≤ L := sup_le hKL hQL
    have hlt : (missing L (K ⊔ face Q)).card < n := by
      rw [← h]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun S hS => ?_, fun e => ?_⟩)
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hS
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, fun h3 => h2 (h3.trans le_sup_left)⟩
      · rw [← e] at hQm
        exact (Finset.mem_filter.1 hQm).2.2 le_sup_right
    have hrest := ih _ hlt (K ⊔ face Q) hK'L rfl
    have hcell := cell_step i hi L W hW Q hQ hQL hQK hsub
    have hcomp := W.comp_mem _ _ hcell hrest
    rwa [Subcomplex.homOfLE_comp] at hcomp

end Filtration

/-- **The right-horn inner filtration**: `(Λ^i[r] ⋆ L) ∪ (Δ[r] ⋆ K) ↪ Δ[r] ⋆ L` is inner anodyne for
face complexes `K ⊆ L ⊆ Δ[m]` (possibly empty) and `0 < i ≤ r`. -/
theorem hornDom_innerAnodyne (i : Fin (r + 1)) (hi : 0 < i) {K L : (Δ[m] : SSet.{u}).Subcomplex}
    (hKL : K ≤ L) : innerAnodyneExtensions (Subcomplex.homOfLE (hornDom_le i L hKL)) :=
  hornDom_mem i hi L innerAnodyneExtensions (fun _ _ h0 hn => innerAnodyneExtensions.horn_ι h0 hn) K hKL

/-- **Inner fibrations lift against the right-horn join inclusion**, over any prescribed base map and
fixing the whole domain. -/
theorem hornDom_hasLiftingProperty (i : Fin (r + 1)) (hi : 0 < i) {K L : (Δ[m] : SSet.{u}).Subcomplex}
    (hKL : K ≤ L) {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] :
    HasLiftingProperty (Subcomplex.homOfLE (hornDom_le i L hKL)) p :=
  hornDom_innerAnodyne i hi hKL p (by rwa [← innerFibration_iff])

end OrdJoin

end StableAdams.SectionedFibrationClassification
