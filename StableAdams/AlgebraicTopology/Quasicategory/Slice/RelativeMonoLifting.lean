module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.RelativeRightFibration
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Relative suffix slices: lifting against arbitrary monomorphisms, and right mapping maps

For an arbitrary subcomplex `Λ ⊆ Δ[n]`, a lifting problem for `q : E_{/L} → E_{/K} ×_{S_{/K}} S_{/L}`
against `Λ ↪ Δ[n]` reduces to a lifting problem for `p` against `(Λ ⋆ L) ∪ (Δ[n] ⋆ K) ↪ Δ[n] ⋆ L`
(generalizing the horn case of `relQ_hasLiftingProperty`, by the same gluing argument).
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex

variable {r m : ℕ}

/-- `(Λ ⋆ L) ∪ (Δ[n] ⋆ K)`. -/
def gDom {n : ℕ} (Λ : (Δ[n] : SSet.{u}).Subcomplex) (L K : (Δ[m] : SSet.{u}).Subcomplex) :
    (Δ[n + 1 + m] : SSet.{u}).Subcomplex :=
  join Λ L ⊔ join ⊤ K

lemma gDom_le {n : ℕ} (Λ : (Δ[n] : SSet.{u}).Subcomplex) (L : (Δ[m] : SSet.{u}).Subcomplex)
    {K : (Δ[m] : SSet.{u}).Subcomplex} (hKL : K ≤ L) : gDom Λ L K ≤ join ⊤ L :=
  sup_le (join_mono le_top le_rfl) (join_mono le_rfl hKL)

variable {E S : SSet.{u}} (p : E ⟶ S) {K L : (Δ[m] : SSet.{u}).Subcomplex} (h : K ≤ L)
  (τ : (L : SSet.{u}) ⟶ E)

/-- **A lifting problem for `q` against `Λ ↪ Δ[n]` reduces to lifting `p` against
`(Λ ⋆ L) ∪ (Δ[n] ⋆ K) ↪ Δ[n] ⋆ L`** (any subcomplex `Λ`). -/
theorem relQ_hasLiftingProperty_gen {n : ℕ} (Λ : (Δ[n] : SSet.{u}).Subcomplex)
    (hΛ : HasLiftingProperty (Subcomplex.homOfLE (gDom_le Λ L h)) p) :
    HasLiftingProperty Λ.ι (relQ p h τ) := by
  constructor
  intro t b sq
  let T := (⊤ : (Δ[n] : SSet.{u}).Subcomplex)
  let F := glue t
  have hF : sufIncl Λ L ≫ F = τ := sufIncl_glue t
  let b₁ : (T : SSet.{u}) ⟶ slice K (Subcomplex.homOfLE h ≫ τ) := T.ι ≫ b ≫ relFst p h τ
  let b₂ : (T : SSet.{u}) ⟶ slice L (τ ≫ p) := T.ι ≫ b ≫ relSnd p h τ
  let G₁ := glue b₁
  let G₂ := glue b₂
  have e1 : t ≫ sliceRestrict h τ = Subcomplex.homOfLE (le_top : Λ ≤ T) ≫ b₁ := by
    change t ≫ relQ p h τ ≫ relFst p h τ = Λ.ι ≫ b ≫ relFst p h τ
    rw [← Category.assoc, sq.w, Category.assoc]
  have e2 : t ≫ slicePost L τ p = Subcomplex.homOfLE (le_top : Λ ≤ T) ≫ b₂ := by
    change t ≫ relQ p h τ ≫ relSnd p h τ = Λ.ι ≫ b ≫ relSnd p h τ
    rw [← Category.assoc, sq.w, Category.assoc]
  have e3 : b₁ ≫ postK p h τ = b₂ ≫ resS p h τ := by
    change T.ι ≫ b ≫ relFst p h τ ≫ postK p h τ = T.ι ≫ b ≫ relSnd p h τ ≫ resS p h τ
    rw [relFst_postK]
  let bsq : Subcomplex.BicartSq (join Λ K) (join Λ L) (join T K) (gDom Λ L K) :=
    { sup_eq := rfl
      inf_eq := by rw [join_inf_join, inf_top_eq, inf_eq_right.2 h] }
  have agree : Subcomplex.homOfLE bsq.le₁₂ ≫ F = Subcomplex.homOfLE bsq.le₁₃ ≫ G₁ := by
    refine eq_of_restrictJoin_eq (τ := Subcomplex.homOfLE h ≫ τ)
      (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, hF])
      (by rw [← Category.assoc]; exact sufIncl_glue b₁) ?_
    rw [restrictJoin_restrict h F hF, restrictJoin_congr rfl _ (sufIncl_glue t), restrictJoin_glue,
      restrictJoin_homOfLE (le_top : Λ ≤ T) G₁ (sufIncl_glue b₁), restrictJoin_glue, e1]
  let G : (gDom Λ L K : SSet.{u}) ⟶ E := bsq.isPushout.desc F G₁ agree
  have hGl : Subcomplex.homOfLE bsq.le₂₄ ≫ G = F := bsq.isPushout.inl_desc _ _ _
  have hGr : Subcomplex.homOfLE bsq.le₃₄ ≫ G = G₁ := bsq.isPushout.inr_desc _ _ _
  have wsq : G ≫ p = Subcomplex.homOfLE (gDom_le Λ L h) ≫ G₂ := by
    refine bsq.isPushout.hom_ext ?_ ?_
    · rw [← Category.assoc, hGl, Subcomplex.homOfLE_comp_assoc]
      refine eq_of_restrictJoin_eq (τ := τ ≫ p) (by rw [← Category.assoc, hF])
        (by rw [← Category.assoc]; exact sufIncl_glue b₂) ?_
      rw [restrictJoin_comp F hF p, restrictJoin_congr rfl _ (sufIncl_glue t), restrictJoin_glue,
        restrictJoin_homOfLE (le_top : Λ ≤ T) G₂ (sufIncl_glue b₂), restrictJoin_glue, e2]
    · rw [← Category.assoc, hGr, Subcomplex.homOfLE_comp_assoc]
      refine eq_of_restrictJoin_eq (τ := Subcomplex.homOfLE h ≫ τ ≫ p)
        (by rw [← Category.assoc, sufIncl_glue b₁, Category.assoc])
        (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, sufIncl_glue b₂]) ?_
      rw [restrictJoin_comp G₁ (sufIncl_glue b₁) p, restrictJoin_glue,
        restrictJoin_restrict h G₂ (sufIncl_glue b₂), restrictJoin_glue]
      exact e3
  have csq : CommSq G (Subcomplex.homOfLE (gDom_le Λ L h)) p G₂ := ⟨wsq⟩
  let l := csq.lift
  have hl1 : Subcomplex.homOfLE (gDom_le Λ L h) ≫ l = G := csq.fac_left
  have hl2 : l ≫ p = G₂ := csq.fac_right
  have hl : sufIncl T L ≫ l = τ := by
    calc sufIncl T L ≫ l = sufIncl Λ L ≫ Subcomplex.homOfLE bsq.le₂₄ ≫
          (Subcomplex.homOfLE (gDom_le Λ L h) ≫ l) := rfl
      _ = τ := by rw [hl1, hGl, hF]
  have hTL : Subcomplex.homOfLE (join_mono (le_top : Λ ≤ T) le_rfl) ≫ l = F := by
    rw [← hGl, ← hl1]; rfl
  have hKL : Subcomplex.homOfLE (join_mono (le_rfl : T ≤ T) h) ≫ l = G₁ := by
    rw [← hGr, ← hl1]; rfl
  refine ⟨⟨{ l := (Subcomplex.topIso _).inv ≫ restrictJoin l hl, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change Subcomplex.homOfLE (le_top : Λ ≤ T) ≫ restrictJoin l hl = t
    rw [← restrictJoin_homOfLE (le_top : Λ ≤ T) l hl, restrictJoin_congr hTL _ hF]
    exact restrictJoin_glue t
  · refine relPullback_hom_ext p h τ ?_ ?_
    · change (Subcomplex.topIso _).inv ≫ restrictJoin l hl ≫ sliceRestrict h τ = b ≫ relFst p h τ
      rw [← restrictJoin_restrict h l hl, restrictJoin_congr hKL _ (sufIncl_glue b₁), restrictJoin_glue]
      change (Subcomplex.topIso _).inv ≫ T.ι ≫ b ≫ relFst p h τ = _
      rw [← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]
    · change (Subcomplex.topIso _).inv ≫ restrictJoin l hl ≫ slicePost L τ p = b ≫ relSnd p h τ
      rw [← restrictJoin_comp l hl p, restrictJoin_congr hl2 _ (sufIncl_glue b₂), restrictJoin_glue]
      change (Subcomplex.topIso _).inv ≫ T.ι ≫ b ≫ relSnd p h τ = _
      rw [← Category.assoc, Subcomplex.topIso_inv_ι, Category.id_comp]

end OrdJoin

end StableAdams.SectionedFibrationClassification
