module

public import StableAdams.AlgebraicTopology.Quasicategory.Slice.VertexSlice
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornCell
import StableAdams.AlgebraicTopology.Quasicategory.Slice.RelativeRightFibration
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.SourceLift

@[expose] public section

/-!
# Relative initial horns with an invertible first edge

Let `p : E → S` be an inner fibration over a quasicategory. If the edge `01` of a relative
`Λ^0[n]` problem (`n ≥ 2`) has an inverse and both inverse triangles in `E`, the problem has a filler
over the given base simplex. Writing `Δ[n] = Δ[1] ⋆ L` with `L = Δ^{2, …, n}` and `K = ∂L`, the horn is
`(Δ[1] ⋆ K) ∪ (Δ^{0} ⋆ L)`; the horn data give an edge `ρ` of `D = E_{/K} ×_{S_{/K}} S_{/L}` over the
first edge and a vertex of `E_{/L}` over its source, and the inverse-triangle source lift through the
right fibrations `q : E_{/L} → D` and `r : D → E` produces the filler.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace OrdJoin

universe u

open SSet SSet.stdSimplex

variable {m : ℕ}

/-- The face `{0}` of `Δ[1]`. -/
abbrev face0 : (Δ[1] : SSet.{u}).Subcomplex := face {0}

lemma join_face0_top_le_horn :
    join (face0.{u}) (⊤ : (Δ[m] : SSet.{u}).Subcomplex) ≤ horn (1 + 1 + m) 0 := by
  intro U z hz
  rw [mem_horn_iff_notMem_range (d := U.unop.len)]
  refine ⟨⟨1, by omega⟩, by simp [Fin.ext_iff], fun ⟨l, hl⟩ => ?_⟩
  have : (1 : Fin 2) ∈ preSet (objEquiv z) := (mem_preSet _ _).2 ⟨l, hl.trans (Fin.ext rfl)⟩
  have := (face_le_face_iff _ _).1 hz.1 this
  simp at this

lemma join_top_boundary_le_horn :
    join (⊤ : (Δ[1] : SSet.{u}).Subcomplex) (boundary.{u} m) ≤ horn (1 + 1 + m) 0 := by
  intro U z hz
  obtain ⟨t, -, ht⟩ := Finset.exists_of_ssubset
    (Finset.ssubset_univ_iff.2 ((face_le_boundary_iff _).1 hz.2))
  rw [mem_horn_iff_notMem_range (d := U.unop.len)]
  refine ⟨suf 1 t, fun h => by
    have h' : (1 + 1 + t.val : ℕ) = 0 := congrArg Fin.val h
    omega, fun ⟨l, hl⟩ => ht ((mem_sufSet _ _).2 ⟨l, hl⟩)⟩

/-- **`Λ^0[n] = (Δ[1] ⋆ ∂L) ∪ (Δ^{0} ⋆ L)`**, meeting in `Δ^{0} ⋆ ∂L`. -/
lemma hornZero_bicartSq : Subcomplex.BicartSq
    (join (face0.{u}) (boundary.{u} m))
    (join (⊤ : (Δ[1] : SSet.{u}).Subcomplex) (boundary.{u} m))
    (join (face0.{u}) (⊤ : (Δ[m] : SSet.{u}).Subcomplex)) (horn (1 + 1 + m) 0) where
  sup_eq := by
    refine le_antisymm (sup_le join_top_boundary_le_horn join_face0_top_le_horn) ?_
    intro U z hz
    obtain ⟨v, hv0, hv⟩ := (mem_horn_iff_notMem_range (d := U.unop.len) z _).1 hz
    by_cases hvr : v.val < 1 + 1
    · right
      refine ⟨(face_le_face_iff _ _).2 fun i hi => ?_, le_top⟩
      obtain ⟨l, hl⟩ := (mem_preSet _ _).1 hi
      simp only [Finset.mem_singleton]
      by_contra hi0
      have hi1 : i = 1 := by
        fin_cases i
        · exact absurd rfl hi0
        · rfl
      subst hi1
      have hv1 : v.val ≠ 0 := fun h => hv0 (Fin.ext h)
      exact hv ⟨l, hl.trans (Fin.ext (by change ((1 : Fin 2) : ℕ) = v.val; simp; omega))⟩
    · left
      refine ⟨le_top, (face_le_boundary_iff _).2 fun e => hv ?_⟩
      have : (⟨v.val - (1 + 1), by omega⟩ : Fin (m + 1)) ∈ sufSet (objEquiv z) := by
        rw [e]; exact Finset.mem_univ _
      obtain ⟨l, hl⟩ := (mem_sufSet _ _).1 this
      exact ⟨l, hl.trans (Fin.ext (by simp [suf]; omega))⟩
  inf_eq := by rw [join_inf_join, top_inf_eq, inf_top_eq]

/-- The vertex `0 : Δ[0] → {0} ⊆ Δ[1]`. -/
def vertex0 : (Δ[0] : SSet.{u}) ⟶ (face0.{u} : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
    rintro U _ ⟨x, rfl⟩
    refine (mem_face_iff_vset _ _).2 fun j hj => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hj
    simp only [Finset.mem_singleton]
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom ((objEquiv x).toOrderHom k) = 0
    generalize (objEquiv x).toOrderHom k = t
    fin_cases t
    rfl)

lemma vertex0_ι : vertex0.{u} ≫ face0.ι = stdSimplex.δ (1 : Fin 2) := rfl

instance : IsIso vertex0.{u} := by
  have : ∀ U, IsIso (vertex0.{u}.app U) := fun U => by
    refine (isIso_iff_bijective _).2 ⟨fun x y _ => ?_, fun z => ?_⟩
    · apply objEquiv.injective
      ext k : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    · refine ⟨objEquiv.symm (SimplexCategory.const _ _ 0), Subtype.ext (objEquiv.injective ?_)⟩
      ext k : 3
      have hz := (mem_face_iff_vset _ _).1 z.2 (Finset.mem_image_of_mem _ (Finset.mem_univ k))
      simp only [Finset.mem_singleton] at hz
      exact (show (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 from rfl).trans hz.symm
  exact NatIso.isIso_of_isIso_app _

instance isIso_join_top_top_ι' {r m : ℕ} :
    IsIso (join (⊤ : (Δ[r] : SSet.{u}).Subcomplex) (⊤ : (Δ[m] : SSet.{u}).Subcomplex)).ι := by
  have : ∀ U, IsIso ((join (⊤ : (Δ[r] : SSet.{u}).Subcomplex) (⊤ : (Δ[m] : SSet.{u}).Subcomplex)).ι.app U) :=
    fun U => (isIso_iff_bijective _).2 ⟨fun a b e => Subtype.ext e, fun z => ⟨⟨z, le_top, le_top⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The edge `01` of `Λ^0[n]`. -/
def hornEdge01 : (Δ[1] : SSet.{u}) ⟶ (horn.{u} (1 + 1 + m) 0 : SSet.{u}) :=
  (Subcomplex.topIso _).inv ≫ preInclA ⊤ (boundary m) ≫ Subcomplex.homOfLE join_top_boundary_le_horn

/-- **Relative initial horns with an invertible first edge have fillers**: for an inner fibration
`p : E → S` over a quasicategory, a relative `Λ^0[n]` problem (`n = m + 2 ≥ 2`) whose edge `01` is
`e`, given `g` and the inverse triangles `α = (e, g, 1)` and `β = (g, e, 1)` in `E`, has a filler over
the given base simplex. -/
theorem hornZero_lift {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    (a : (horn.{u} (1 + 1 + m) 0 : SSet.{u}) ⟶ E) (b : (Δ[1 + 1 + m] : SSet.{u}) ⟶ S)
    (hab : a ≫ p = (horn (1 + 1 + m) 0).ι ≫ b) (e : (Δ[1] : SSet.{u}) ⟶ E) (he : hornEdge01 ≫ a = e)
    (g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = e) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = e)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e) :
    ∃ l : (Δ[1 + 1 + m] : SSet.{u}) ⟶ E, (horn (1 + 1 + m) 0).ι ≫ l = a ∧ l ≫ p = b := by
  let Λ := horn.{u} (1 + 1 + m) 0
  let T1 := (⊤ : (Δ[1] : SSet.{u}).Subcomplex)
  let Lt := (⊤ : (Δ[m] : SSet.{u}).Subcomplex)
  let K := boundary.{u} m
  have hKL : K ≤ Lt := le_top
  let G : (join face0 Lt : SSet.{u}) ⟶ E := Subcomplex.homOfLE join_face0_top_le_horn ≫ a
  let τ : (Lt : SSet.{u}) ⟶ E := sufIncl face0 Lt ≫ G
  let H : (join T1 K : SSet.{u}) ⟶ E := Subcomplex.homOfLE join_top_boundary_le_horn ≫ a
  have hH : sufIncl T1 K ≫ H = Subcomplex.homOfLE hKL ≫ τ := rfl
  let jι := (join T1 Lt).ι
  have : IsIso jι := isIso_join_top_top_ι'
  let Jb : (join T1 Lt : SSet.{u}) ⟶ S := jι ≫ b
  have hJb : sufIncl T1 Lt ≫ Jb = τ ≫ p := by
    change sufIncl face0 Lt ≫ Subcomplex.homOfLE join_face0_top_le_horn ≫ Λ.ι ≫ b = _
    rw [← hab]; rfl
  let b₁ := (Subcomplex.topIso _).inv ≫ restrictJoin H hH
  let b₂ := (Subcomplex.topIso _).inv ≫ restrictJoin Jb hJb
  have hHp : H ≫ p = Subcomplex.homOfLE (join_mono le_rfl hKL) ≫ Jb := by
    change Subcomplex.homOfLE join_top_boundary_le_horn ≫ a ≫ p = _
    rw [hab]; rfl
  have w : b₁ ≫ postK p hKL τ = b₂ ≫ resS p hKL τ := by
    change (Subcomplex.topIso _).inv ≫ restrictJoin H hH ≫ slicePost K _ p =
      (Subcomplex.topIso _).inv ≫ restrictJoin Jb hJb ≫ sliceRestrict hKL (τ ≫ p)
    rw [← restrictJoin_comp, ← restrictJoin_restrict, restrictJoin_congr hHp]
  let ρ := relLift p hKL τ b₁ b₂ w
  have hρr : ρ ≫ relR p hKL τ = e := by
    change (Subcomplex.topIso _).inv ≫ restrictJoin H hH ≫ sliceProj K _ = e
    rw [restrictJoin_sliceProj, ← he]; rfl
  let z₀ := vertex0 ≫ restrictJoin G rfl
  have hδ : stdSimplex.δ (1 : Fin 2) ≫ (Subcomplex.topIso _).inv =
      vertex0 ≫ Subcomplex.homOfLE (le_top : face0.{u} ≤ T1) := by
    rw [← cancel_mono T1.ι, Category.assoc, Subcomplex.topIso_inv_ι]; rfl
  have r1 : restrictJoin G rfl ≫ sliceRestrict hKL τ = restrictJoin
      (Subcomplex.homOfLE (join_mono le_rfl hKL) ≫ G)
      (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc]) := (restrictJoin_restrict hKL G rfl).symm
  have r2 : Subcomplex.homOfLE (le_top : face0.{u} ≤ T1) ≫ restrictJoin H hH = restrictJoin
      (Subcomplex.homOfLE (join_mono (le_top : face0.{u} ≤ T1) le_rfl) ≫ H)
      (by rw [← Category.assoc]; exact hH) := (restrictJoin_homOfLE le_top H hH).symm
  have r3 : restrictJoin G rfl ≫ slicePost Lt τ p = restrictJoin (G ≫ p)
      (by rw [← Category.assoc]) := (restrictJoin_comp G rfl p).symm
  have r4 : Subcomplex.homOfLE (le_top : face0.{u} ≤ T1) ≫ restrictJoin Jb hJb = restrictJoin
      (Subcomplex.homOfLE (join_mono (le_top : face0.{u} ≤ T1) le_rfl) ≫ Jb)
      (by rw [← Category.assoc]; exact hJb) := (restrictJoin_homOfLE le_top Jb hJb).symm
  have hz : z₀ ≫ relQ p hKL τ = stdSimplex.δ 1 ≫ ρ := by
    refine relPullback_hom_ext p hKL τ ?_ ?_
    · change vertex0 ≫ (restrictJoin G rfl ≫ sliceRestrict hKL τ) =
        (stdSimplex.δ 1 ≫ (Subcomplex.topIso _).inv) ≫ restrictJoin H hH
      rw [r1, hδ]
      exact (congrArg (vertex0 ≫ ·) ((restrictJoin_congr rfl _ _).trans r2.symm)).trans
        (Category.assoc _ _ _).symm
    · change vertex0 ≫ (restrictJoin G rfl ≫ slicePost Lt τ p) =
        (stdSimplex.δ 1 ≫ (Subcomplex.topIso _).inv) ≫ restrictJoin Jb hJb
      rw [r3, hδ]
      refine (congrArg (vertex0 ≫ ·) ((restrictJoin_congr ?_ _ _).trans r4.symm)).trans
        (Category.assoc _ _ _).symm
      change Subcomplex.homOfLE join_face0_top_le_horn ≫ a ≫ p = _
      rw [hab]; rfl
  obtain ⟨hE, -, hr⟩ := relR_rightFibration p hKL τ
  obtain ⟨F, hF₁, hF₂⟩ := rightFibration_source_lift (relQ p hKL τ) (relR p hKL τ)
    (relQ_rightFibration p hKL τ) hr ρ g α β (hα₂.trans hρr.symm) hα₀ (by rw [hα₁, hρr])
    hβ₂ (hβ₀.trans hρr.symm) (by rw [hβ₁, hρr]) z₀ hz
  let φ : (T1 : SSet.{u}) ⟶ slice Lt τ := T1.ι ≫ F
  have hTι : T1.ι ≫ (Subcomplex.topIso _).inv = 𝟙 _ := (Subcomplex.topIso _).hom_inv_id
  refine ⟨inv jι ≫ glue φ, ?_, ?_⟩
  · refine (hornZero_bicartSq (m := m)).isPushout.hom_ext ?_ ?_
    · have e2 : Subcomplex.homOfLE (hornZero_bicartSq (m := m)).le₂₄ ≫ Λ.ι ≫ inv jι =
          Subcomplex.homOfLE (join_mono le_rfl hKL) := by
        rw [← cancel_mono jι, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]; rfl
      calc Subcomplex.homOfLE (hornZero_bicartSq (m := m)).le₂₄ ≫ Λ.ι ≫ inv jι ≫ glue φ
          = (Subcomplex.homOfLE (hornZero_bicartSq (m := m)).le₂₄ ≫ Λ.ι ≫ inv jι) ≫ glue φ := by
            simp only [Category.assoc]
        _ = Subcomplex.homOfLE (join_mono le_rfl hKL) ≫ glue φ := by rw [e2]
        _ = H := by
          refine eq_of_restrictJoin_eq (τ := Subcomplex.homOfLE hKL ≫ τ)
            (by rw [← Category.assoc, sufIncl_homOfLE, Category.assoc, sufIncl_glue]) hH ?_
          rw [restrictJoin_restrict hKL _ (sufIncl_glue φ), restrictJoin_glue]
          change T1.ι ≫ (F ≫ relQ p hKL τ) ≫ relFst p hKL τ = _
          rw [hF₂]
          change T1.ι ≫ (Subcomplex.topIso _).inv ≫ restrictJoin H hH = _
          simp only [← Category.assoc, hTι, Category.id_comp]
    · have e3 : Subcomplex.homOfLE (hornZero_bicartSq (m := m)).le₃₄ ≫ Λ.ι ≫ inv jι =
          Subcomplex.homOfLE (join_mono (le_top : face0.{u} ≤ T1) le_rfl) := by
        rw [← cancel_mono jι, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]; rfl
      calc Subcomplex.homOfLE (hornZero_bicartSq (m := m)).le₃₄ ≫ Λ.ι ≫ inv jι ≫ glue φ
          = (Subcomplex.homOfLE (hornZero_bicartSq (m := m)).le₃₄ ≫ Λ.ι ≫ inv jι) ≫ glue φ := by
            simp only [Category.assoc]
        _ = Subcomplex.homOfLE (join_mono (le_top : face0.{u} ≤ T1) le_rfl) ≫ glue φ := by rw [e3]
        _ = G := by
          refine eq_of_restrictJoin_eq (τ := τ)
            (by rw [← Category.assoc]; exact sufIncl_glue φ) rfl ?_
          rw [restrictJoin_homOfLE le_top _ (sufIncl_glue φ), restrictJoin_glue]
          rw [← cancel_epi vertex0]
          change (vertex0 ≫ face0.ι) ≫ F = z₀
          rw [vertex0_ι, hF₁]
  · rw [← cancel_epi jι, Category.assoc, IsIso.hom_inv_id_assoc]
    refine eq_of_restrictJoin_eq (τ := τ ≫ p) (by rw [← Category.assoc, sufIncl_glue]) hJb ?_
    rw [restrictJoin_comp _ (sufIncl_glue φ) p, restrictJoin_glue]
    change T1.ι ≫ (F ≫ relQ p hKL τ) ≫ relSnd p hKL τ = _
    rw [hF₂]
    change T1.ι ≫ (Subcomplex.topIso _).inv ≫ restrictJoin Jb hJb = _
    simp only [← Category.assoc, hTι, Category.id_comp]
    rfl

end OrdJoin

end StableAdams.SectionedFibrationClassification
