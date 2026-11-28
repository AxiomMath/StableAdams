module

public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.BaseInsertion
public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.HornCriterion
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.EdgeInverse

@[expose] public section

/-!
# Composites of coCartesian edges

Let `p : E → S` be an inner fibration over a quasicategory and `σ : Δ[2] → E` a triangle whose
edges `f = σ|01` and `g = σ|12` are `p`-coCartesian. Then `h = σ|02` is `p`-coCartesian. Given a
relative `Λ^0[n]` problem `a` over `β` with first edge `h` (`n = q + 2`), insert the vertex `1`: one
base extension `b : Δ[n + 1] → S` of `β` on `F₁ = [n + 1] ∖ {1}` and of `pσ` on `[012]` is fixed;
the total map starts as `a` on its horn inside `F₁` together with `σ`; one attaches
`[{0,1} ∪ J]` (`J ⊆ T` nonempty) along `Λ^0` with first edge `f`, then `[{0,1,2} ∪ J]` (`J ⊊ T`)
along `Λ^0` with first edge `f`, then `[{1,2} ∪ T]` along `Λ^0` with first edge `g`; the domain now
contains `Λ^1[n + 1]`, which is lifted over `b`, and its face `F₁` is the filler. The prefix-slice
horn criterion concludes.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace CompFilt

universe u

open SSet SSet.stdSimplex OrdJoin FaceFill Finset PrefixSlice

variable {q : ℕ}

/-! ### Enumerations at small indices -/

lemma e_zero_of_min (V : Finset (Fin (q + 4))) {d : ℕ} (hV : V.card = d + 1) (c : Fin (q + 4)) (hc : c ∈ V)
    (hmin : ∀ v ∈ V, ¬ v < c) : V.orderEmbOfFin hV 0 = c :=
  orderEmbOfFin_eq_of_card V hV c hc 0 (by omega)
    (card_eq_zero.2 (filter_eq_empty_iff.2 fun v hv => hmin v hv))

lemma e_one_of (V : Finset (Fin (q + 4))) {d : ℕ} (hV : V.card = d + 1) (h1 : 1 < d + 1) (c c' : Fin (q + 4))
    (hc : c ∈ V) (hc' : c' ∈ V) (hlt : c' < c) (honly : ∀ v ∈ V, v < c → v = c') :
    V.orderEmbOfFin hV ⟨1, h1⟩ = c := by
  refine orderEmbOfFin_eq_of_card V hV c hc 1 h1 (card_eq_one.2 ⟨c', ?_⟩)
  ext v
  simp only [mem_filter, mem_singleton]
  exact ⟨fun ⟨hv, hvc⟩ => honly v hv hvc, fun e => e ▸ ⟨hc', hlt⟩⟩

lemma e_c01_zero (J : Finset (Fin (q + 4))) {d : ℕ} (hc : (c01 q J).card = d + 1) :
    (c01 q J).orderEmbOfFin hc 0 = x0 q :=
  e_zero_of_min _ hc _ (mem_c01.2 (Or.inl (by simp [x0]))) fun v _ h => by
    rw [Fin.lt_def] at h; simp [x0] at h

lemma e_c012_zero (J : Finset (Fin (q + 4))) {d : ℕ} (hc : (c012 q J).card = d + 1) :
    (c012 q J).orderEmbOfFin hc 0 = x0 q :=
  e_zero_of_min _ hc _ (mem_c012.2 (Or.inl (by simp [x0]))) fun v _ h => by
    rw [Fin.lt_def] at h; simp [x0] at h

lemma e_c12_zero {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) {d : ℕ} (hc : (c12 q J).card = d + 1) :
    (c12 q J).orderEmbOfFin hc 0 = x1 q :=
  e_zero_of_min _ hc _ (mem_c12.2 (Or.inl rfl)) fun v hv h => by
    have h₁ : v.val < 1 := h
    rcases mem_c12.1 hv with h' | h' | h'
    · omega
    · omega
    · have := hJT v h'; omega

lemma e_c01_one {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) {d : ℕ} (hc : (c01 q J).card = d + 1)
    (h1 : 1 < d + 1) : (c01 q J).orderEmbOfFin hc ⟨1, h1⟩ = x1 q :=
  e_one_of _ hc h1 _ (x0 q) (mem_c01.2 (Or.inl (by simp [x1]))) (mem_c01.2 (Or.inl (by simp [x0])))
    (show (0 : ℕ) < 1 by omega) fun v hv h => by
      have h₁ : v.val < 1 := h
      apply Fin.ext
      change v.val = 0
      rcases mem_c01.1 hv with h' | h'
      · omega
      · have := hJT v h'; omega

lemma e_c012_one {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) {d : ℕ} (hc : (c012 q J).card = d + 1)
    (h1 : 1 < d + 1) : (c012 q J).orderEmbOfFin hc ⟨1, h1⟩ = x1 q :=
  e_one_of _ hc h1 _ (x0 q) (mem_c012.2 (Or.inl (by simp [x1]))) (mem_c012.2 (Or.inl (by simp [x0])))
    (show (0 : ℕ) < 1 by omega) fun v hv h => by
      have h₁ : v.val < 1 := h
      apply Fin.ext
      change v.val = 0
      rcases mem_c012.1 hv with h' | h'
      · omega
      · have := hJT v h'; omega

lemma e_c12_one' {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) {d : ℕ} (hc : (c12 q J).card = d + 1)
    (h1 : 1 < d + 1) : (c12 q J).orderEmbOfFin hc ⟨1, h1⟩ = x2 q :=
  orderEmbOfFin_eq_of_card _ hc _ (mem_c12.2 (Or.inr (Or.inl rfl))) 1 h1 (filter_lt_c12_x2 hJT)

lemma two_le_card_c01 (J : Finset (Fin (q + 4))) : 2 ≤ (c01 q J).card := by
  refine le_trans (by rw [card_insert_of_notMem, card_singleton]; simp [x0, x1, Fin.ext_iff])
    (card_le_card (s := {x0 q, x1 q}) fun v hv => ?_)
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact mem_c01.2 (Or.inl (by simp [x0]))
  · exact mem_c01.2 (Or.inl (by simp [x1]))

lemma three_le_card_c01 {J : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) : 3 ≤ (c01 q J).card := by
  obtain ⟨hJT, ⟨t, ht⟩⟩ := mem_J1.1 hJ
  have h3 := hJT t ht
  refine le_trans (by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, x1, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, x0, x1, Fin.ext_iff]; omega)
    (card_le_card (s := {x0 q, x1 q, t}) fun v hv => ?_)
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact mem_c01.2 (Or.inl (by simp [x0]))
  · exact mem_c01.2 (Or.inl (by simp [x1]))
  · exact mem_c01.2 (Or.inr ht)

/-! ### The horn of `F₁` -/

/-- The facets of `Λ^0[F₁]`. -/
def PH : Set (Finset (Fin (q + 4))) := {U | ∃ v : Fin (q + 4), 2 ≤ v.val ∧ U = (F1 q).erase v}

lemma e_F1_zero : (F1 q).orderEmbOfFin card_F1 0 = x0 q :=
  e_zero_of_min _ card_F1 _ (mem_F1.2 (by simp [x0])) fun v _ h => by
    rw [Fin.lt_def] at h; simp [x0] at h

lemma hornCond_F1 (W : Finset (Fin (q + 4))) :
    HornCond (F1 q) card_F1 0 W ↔ ∃ v : Fin (q + 4), 2 ≤ v.val ∧ W ⊆ (F1 q).erase v := by
  unfold HornCond
  rw [exists_ne_iff, e_F1_zero]
  constructor
  · rintro ⟨hW, v, hvF, hv0, hvW⟩
    have h1 := mem_F1.1 hvF
    have h0 : v.val ≠ 0 := fun e => hv0 (Fin.ext e)
    exact ⟨v, by omega, fun w hw => mem_erase.2 ⟨fun e => hvW (e ▸ hw), hW hw⟩⟩
  · rintro ⟨v, hv2, hWv⟩
    exact ⟨hWv.trans (erase_subset _ _), v, mem_F1.2 (by omega), fun e => by rw [e] at hv2; simp [x0] at hv2,
      fun h => (mem_erase.1 (hWv h)).1 rfl⟩

lemma mem_PH_iff {U : SimplexCategoryᵒᵖ} (z : (Δ[q + 3] : SSet.{u}).obj U) :
    z ∈ (ofFaces (PH (q := q))).obj U ↔ HornCond (F1 q) card_F1 0 (vset z) := by
  rw [hornCond_F1]
  constructor
  · rintro ⟨W, ⟨v, hv, rfl⟩, hz⟩; exact ⟨v, hv, hz⟩
  · rintro ⟨v, hv, hz⟩; exact ⟨_, ⟨v, hv, rfl⟩, hz⟩

/-- `Λ^0[q + 2] → Λ^0[F₁]`, an isomorphism. -/
noncomputable def hornP : (horn.{u} (q + 2) 0 : SSet.{u}) ⟶ ((ofFaces (PH (q := q)) : Subcomplex _) : SSet.{u}) :=
  hornToD (F1 q) card_F1 0 (ofFaces PH) fun _ z hz => (mem_PH_iff z).2 hz

instance : IsIso (hornP.{u} (q := q)) :=
  isIso_hornToD _ _ _ _ _ fun _ z hz => (mem_PH_iff z).1 hz

lemma faceEmb_F1 : faceEmb.{u} (F1 q) card_F1 = stdSimplex.δ 1 := by
  rw [faceEmb, emb_F1]; rfl

lemma hornP_ι : hornP.{u} (q := q) ≫ (ofFaces PH).ι = (horn (q + 2) 0).ι ≫ stdSimplex.δ 1 := by
  rw [hornP, hornToD_ι, faceEmb_F1]

lemma ofFaces_DC0 : ofFaces.{u} (DC0 (q := q)) = ofFaces PH ⊔ face (A012 q) := by
  rw [show DC0 (q := q) = insert (A012 q) PH from Set.union_singleton, ofFaces_insert]

lemma P_inf_A012 : ofFaces.{u} (PH (q := q)) ⊓ face (A012 q) = face ({x0 q, x2 q} : Finset (Fin (q + 4))) := by
  ext U z
  change (∃ W ∈ PH (q := q), vset z ⊆ W) ∧ vset z ⊆ A012 q ↔ vset z ⊆ {x0 q, x2 q}
  constructor
  · rintro ⟨⟨W, ⟨v, hv, rfl⟩, hz⟩, hA⟩
    exact (DC0_inter _ hA).1 ⟨v, hv, hz⟩
  · intro h
    have hA := h.trans face_A02_le_A012
    obtain ⟨v, hv, hz⟩ := (DC0_inter _ hA).2 h
    exact ⟨⟨_, ⟨v, hv, rfl⟩, hz⟩, hA⟩

/-- The edge `01` of `Λ^0[q + 2]` is the face `[02]`. -/
lemma hornEdge_hornP (hN : 2 ≤ q + 1 + 1) (hC : face.{u} ({x0 q, x2 q} : Finset (Fin (q + 4))) ≤ ofFaces PH) :
    hornEdge.{u} (q + 1 + 1) hN ≫ hornP (q := q) = faceLift _ card_A02 ≫ Subcomplex.homOfLE hC := by
  rw [← cancel_mono (ofFaces PH).ι, Category.assoc, hornP_ι, ← Category.assoc, hornEdge_ι]
  change _ = faceEmb _ card_A02
  rw [faceEmb, emb_A02, Functor.map_comp]
  rfl

/-- The edge map of `Λ^0[d]`. -/
def edgeHom (d : ℕ) (hd : 2 ≤ d) : ⦋1⦌ ⟶ ⦋d⦌ :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i, by have := i.2; simp only [SimplexCategory.len_mk] at this ⊢; omega⟩,
    fun i i' h => show i.val ≤ i'.val from h⟩

lemma hornEdge_ι' (d : ℕ) (hd : 2 ≤ d) :
    hornEdge.{u} d hd ≫ (horn d 0).ι = stdSimplex.map (edgeHom d hd) := rfl

/-! ### The composition theorem -/

/-- **Composites of coCartesian edges are coCartesian**: for an inner fibration `p : E → S` over a
quasicategory and a triangle `σ` of `E` whose edges `01` and `12` are `p`-coCartesian, its edge
`02` is `p`-coCartesian (prefix-slice convention). Every prescribed `Λ^0[n]` problem for `02`,
including `n = 2`, is solved by the explicit finite filtration over one fixed base extension. -/
theorem isCoCartesian_comp {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    (σ : (Δ[2] : SSet.{u}) ⟶ E) (hf : IsCoCartesian p (stdSimplex.δ 2 ≫ σ))
    (hg : IsCoCartesian p (stdSimplex.δ 0 ≫ σ)) : IsCoCartesian p (stdSimplex.δ 1 ≫ σ) := by
  refine (isCoCartesian_iff p _).2 fun N hN a b hab he => ?_
  obtain ⟨q, rfl⟩ : ∃ q, N = q + 1 + 1 := ⟨N - 2, by omega⟩
  -- the base extension
  obtain ⟨bb, hbb₁, hbb₂⟩ := baseInsertion (q := q) b (σ ≫ p) (by
    rw [← hornEdge_ι, Category.assoc, ← hab, ← Category.assoc, he, Category.assoc])
  -- the initial total map
  let P := ofFaces.{u} (PH (q := q))
  let B := face.{u} (A012 q)
  let C := face.{u} ({x0 q, x2 q} : Finset (Fin (q + 4)))
  have hCP : C ≤ P := (P_inf_A012 (q := q)).symm.le.trans inf_le_left
  have hCB : C ≤ B := (face_le_face_iff _ _).2 face_A02_le_A012
  let fA : (P : SSet.{u}) ⟶ E := inv (hornP (q := q)) ≫ a
  let fB : (B : SSet.{u}) ⟶ E := inv (faceLift (A012 q) card_A012) ≫ σ
  have w : Subcomplex.homOfLE hCP ≫ fA = Subcomplex.homOfLE hCB ≫ fB := by
    rw [← cancel_epi (faceLift ({x0 q, x2 q} : Finset (Fin (q + 4))) card_A02), ← Category.assoc,
      ← hornEdge_hornP hN hCP]
    conv_rhs => rw [← Category.assoc, faceLift_homOfLE _ _ card_A012 face_A02_le_A012
      (SimplexCategory.δ (1 : Fin 3)) (by rw [emb_A012, emb_A02, preI_δ_eq])]
    simp only [fA, fB, Category.assoc, IsIso.hom_inv_id_assoc]
    exact he
  have hA : fA ≫ p = P.ι ≫ bb := by
    simp only [fA, Category.assoc]
    rw [hab, ← hbb₁, ← Category.assoc (horn _ 0).ι, ← hornP_ι, Category.assoc, IsIso.inv_hom_id_assoc]
  have hB : fB ≫ p = B.ι ≫ bb := by
    simp only [fB, Category.assoc]
    have e : faceLift (A012 q) card_A012 ≫ B.ι = stdSimplex.map (PrefixSlice.preI 2 q) := by
      rw [faceLift_ι, faceEmb, emb_A012]
    rw [← hbb₂, ← e, Category.assoc, IsIso.inv_hom_id_assoc]
  obtain ⟨φ', hφ'₁, hφ'₂, hφ'⟩ := glue2 p bb C P B P_inf_A012 hCP hCB fA fB w hA hB
  have heq0 := ofFaces_DC0.{u} (q := q)
  let D0 := ofFaces.{u} (DC0 (q := q))
  let φ₀ : (D0 : SSet.{u}) ⟶ E := Subcomplex.homOfLE heq0.le ≫ φ'
  have hφ₀ : φ₀ ≫ p = D0.ι ≫ bb := by
    simp only [φ₀, Category.assoc, hφ']; rfl
  have hPD0 : P ≤ D0 := le_sup_left.trans heq0.ge
  have hBD0 : B ≤ D0 := le_sup_right.trans heq0.ge
  have resP : Subcomplex.homOfLE hPD0 ≫ φ₀ = fA := by
    simp only [φ₀, Subcomplex.homOfLE_comp_assoc]; exact hφ'₁
  have resB : Subcomplex.homOfLE hBD0 ≫ φ₀ = fB := by
    simp only [φ₀, Subcomplex.homOfLE_comp_assoc]; exact hφ'₂
  -- edges of `σ` inside any extension of `φ₀`
  have edge : ∀ (D : (Δ[q + 3] : SSet.{u}).Subcomplex) (hle : D0 ≤ D) (φ : (D : SSet.{u}) ⟶ E),
      Subcomplex.homOfLE hle ≫ φ = φ₀ → ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌) (g : (Δ[1] : SSet.{u}) ⟶ (D : SSet.{u})),
      g ≫ D.ι = stdSimplex.map (θ ≫ PrefixSlice.preI 2 q) → g ≫ φ = stdSimplex.map θ ≫ σ := by
    intro D hle φ hr θ g hg'
    have e1 : g = stdSimplex.map θ ≫ faceLift (A012 q) card_A012 ≫ Subcomplex.homOfLE hBD0 ≫
        Subcomplex.homOfLE hle := by
      rw [← cancel_mono D.ι, hg']
      change _ = stdSimplex.map θ ≫ faceEmb (A012 q) card_A012
      rw [faceEmb, emb_A012, Functor.map_comp]
    rw [e1]
    simp only [Category.assoc]
    rw [hr, resB]
    simp [fB]
  -- the coCartesian fillers
  have cofill : ∀ (e' : (Δ[1] : SSet.{u}) ⟶ E), IsCoCartesian p e' → ∀ (θ : ⦋1⦌ ⟶ ⦋2⦌),
      e' = stdSimplex.map θ ≫ σ → ∀ (V : Finset (Fin (q + 4))) {d : ℕ} (hV : V.card = d + 1) (hd : 2 ≤ d),
      edgeHom d hd ≫ emb V hV = θ ≫ PrefixSlice.preI 2 q →
      ∀ (D : (Δ[q + 3] : SSet.{u}).Subcomplex) (hle : D0 ≤ D) (φ : (D : SSet.{u}) ⟶ E),
      φ ≫ p = D.ι ≫ bb → Subcomplex.homOfLE hle ≫ φ = φ₀ → ∀ hD,
      ∃ l : (Δ[d] : SSet.{u}) ⟶ E, (horn d 0).ι ≫ l = hornToD V hV 0 D hD ≫ φ ∧ l ≫ p = faceEmb V hV ≫ bb := by
    intro e' he' θ hθ V d hV hd hedge D hle φ hφ hr hD
    refine (isCoCartesian_iff p e').1 he' d hd (hornToD V hV 0 D hD ≫ φ) (faceEmb V hV ≫ bb)
      (by rw [Category.assoc, hφ, ← Category.assoc, hornToD_ι, Category.assoc]) ?_
    rw [hθ, ← Category.assoc]
    refine edge D hle φ hr θ _ ?_
    rw [Category.assoc, hornToD_ι, ← Category.assoc, hornEdge_ι', faceEmb, ← Functor.map_comp, hedge]
  -- stage 1: `[{0,1} ∪ J]`
  have st1 : Ext p bb D0 φ₀ (ofFaces (DC1 (q := q))) :=
    stage p bb DC0 φ₀ hφ₀ (J1 q) (c01 q) (fun J => (c01 q J).card - 1)
      (fun J => card_pred_succ (le_trans (by norm_num) (two_le_card_c01 J))) (fun _ => 0)
      (fun J hJ W _ hWJ => by
        rw [exists_ne_iff, e_c01_zero]
        exact C1_H1 hJ W hWJ)
      (fun J hJ J' hJ' hc hne W _ hW hW' => C1_H2 hJ hJ' hc hne W hW hW')
      (fun J hJ D h₀ φ hφ hr hD => by
        have h3 := three_le_card_c01 hJ
        refine cofill _ hf (SimplexCategory.δ 2) rfl (c01 q J) _ (by omega) ?_ D h₀ φ hφ hr hD
        ext i : 3
        fin_cases i
        · exact (e_c01_zero J (card_pred_succ (le_trans (by norm_num) (two_le_card_c01 J)))).trans (Fin.ext rfl)
        · exact (e_c01_one (mem_J1.1 hJ).1 (card_pred_succ (le_trans (by norm_num) (two_le_card_c01 J))) (by omega)).trans (Fin.ext rfl))
  -- stage 2: `[{0,1,2} ∪ J]`, `J ⊊ T`
  have st2 : Ext p bb D0 φ₀ (ofFaces (DC2 (q := q))) :=
    st1.trans p bb fun φ₁ hφ₁ hle₁ hr₁ =>
      stage p bb DC1 φ₁ hφ₁ (J2 q) (c012 q) (fun J => (c012 q J).card - 1)
        (fun J => card_pred_succ (le_trans (by norm_num) (three_le_card_c012 J))) (fun _ => 0)
        (fun J hJ W _ hWJ => by
          rw [exists_ne_iff, e_c012_zero]
          exact C2_H1 hJ W hWJ)
        (fun J hJ J' hJ' hc hne W _ hW hW' => C2_H2 hJ hJ' hc hne W hW hW')
        (fun J hJ D h₀ φ hφ hr hD => by
          have h3 := three_le_card_c012 (q := q) J
          refine cofill _ hf (SimplexCategory.δ 2) rfl (c012 q J) _ (by omega) ?_ D (hle₁.trans h₀) φ hφ
            (by rw [← Subcomplex.homOfLE_comp hle₁ h₀, Category.assoc, hr, hr₁]) hD
          ext i : 3
          fin_cases i
          · exact (e_c012_zero J (card_pred_succ (le_trans (by norm_num) (three_le_card_c012 J)))).trans (Fin.ext rfl)
          · exact (e_c012_one (mem_J2.1 hJ).1 (card_pred_succ (le_trans (by norm_num) (three_le_card_c012 J))) (by omega)).trans (Fin.ext rfl))
  -- stage 3: `[{1,2} ∪ T]`
  have st3 : Ext p bb D0 φ₀ (ofFaces (DC3 (q := q))) :=
    st2.trans p bb fun φ₂ hφ₂ hle₂ hr₂ =>
      stage p bb DC2 φ₂ hφ₂ {T q} (c12 q) (fun J => (c12 q J).card - 1)
        (fun J => card_pred_succ (le_trans (by norm_num) (two_le_card_c12 J))) (fun _ => 0)
        (fun J hJ W _ hWJ => by
          obtain rfl := mem_singleton.1 hJ
          rw [exists_ne_iff, e_c12_zero (fun v hv => mem_T.1 hv)]
          exact C3_H1 W hWJ)
        (fun J hJ J' hJ' _ hne => absurd ((mem_singleton.1 hJ').trans (mem_singleton.1 hJ).symm) hne)
        (fun J hJ D h₀ φ hφ hr hD => by
          obtain rfl := mem_singleton.1 hJ
          have h3 := three_le_card_c12 (T_mem_J1 (q := q))
          refine cofill _ hg (SimplexCategory.δ 0) rfl (c12 q (T q)) _ (by omega) ?_ D (hle₂.trans h₀) φ hφ
            (by rw [← Subcomplex.homOfLE_comp hle₂ h₀, Category.assoc, hr, hr₂]) hD
          ext i : 3
          fin_cases i
          · exact (e_c12_zero (fun v hv => mem_T.1 hv) (card_pred_succ (le_trans (by norm_num) (two_le_card_c12 (T q))))).trans (Fin.ext rfl)
          · exact (e_c12_one' (fun v hv => mem_T.1 hv) (card_pred_succ (le_trans (by norm_num) (two_le_card_c12 (T q)))) (by omega)).trans (Fin.ext rfl))
  obtain ⟨hle₃, φ₃, hφ₃, hr₃⟩ := st3
  -- the final inner horn `Λ^1[q + 3]`
  have hornle : horn.{u} (q + 3) (x1 q) ≤ ofFaces (DC3 (q := q)) := by
    rw [horn_eq_ofFaces]
    rintro U z ⟨W, ⟨j, hj, rfl⟩, hz⟩
    obtain ⟨U', hU', hWU'⟩ := horn_le_DC3 (vset z) j hj hz
    exact ⟨U', hU', hWU'⟩
  have D0le : D0 ≤ horn.{u} (q + 3) (x1 q) := by
    rw [horn_eq_ofFaces]
    rintro U z ⟨W, hW, hz⟩
    obtain ⟨j, hj, hWj⟩ := DC0_le_horn hW
    exact ⟨_, ⟨j, hj, rfl⟩, hz.trans hWj⟩
  obtain ⟨L, hL₁, hL₂⟩ := innerLift p (n := q + 3) (i := x1 q) (by rw [Fin.lt_def]; simp [x1])
    (by rw [Fin.lt_def]; simp [x1]) (Subcomplex.homOfLE hornle ≫ φ₃) bb
    (by rw [Category.assoc, hφ₃]; rfl)
  refine ⟨stdSimplex.δ 1 ≫ L, ?_, by rw [Category.assoc, hL₂, hbb₁]⟩
  have e1 : (horn (q + 1 + 1) 0).ι ≫ stdSimplex.δ 1 = hornP (q := q) ≫ Subcomplex.homOfLE hPD0 ≫
      Subcomplex.homOfLE D0le ≫ (horn.{u} (q + 3) (x1 q)).ι := by
    rw [← hornP_ι]; rfl
  rw [← Category.assoc, e1]
  simp only [Category.assoc]
  rw [hL₁]
  simp only [Subcomplex.homOfLE_comp_assoc]
  rw [show Subcomplex.homOfLE ((hPD0.trans D0le).trans hornle) ≫ φ₃ =
    Subcomplex.homOfLE hPD0 ≫ Subcomplex.homOfLE hle₃ ≫ φ₃ from rfl, hr₃, resP]
  simp [fA]

/-! ### The relative horn-calculus interface -/

/-- **Edges with inverse triangles in a fiber are coCartesian** (first clause of
`cocartesian-vertical-equivalence-and-triangle-interface`): an edge of `E` with one inverse and both
inverse triangles in `E` (in particular in one fiber) is `p`-coCartesian. -/
theorem isCoCartesian_of_inverse' {E S : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    (e g : (Δ[1] : SSet.{u}) ⟶ E) (α β : (Δ[2] : SSet.{u}) ⟶ E)
    (hα₂ : stdSimplex.δ 2 ≫ α = e) (hα₀ : stdSimplex.δ 0 ≫ α = g)
    (hα₁ : stdSimplex.δ 1 ≫ α = stdSimplex.σ 0 ≫ stdSimplex.δ 1 ≫ e)
    (hβ₂ : stdSimplex.δ 2 ≫ β = g) (hβ₀ : stdSimplex.δ 0 ≫ β = e)
    (hβ₁ : stdSimplex.δ 1 ≫ β = stdSimplex.σ 0 ≫ stdSimplex.δ 0 ≫ e) : IsCoCartesian p e :=
  isCoCartesian_of_inverse p e g α β hα₂ hα₀ hα₁ hβ₂ hβ₀ hβ₁

/-- **Every edge of a Kan fiber is coCartesian**: for any map `i : F → E` from a Kan complex (e.g.
the inclusion of a Kan fiber), the image of every edge of `F` is `p`-coCartesian; its inverse and
both inverse triangles are taken inside `F`. -/
theorem isCoCartesian_of_kan {E S F : SSet.{u}} (p : E ⟶ S) [InnerFibration p] [Quasicategory S]
    [KanComplex F] (i : F ⟶ E) (e : (Δ[1] : SSet.{u}) ⟶ F) : IsCoCartesian p (e ≫ i) := by
  obtain ⟨g, α, β, hα₂, hα₀, hα₁, hβ₂, hβ₀, hβ₁⟩ := kanComplex_edge_inverse e
  refine isCoCartesian_of_inverse p (e ≫ i) (g ≫ i) (α ≫ i) (β ≫ i) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← Category.assoc, hα₂]
  · rw [← Category.assoc, hα₀]
  · rw [← Category.assoc, hα₁]; simp only [Category.assoc]
  · rw [← Category.assoc, hβ₂]
  · rw [← Category.assoc, hβ₀]
  · rw [← Category.assoc, hβ₁]; simp only [Category.assoc]

end CompFilt

end StableAdams.SectionedFibrationClassification
