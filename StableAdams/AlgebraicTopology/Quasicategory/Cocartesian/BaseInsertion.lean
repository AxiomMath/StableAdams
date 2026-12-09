module

public import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.FaceFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.CompositionFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.PrefixSlice
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Base insertion for the composition filtration

For `n = q + 2`, `N = n + 1`, a simplex `β : Δ[n] → S` on `F₁ = [N] ∖ {1}` and a triangle
`τ : Δ[2] → S` on `[012]` agreeing on `[02]` extend together to `Δ[N] → S` when `S` is a
quasicategory: attach `[{1,2} ∪ J]` along the horn omitting `2` (inner index `1`), then
`[{0,1,2} ∪ J]` along the horn omitting `2` (inner index `2`), for nonempty `J ⊆ {3, …, N}` in
increasing cardinality; the last step `J = T` is the whole simplex.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace CompFilt

universe u

open SSet SSet.stdSimplex OrdJoin FaceFill Finset

variable {q : ℕ}

/-! ### Enumerations of the faces used -/

lemma card_F1 : (F1 q).card = q + 2 + 1 := by
  rw [F1, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega

lemma card_A012 : (A012 q).card = 2 + 1 := by
  simp only [A012, x0, x1, x2]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;> simp [Fin.ext_iff]

lemma card_A02 : ({x0 q, x2 q} : Finset (Fin (q + 4))).card = 1 + 1 := by
  rw [card_insert_of_notMem, card_singleton]; simp [x0, x2, Fin.ext_iff]

lemma emb_F1 : emb (F1 q) card_F1 = SimplexCategory.δ (1 : Fin (q + 4)) :=
  emb_eq_of _ _ _ (Fin.strictMono_succAbove 1) fun x => mem_F1.2 (by
    change (Fin.succAbove 1 x).val ≠ 1
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨y, rfl⟩
    · simp
    · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp)]; simp)

lemma preI_strictMono (k q : ℕ) : StrictMono (PrefixSlice.preI k q).toOrderHom := fun i i' h => h

lemma emb_A012 : emb (A012 q) card_A012 = PrefixSlice.preI 2 q :=
  emb_eq_of _ _ _ (preI_strictMono 2 q) fun x => mem_A012.2 (by
    change x.val ≤ 2; have := x.2; simp only [SimplexCategory.len_mk] at this; omega)

lemma preI_δ_eq : PrefixSlice.preI 1 q ≫ SimplexCategory.δ (1 : Fin (q + 4)) =
    SimplexCategory.δ (1 : Fin 3) ≫ PrefixSlice.preI 2 q := by
  ext i : 3; fin_cases i <;> rfl

lemma emb_A02 : emb ({x0 q, x2 q} : Finset (Fin (q + 4))) card_A02 =
    PrefixSlice.preI 1 q ≫ SimplexCategory.δ (1 : Fin (q + 4)) :=
  emb_eq_of _ _ _ ((Fin.strictMono_succAbove 1).comp (preI_strictMono 1 q)) fun x => by
    fin_cases x
    · exact mem_insert.2 (Or.inl (Fin.ext rfl))
    · exact mem_insert.2 (Or.inr (mem_singleton.2 (Fin.ext rfl)))

lemma F1_inter_A012 : F1 q ∩ A012 q = {x0 q, x2 q} := by
  ext v
  simp only [mem_inter, mem_F1, mem_A012, mem_insert, mem_singleton, x0, x2, Fin.ext_iff]
  omega

/-! ### Inner horn lifts -/

lemma innerLift {X Y : SSet.{u}} (f : X ⟶ Y) [InnerFibration f] {n : ℕ} {i : Fin (n + 1)} (h0 : 0 < i)
    (hn : i < Fin.last n) (a : (horn.{u} n i : SSet.{u}) ⟶ X) (b : (Δ[n] : SSet.{u}) ⟶ Y)
    (w : a ≫ f = (horn n i).ι ≫ b) : ∃ l, (horn n i).ι ≫ l = a ∧ l ≫ f = b := by
  have : HasLiftingProperty (horn.{u} n i).ι f :=
    mem_innerFibrations f _ (horn_ι_mem_innerHornInclusions h0 hn)
  let sq : CommSq a (horn n i).ι f b := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-! ### Cell data -/

lemma two_le_card_c12 (J : Finset (Fin (q + 4))) : 2 ≤ (c12 q J).card := by
  refine le_trans (by rw [card_insert_of_notMem, card_singleton]; simp [x1, x2, Fin.ext_iff])
    (card_le_card (s := {x1 q, x2 q}) fun v hv => ?_)
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact mem_c12.2 (Or.inl rfl)
  · exact mem_c12.2 (Or.inr (Or.inl rfl))

lemma three_le_card_c012 (J : Finset (Fin (q + 4))) : 3 ≤ (c012 q J).card := by
  exact le_trans (card_A012 (q := q)).ge (card_le_card fun v hv => mem_c012.2 (Or.inl (mem_A012.1 hv)))

lemma three_le_card_c12 {J : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) : 3 ≤ (c12 q J).card := by
  obtain ⟨hJT, ⟨t, ht⟩⟩ := mem_J1.1 hJ
  have h3 := hJT t ht
  refine le_trans (by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp only [mem_singleton, x2, Fin.ext_iff]; omega
    · simp only [mem_insert, mem_singleton, x1, x2, Fin.ext_iff]; omega)
    (card_le_card (s := {x1 q, x2 q, t}) fun v hv => ?_)
  simp only [mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl | rfl
  · exact mem_c12.2 (Or.inl rfl)
  · exact mem_c12.2 (Or.inr (Or.inl rfl))
  · exact mem_c12.2 (Or.inr (Or.inr ht))

lemma four_le_card_c012 {J : Finset (Fin (q + 4))} (hJ : J ∈ J1 q) : 4 ≤ (c012 q J).card := by
  obtain ⟨hJT, ⟨t, ht⟩⟩ := mem_J1.1 hJ
  have h3 := hJT t ht
  have : insert t (A012 q) ⊆ c012 q J := fun v hv => by
    rcases mem_insert.1 hv with rfl | hv
    · exact mem_c012.2 (Or.inr ht)
    · exact mem_c012.2 (Or.inl (mem_A012.1 hv))
  refine le_trans ?_ (card_le_card this)
  rw [card_insert_of_notMem (fun h => by have := mem_A012.1 h; omega), card_A012]

/-- The number of vertices below `c` in a cell, for `J ⊆ T`. -/
lemma filter_lt_c12_x2 {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) :
    ((c12 q J).filter (· < x2 q)).card = 1 := by
  rw [card_eq_one]
  refine ⟨x1 q, ?_⟩
  ext v
  simp only [mem_filter, mem_c12, mem_singleton, x1, x2, Fin.lt_def, Fin.ext_iff]
  constructor
  · rintro ⟨h | h | h, hlt⟩
    · exact h
    · omega
    · have := hJT v h; omega
  · intro h; exact ⟨Or.inl h, by omega⟩

lemma filter_lt_c012_x2 {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) :
    ((c012 q J).filter (· < x2 q)).card = 2 := by
  rw [card_eq_two]
  refine ⟨x0 q, x1 q, by simp [x0, x1, Fin.ext_iff], ?_⟩
  ext v
  simp only [mem_filter, mem_c012, mem_insert, mem_singleton, x0, x1, x2, Fin.lt_def, Fin.ext_iff]
  constructor
  · rintro ⟨h | h, hlt⟩
    · omega
    · have := hJT v h; omega
  · intro h; exact ⟨Or.inl (by omega), by omega⟩

/-- The pivot index and its vertex. -/
lemma e_c12_one {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val) (hc : (c12 q J).card = (c12 q J).card - 1 + 1)
    (h1 : 1 < (c12 q J).card - 1 + 1) : (c12 q J).orderEmbOfFin hc ⟨1, h1⟩ = x2 q :=
  orderEmbOfFin_eq_of_card _ hc _ (mem_c12.2 (Or.inr (Or.inl rfl))) 1 h1 (filter_lt_c12_x2 hJT)

lemma e_c012_two {J : Finset (Fin (q + 4))} (hJT : ∀ v ∈ J, 3 ≤ v.val)
    (hc : (c012 q J).card = (c012 q J).card - 1 + 1) (h2 : 2 < (c012 q J).card - 1 + 1) :
    (c012 q J).orderEmbOfFin hc ⟨2, h2⟩ = x2 q :=
  orderEmbOfFin_eq_of_card _ hc _ (mem_c012.2 (Or.inl (by simp [x2]))) 2 h2 (filter_lt_c012_x2 hJT)

lemma card_pred_succ {s : Finset (Fin (q + 4))} (h : 1 ≤ s.card) : s.card = s.card - 1 + 1 := by omega

/-! ### The base insertion -/

lemma face_A02_le_F1 : ({x0 q, x2 q} : Finset (Fin (q + 4))) ⊆ F1 q := by
  rw [← F1_inter_A012]; exact inter_subset_left

lemma face_A02_le_A012 : ({x0 q, x2 q} : Finset (Fin (q + 4))) ⊆ A012 q := by
  rw [← F1_inter_A012]; exact inter_subset_right

lemma ofFaces_DB0 : ofFaces.{u} (DB0 (q := q)) = face (F1 q) ⊔ face (A012 q) := by
  rw [show DB0 (q := q) = insert (F1 q) {A012 q} from rfl, ofFaces_insert, ← face_eq_ofFaces, sup_comm]

lemma face_inf_face_A012 : face.{u} (F1 q) ⊓ face (A012 q) = face ({x0 q, x2 q} : Finset (Fin (q + 4))) := by
  rw [face_inter_face, Finset.inf_eq_inter, F1_inter_A012]

/-- **Base insertion**: for a quasicategory `S`, a simplex `β` on `F₁` and a triangle `τ` on
`[012]` agreeing on `[02]` extend together to `Δ[q + 3]`. -/
theorem baseInsertion {S : SSet.{u}} [Quasicategory S] (β : (Δ[q + 2] : SSet.{u}) ⟶ S)
    (τ : (Δ[2] : SSet.{u}) ⟶ S) (h : stdSimplex.map (PrefixSlice.preI 1 q) ≫ β = stdSimplex.δ 1 ≫ τ) :
    ∃ bb : (Δ[q + 3] : SSet.{u}) ⟶ S, stdSimplex.δ 1 ≫ bb = β ∧ stdSimplex.map (PrefixSlice.preI 2 q) ≫ bb = τ := by
  let p := terminal.from S
  let bt := terminal.from (Δ[q + 3] : SSet.{u})
  have hpt : ∀ {X : SSet.{u}} (f g : X ⟶ ⊤_ SSet.{u}), f = g := fun f g => terminal.hom_ext f g
  let A := face.{u} (F1 q)
  let B := face.{u} (A012 q)
  let C := face.{u} ({x0 q, x2 q} : Finset (Fin (q + 4)))
  have hCA : C ≤ A := (face_le_face_iff _ _).2 face_A02_le_F1
  have hCB : C ≤ B := (face_le_face_iff _ _).2 face_A02_le_A012
  let fA : (A : SSet.{u}) ⟶ S := inv (faceLift (F1 q) card_F1) ≫ β
  let fB : (B : SSet.{u}) ⟶ S := inv (faceLift (A012 q) card_A012) ≫ τ
  have w : Subcomplex.homOfLE hCA ≫ fA = Subcomplex.homOfLE hCB ≫ fB := by
    rw [← cancel_epi (faceLift ({x0 q, x2 q} : Finset (Fin (q + 4))) card_A02)]
    rw [← Category.assoc, faceLift_homOfLE _ _ card_F1 face_A02_le_F1 (PrefixSlice.preI 1 q)
      (by rw [emb_F1, emb_A02])]
    conv_rhs => rw [← Category.assoc, faceLift_homOfLE _ _ card_A012 face_A02_le_A012
      (SimplexCategory.δ (1 : Fin 3)) (by rw [emb_A012, emb_A02, preI_δ_eq])]
    simp only [fA, fB, Category.assoc, IsIso.hom_inv_id_assoc]
    exact h
  obtain ⟨φ', hφ'₁, hφ'₂, -⟩ := glue2 p bt C A B face_inf_face_A012 hCA hCB fA fB w (hpt _ _) (hpt _ _)
  have heq0 := ofFaces_DB0.{u} (q := q)
  let φ₀ : ((ofFaces (DB0 (q := q)) : (Δ[q + 3] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ S :=
    Subcomplex.homOfLE heq0.le ≫ φ'
  have stage1 : Ext p bt (ofFaces (DB0 (q := q))) φ₀ (ofFaces (DB1 (q := q))) :=
    stage p bt DB0 φ₀ (hpt _ _) (J1 q) (c12 q) (fun J => (c12 q J).card - 1)
      (fun J => card_pred_succ (le_trans (by norm_num) (two_le_card_c12 J)))
      (fun J => ⟨1, by have := two_le_card_c12 (q := q) J; omega⟩)
      (fun J hJ W _ hWJ => by
        rw [exists_ne_iff, e_c12_one (mem_J1.1 hJ).1]
        exact B1_H1 hJ W hWJ)
      (fun J hJ J' hJ' hc hne W _ hW hW' => B1_H2 hJ hJ' hc hne W hW hW')
      (fun J hJ D _ φ _ _ hD => by
        have h3 := three_le_card_c12 hJ
        obtain ⟨l, hl, -⟩ := innerLift p (i := ⟨1, by omega⟩) (by rw [Fin.lt_def]; simp)
          (by rw [Fin.lt_def]; simp; omega) (hornToD _ _ _ D hD ≫ φ) (terminal.from _) (hpt _ _)
        exact ⟨l, hl, hpt _ _⟩)
  have stage2 : Ext p bt (ofFaces (DB0 (q := q))) φ₀
      (ofFaces (DB1 (q := q) ∪ c012 q '' (J1 q : Set (Finset (Fin (q + 4)))))) :=
    stage1.trans p bt fun φ₁ hφ₁ _ _ =>
      stage p bt DB1 φ₁ hφ₁ (J1 q) (c012 q) (fun J => (c012 q J).card - 1)
        (fun J => card_pred_succ (le_trans (by norm_num) (three_le_card_c012 J)))
        (fun J => ⟨2, by have := three_le_card_c012 (q := q) J; omega⟩)
        (fun J hJ W _ hWJ => by
          rw [exists_ne_iff, e_c012_two (mem_J1.1 hJ).1]
          exact B2_H1 hJ W hWJ)
        (fun J hJ J' hJ' hc hne W _ hW hW' => B2_H2 hJ hJ' hc hne W hW hW')
        (fun J hJ D _ φ _ _ hD => by
          have h4 := four_le_card_c012 hJ
          obtain ⟨l, hl, -⟩ := innerLift p (i := ⟨2, by omega⟩) (by rw [Fin.lt_def]; simp)
            (by rw [Fin.lt_def]; simp; omega) (hornToD _ _ _ D hD ≫ φ) (terminal.from _) (hpt _ _)
          exact ⟨l, hl, hpt _ _⟩)
  obtain ⟨hle, φ, -, hres⟩ := stage2
  let Dfin := ofFaces.{u} (DB1 (q := q) ∪ c012 q '' (J1 q : Set (Finset (Fin (q + 4)))))
  have htop : Subcomplex.range (𝟙 (Δ[q + 3] : SSet.{u})) ≤ Dfin := by
    rintro U _ ⟨z, rfl⟩
    exact ⟨c012 q (T q), Or.inr ⟨T q, T_mem_J1, rfl⟩, by rw [c012_T]; exact subset_univ _⟩
  let incl := Subcomplex.lift (𝟙 (Δ[q + 3] : SSet.{u})) htop
  have key : ∀ (V : Finset (Fin (q + 4))) {d : ℕ} (hV : V.card = d + 1) (hVA : face V ≤ A ⊔ B)
      (f : (Δ[d] : SSet.{u}) ⟶ (Δ[q + 3] : SSet.{u})), faceEmb V hV = f →
      f ≫ incl ≫ φ = faceLift V hV ≫ Subcomplex.homOfLE hVA ≫ φ' := by
    intro V d hV hVA f hf
    have e1 : f ≫ incl = faceLift V hV ≫ Subcomplex.homOfLE hVA ≫ Subcomplex.homOfLE heq0.ge ≫
        Subcomplex.homOfLE hle := by
      rw [← cancel_mono Dfin.ι]
      change f ≫ 𝟙 _ = faceEmb V hV
      rw [Category.comp_id, hf]
    rw [← Category.assoc, e1]
    simp only [Category.assoc]
    rw [hres]
    simp only [φ₀, Subcomplex.homOfLE_comp_assoc]
  refine ⟨incl ≫ φ, ?_, ?_⟩
  · rw [key (F1 q) card_F1 le_sup_left _ (by rw [faceEmb, emb_F1]; rfl), hφ'₁]
    simp [fA]
  · rw [key (A012 q) card_A012 le_sup_right _ (by rw [faceEmb, emb_A012]), hφ'₂]
    simp [fB]

end CompFilt

end StableAdams.SectionedFibrationClassification
