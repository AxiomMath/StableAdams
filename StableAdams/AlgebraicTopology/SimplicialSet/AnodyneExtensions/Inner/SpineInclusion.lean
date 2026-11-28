module

public import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The spine inclusion is inner anodyne

`Sp[n] ↪ Δ[n]` (the literal consecutive-edge subobject, with `Sp[0] = Δ[0]` and `Sp[1] = Δ[1]`) is
an inner anodyne extension. By induction on `n`: for `n + 2`, first fill `Sp[n+1]` to the face
`Δ{0, …, n+1}` (the previous case), glue on the last edge `{n+1, n+2}`, and then for every nonempty
`S ⊆ {0, …, n}`, in increasing cardinality, attach the simplex on `S ∪ {n+1, n+2}` along the horn
missing its vertex `n + 1` (the inner index `|S|`), simultaneously adding its face `S ∪ {n+2}`.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty Limits

namespace StableAdams.SectionedFibrationClassification

namespace SpineAnodyne

universe u

open SSet SSet.stdSimplex OrdJoin FaceFill Finset MarkedY

lemma innerLift {X Y : SSet.{u}} (f : X ⟶ Y) [InnerFibration f] {n : ℕ} {i : Fin (n + 1)} (h0 : 0 < i)
    (hn : i < Fin.last n) (a : (horn.{u} n i : SSet.{u}) ⟶ X) (b : (Δ[n] : SSet.{u}) ⟶ Y)
    (w : a ≫ f = (horn n i).ι ≫ b) : ∃ l, (horn n i).ι ≫ l = a ∧ l ≫ f = b := by
  have : HasLiftingProperty (horn.{u} n i).ι f :=
    mem_innerFibrations f _ (horn_ι_mem_innerHornInclusions h0 hn)
  let sq : CommSq a (horn n i).ι f b := ⟨w⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-! ### Maps out of the spine -/

lemma Sp_hom_ext {k : ℕ} {E : SSet.{u}} (f g : (Sp.{u} (k + 1) : SSet.{u}) ⟶ E)
    (h : ∀ i, spEdge i ≫ f = spEdge i ≫ g) : f = g :=
  NatTrans.ext (funext fun W => ConcreteCategory.hom_ext _ _ fun s => by
    obtain ⟨i, w, rfl⟩ := exists_spEdge s
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) W) w)

lemma Sp_one : Sp.{u} 1 = ⊤ := by
  ext U z
  simp only [Subfunctor.top_obj, Set.top_eq_univ, Set.mem_univ, iff_true]
  refine (mem_Sp z).2 ⟨0, fun v _ => ?_⟩
  simp only [edgeSet, mem_insert, mem_singleton]
  fin_cases v <;> simp

/-- The lifting statement: `Sp[n] ↪ Δ[n]` lifts against every inner fibration. -/
def P (n : ℕ) : Prop :=
  ∀ {E B : SSet.{u}} (p : E ⟶ B) [InnerFibration p] (φ : (Sp.{u} n : SSet.{u}) ⟶ E)
    (b : (Δ[n] : SSet.{u}) ⟶ B), φ ≫ p = (Sp n).ι ≫ b → ∃ l, (Sp n).ι ≫ l = φ ∧ l ≫ p = b

lemma P_of_top {n : ℕ} (h : Sp.{u} n = ⊤) : P.{u} n := by
  intro E B p _ φ b hφ
  have key : ∀ A : (Δ[n] : SSet.{u}).Subcomplex, A = ⊤ → ∀ φ : (A : SSet.{u}) ⟶ E,
      φ ≫ p = A.ι ≫ b → ∃ l, A.ι ≫ l = φ ∧ l ≫ p = b := by
    rintro A rfl φ hφ
    refine ⟨(Subcomplex.topIso _).inv ≫ φ, ?_, ?_⟩
    · rw [← Subcomplex.topIso_hom, Iso.hom_inv_id_assoc]
    · rw [Category.assoc, hφ, ← Subcomplex.topIso_hom, Iso.inv_hom_id_assoc]
  exact key _ h φ hφ

/-! ### The combinatorics of the step `n + 2` -/

section Step

variable (m : ℕ)

/-- The face `{0, …, m+1}` of `Δ[m+2]`. -/
def F : Finset (Fin (m + 3)) := univ.erase (Fin.last _)

lemma mem_F {v : Fin (m + 3)} : v ∈ F m ↔ v.val ≤ m + 1 := by
  simp only [F, mem_erase, mem_univ, and_true, ne_eq, Fin.ext_iff, Fin.val_last]
  have := v.2; omega

lemma card_F : (F m).card = m + 1 + 1 := by
  rw [F, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega

lemma embF_apply (j : Fin (m + 2)) : (F m).orderEmbOfFin (card_F m) j = j.castSucc := by
  have := Finset.orderEmbOfFin_unique (card_F m) (f := Fin.castSucc)
    (fun x => (mem_F m).2 (by rw [Fin.val_castSucc]; have := x.2; omega)) (Fin.strictMono_castSucc)
  exact (congrFun this j).symm

/-- The last edge `{m+1, m+2}`. -/
abbrev Lst : Finset (Fin (m + 3)) := edgeSet (Fin.last (m + 1))

lemma mem_Lst {v : Fin (m + 3)} : v ∈ Lst m ↔ m + 1 ≤ v.val := by
  simp only [edgeSet, mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last]
  have := v.2; omega

/-- The cell on `S ∪ {m+1, m+2}` (only the part of `S` below `m + 1` is used). -/
def cell (S : Finset (Fin (m + 3))) : Finset (Fin (m + 3)) := S.filter (fun v => v.val ≤ m) ∪ Lst m

lemma mem_cell {S : Finset (Fin (m + 3))} {v : Fin (m + 3)} :
    v ∈ cell m S ↔ (v ∈ S ∧ v.val ≤ m) ∨ m + 1 ≤ v.val := by
  rw [cell, mem_union, mem_filter, mem_Lst]

/-- The dimension of the cell. -/
def dim (S : Finset (Fin (m + 3))) : ℕ := (S.filter (fun v => v.val ≤ m)).card + 1

lemma card_cell (S : Finset (Fin (m + 3))) : (cell m S).card = dim m S + 1 := by
  rw [cell, card_union_of_disjoint, dim, card_edgeSet]
  · rw [disjoint_left]
    intro v hv hv'
    have := (mem_filter.1 hv).2
    have := (mem_Lst m).1 hv'
    omega

/-- The missing index `|S|` (the position of `m + 1`). -/
def kk (S : Finset (Fin (m + 3))) : Fin (dim m S + 1) := ⟨(S.filter (fun v => v.val ≤ m)).card, by rw [dim]; omega⟩

/-- The vertex `m + 1`. -/
abbrev x1 : Fin (m + 3) := (Fin.last (m + 1)).castSucc

lemma enum_kk (S : Finset (Fin (m + 3))) : (cell m S).orderEmbOfFin (card_cell m S) (kk m S) = x1 m :=
  orderEmbOfFin_eq_of_card _ _ _ ((mem_cell m).2 (Or.inr (by simp))) _ _ (by
    congr 1
    ext v
    simp only [mem_filter, mem_cell, Fin.lt_def, x1, Fin.val_castSucc, Fin.val_last]
    constructor
    · rintro ⟨⟨h1, h2⟩ | h1, h3⟩
      · exact ⟨h1, h2⟩
      · omega
    · rintro ⟨h1, h2⟩; exact ⟨Or.inl ⟨h1, h2⟩, by omega⟩)

/-- The cells: nonempty `S ⊆ {0, …, m}`. -/
def 𝒥 : Finset (Finset (Fin (m + 3))) := univ.filter (fun S => S.Nonempty ∧ ∀ v ∈ S, v.val ≤ m)

lemma mem_𝒥 {S : Finset (Fin (m + 3))} : S ∈ 𝒥 m ↔ S.Nonempty ∧ ∀ v ∈ S, v.val ≤ m := by
  rw [𝒥, mem_filter]; simp

lemma filter_of_mem_𝒥 {S : Finset (Fin (m + 3))} (hS : S ∈ 𝒥 m) : S.filter (fun v => v.val ≤ m) = S :=
  filter_true_of_mem (mem_𝒥 m |>.1 hS).2

/-- The initial faces: `{0, …, m+1}` and the last edge. -/
def 𝒟₀ : Set (Finset (Fin (m + 3))) := {F m, Lst m}

lemma H1 {S : Finset (Fin (m + 3))} (hS : S ∈ 𝒥 m) (W : Finset (Fin (m + 3))) (hW : W ⊆ cell m S) :
    ((∃ U ∈ 𝒟₀ m, W ⊆ U) ∨ ∃ S' ∈ 𝒥 m, S'.card < S.card ∧ W ⊆ cell m S') ↔
      ∃ v ∈ cell m S, v ≠ x1 m ∧ v ∉ W := by
  classical
  obtain ⟨⟨s, hs⟩, hSlo⟩ := (mem_𝒥 m).1 hS
  have hx1 : (x1 m).val = m + 1 := by simp [x1]
  constructor
  · rintro (⟨U, hU | hU, hWU⟩ | ⟨S', hS', hlt, hWS'⟩)
    · subst hU
      refine ⟨Fin.last _, (mem_cell m).2 (Or.inr (by simp)), fun e => ?_, fun h => ?_⟩
      · have := congrArg Fin.val e; simp [x1] at this
      · have := (mem_F m).1 (hWU h); simp at this
    · simp only [Set.mem_singleton_iff] at hU
      subst hU
      refine ⟨s, (mem_cell m).2 (Or.inl ⟨hs, hSlo s hs⟩), fun e => ?_, fun h => ?_⟩
      · have := hSlo s hs; rw [e, hx1] at this; omega
      · have := (mem_Lst m).1 (hWU h); have := hSlo s hs; omega
    · obtain ⟨t, htS, htS'⟩ : ∃ t ∈ S, t ∉ S' := by
        by_contra hc
        push Not at hc
        exact absurd (card_le_card hc) (by omega)
      refine ⟨t, (mem_cell m).2 (Or.inl ⟨htS, hSlo t htS⟩), fun e => ?_, fun h => ?_⟩
      · have := hSlo t htS; rw [e, hx1] at this; omega
      · rcases (mem_cell m).1 (hWS' h) with ⟨h1, -⟩ | h1
        · exact htS' h1
        · have := hSlo t htS; omega
  · rintro ⟨v, hv, hv1, hvW⟩
    rcases (mem_cell m).1 hv with ⟨hvS, hvlo⟩ | hvhi
    · let S' := W.filter (fun w => w.val ≤ m)
      have hS'S : S' ⊆ S.erase v := fun w hw => by
        obtain ⟨hwW, hwlo⟩ := mem_filter.1 hw
        refine mem_erase.2 ⟨fun e => hvW (e ▸ hwW), ?_⟩
        rcases (mem_cell m).1 (hW hwW) with ⟨h, -⟩ | h
        · exact h
        · omega
      rcases S'.eq_empty_or_nonempty with he | hne
      · refine Or.inl ⟨Lst m, Or.inr rfl, fun w hw => (mem_Lst m).2 ?_⟩
        by_contra hc
        have : w ∈ S' := mem_filter.2 ⟨hw, by omega⟩
        rw [he] at this; exact absurd this (notMem_empty _)
      · refine Or.inr ⟨S', (mem_𝒥 m).2 ⟨hne, fun w hw => (mem_filter.1 hw).2⟩, ?_, fun w hw => ?_⟩
        · have := card_le_card hS'S
          rw [card_erase_of_mem hvS] at this
          have := card_pos.2 ⟨s, hs⟩
          omega
        · rw [mem_cell]
          by_cases hlo : w.val ≤ m
          · exact Or.inl ⟨mem_filter.2 ⟨hw, hlo⟩, hlo⟩
          · exact Or.inr (by omega)
    · have hv2 : v = Fin.last _ := Fin.ext (by
        have := v.2
        have h1 : v.val ≠ m + 1 := fun e => hv1 (Fin.ext (by rw [e, hx1]))
        rw [Fin.val_last]; omega)
      subst hv2
      refine Or.inl ⟨F m, Or.inl rfl, fun w hw => (mem_F m).2 ?_⟩
      have := w.2
      by_contra hc
      exact hvW ((Fin.ext (by rw [Fin.val_last]; omega) : w = Fin.last _) ▸ hw)

lemma H2 {S S' : Finset (Fin (m + 3))} (_hS : S ∈ 𝒥 m) (_hS' : S' ∈ 𝒥 m) (hc : S'.card = S.card) (hne : S' ≠ S)
    (W : Finset (Fin (m + 3))) (hW : W ⊆ cell m S) (hW' : W ⊆ cell m S') :
    (∃ U ∈ 𝒟₀ m, W ⊆ U) ∨ ∃ S'' ∈ 𝒥 m, S''.card < S.card ∧ W ⊆ cell m S'' := by
  classical
  let T := W.filter (fun w => w.val ≤ m)
  have hT : T ⊆ S ∩ S' := fun w hw => by
    obtain ⟨hwW, hwlo⟩ := mem_filter.1 hw
    rcases (mem_cell m).1 (hW hwW) with ⟨h, -⟩ | h
    · rcases (mem_cell m).1 (hW' hwW) with ⟨h', -⟩ | h'
      · exact mem_inter.2 ⟨h, h'⟩
      · omega
    · omega
  rcases T.eq_empty_or_nonempty with he | hne'
  · refine Or.inl ⟨Lst m, Or.inr rfl, fun w hw => (mem_Lst m).2 ?_⟩
    by_contra hc
    have : w ∈ T := mem_filter.2 ⟨hw, by omega⟩
    rw [he] at this; exact absurd this (notMem_empty _)
  · refine Or.inr ⟨T, (mem_𝒥 m).2 ⟨hne', fun w hw => (mem_filter.1 hw).2⟩, ?_, fun w hw => ?_⟩
    · have h1 := card_le_card hT
      have h2 : (S ∩ S').card < S.card := by
        refine lt_of_le_of_ne (card_le_card inter_subset_left) fun e => hne ?_
        have hEq : S ∩ S' = S := eq_of_subset_of_card_le inter_subset_left e.ge
        have hsub : S ⊆ S' := fun x hx => (mem_inter.1 (hEq.symm ▸ hx : x ∈ S ∩ S')).2
        exact (eq_of_subset_of_card_le hsub (by omega)).symm
      omega
    · rw [mem_cell]
      by_cases hlo : w.val ≤ m
      · exact Or.inl ⟨mem_filter.2 ⟨hw, hlo⟩, hlo⟩
      · exact Or.inr (by omega)

lemma cell_univ : cell m (univ.filter (fun v : Fin (m + 3) => v.val ≤ m)) = univ := by
  ext v
  simp only [mem_cell, mem_filter, mem_univ, true_and, iff_true]
  omega

lemma univ_mem_𝒥 : univ.filter (fun v : Fin (m + 3) => v.val ≤ m) ∈ 𝒥 m :=
  (mem_𝒥 m).2 ⟨⟨0, mem_filter.2 ⟨mem_univ _, by simp⟩⟩, fun v hv => (mem_filter.1 hv).2⟩


/-! ### The lifting step -/

/-- `Sp[m+1] → Sp[m+2]` along the face `{0, …, m+1}`. -/
noncomputable def spF : (Sp.{u} (m + 1) : SSet.{u}) ⟶ (Sp.{u} (m + 2) : SSet.{u}) :=
  Subcomplex.lift ((Sp.{u} (m + 1)).ι ≫ faceEmb (F m) (card_F m)) (by
    rintro U _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := (mem_Sp z.1).1 z.2
    refine (mem_Sp _).2 ⟨i.castSucc, ?_⟩
    change vset ((faceEmb (F m) (card_F m)).app U z.1) ⊆ _
    rw [vset_faceEmb]
    intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
    have := hi hw
    rw [embF_apply]
    simp only [edgeSet, mem_insert, mem_singleton] at this ⊢
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Fin.succ_castSucc _).symm)

lemma spF_ι : spF.{u} m ≫ (Sp.{u} (m + 2)).ι = (Sp.{u} (m + 1)).ι ≫ faceEmb (F m) (card_F m) := rfl

lemma emb_edge (j : Fin (m + 1)) :
    emb (edgeSet j) (card_edgeSet j) ≫ emb (F m) (card_F m) = emb (edgeSet j.castSucc) (card_edgeSet _) :=
  (emb_eq_of (edgeSet j.castSucc) (card_edgeSet _) (emb (edgeSet j) (card_edgeSet j) ≫ emb (F m) (card_F m))
    (fun a b h => ((F m).orderEmbOfFin (card_F m)).strictMono (((edgeSet j).orderEmbOfFin (card_edgeSet j)).strictMono h))
    fun x => by
      change (F m).orderEmbOfFin (card_F m) ((edgeSet j).orderEmbOfFin (card_edgeSet j) x) ∈ _
      rw [embF_apply]
      have := orderEmbOfFin_mem (edgeSet j) (card_edgeSet j) x
      simp only [edgeSet, mem_insert, mem_singleton] at this ⊢
      rcases this with h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (Fin.succ_castSucc _).symm).symm

lemma emb_vertex : emb ({Fin.last (m + 1)} : Finset (Fin (m + 2))) (card_singleton _) ≫ emb (F m) (card_F m) =
    emb ({x1 m} : Finset (Fin (m + 3))) (card_singleton _) :=
  (emb_eq_of ({x1 m} : Finset (Fin (m + 3))) (card_singleton _)
    (emb ({Fin.last (m + 1)} : Finset (Fin (m + 2))) (card_singleton _) ≫ emb (F m) (card_F m))
    (Fin.strictMono_iff_lt_succ.2 fun i => i.elim0) fun x => by
    change (F m).orderEmbOfFin (card_F m) (({Fin.last (m + 1)} : Finset (Fin (m + 2))).orderEmbOfFin
      (card_singleton _) x) ∈ _
    rw [embF_apply, mem_singleton]
    have := orderEmbOfFin_mem ({Fin.last (m + 1)} : Finset (Fin (m + 2))) (card_singleton _) x
    rw [mem_singleton] at this
    rw [this]).symm

lemma x1_sub_F : ({x1 m} : Finset (Fin (m + 3))) ⊆ F m := by
  intro v hv; rw [mem_singleton] at hv; subst hv; exact (mem_F m).2 (by simp [x1])

lemma edge_sub_F (j : Fin (m + 1)) : edgeSet j.castSucc ⊆ F m := fun v hv => (mem_F m).2 (by
  simp only [edgeSet, mem_insert, mem_singleton] at hv
  rcases hv with rfl | rfl <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega)

lemma spEdge_spF (j : Fin (m + 1)) : spEdge.{u} j ≫ spF m = spEdge j.castSucc := by
  rw [← cancel_mono (Sp.{u} (m + 2)).ι, Category.assoc, spF_ι]
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp, emb_edge]

/-- The vertex `m + 1` of `Sp[m+1]`. -/
noncomputable def vF : (Δ[0] : SSet.{u}) ⟶ (Sp.{u} (m + 1) : SSet.{u}) :=
  Subcomplex.lift (faceEmb ({Fin.last (m + 1)} : Finset (Fin (m + 2))) (card_singleton _)) (by
    rintro U _ ⟨w, rfl⟩
    refine (mem_Sp _).2 ⟨Fin.last m, ?_⟩
    rw [vset_faceEmb]
    intro v hv
    obtain ⟨y, -, rfl⟩ := mem_image.1 hv
    have := orderEmbOfFin_mem ({Fin.last (m + 1)} : Finset (Fin (m + 2))) (card_singleton _) y
    rw [mem_singleton] at this
    rw [this]
    simp [edgeSet])

theorem step (ih : P.{u} (m + 1)) : P.{u} (m + 2) := by
  intro E B p _ φ b hφ
  obtain ⟨lF, hlF1, hlF2⟩ := ih p (spF m ≫ φ) (faceEmb (F m) (card_F m) ≫ b) (by
    rw [Category.assoc, hφ, ← Category.assoc, spF_ι, Category.assoc])
  let A := face.{u} (F m)
  let Bf := face.{u} (Lst m)
  let C := face.{u} ({x1 m} : Finset (Fin (m + 3)))
  have hCA : C ≤ A := (face_le_face_iff _ _).2 (x1_sub_F m)
  have hCB : C ≤ Bf := (face_le_face_iff _ _).2 (by
    intro v hv; rw [mem_singleton] at hv; subst hv; exact (mem_Lst m).2 (by simp [x1]))
  have hinf : A ⊓ Bf = C := by
    rw [face_inter_face]
    congr 1
    ext v
    simp only [Finset.inf_eq_inter, mem_inter, mem_F, mem_Lst, mem_singleton, Fin.ext_iff, x1, Fin.val_castSucc,
      Fin.val_last]
    omega
  have hBS : Bf ≤ Sp.{u} (m + 2) := fun U z hz => (mem_Sp z).2 ⟨Fin.last (m + 1), hz⟩
  let fA : (A : SSet.{u}) ⟶ E := inv (faceLift (F m) (card_F m)) ≫ lF
  let fB : (Bf : SSet.{u}) ⟶ E := Subcomplex.homOfLE hBS ≫ φ
  have w : Subcomplex.homOfLE hCA ≫ fA = Subcomplex.homOfLE hCB ≫ fB := by
    rw [← cancel_epi (faceLift ({x1 m} : Finset (Fin (m + 3))) (card_singleton _))]
    rw [← Category.assoc, faceLift_homOfLE _ _ (card_F m) (x1_sub_F m) _ (emb_vertex m)]
    simp only [fA, fB, Category.assoc, IsIso.hom_inv_id_assoc]
    rw [show stdSimplex.map (emb ({Fin.last (m + 1)} : Finset (Fin (m + 2))) (card_singleton _)) =
      vF m ≫ (Sp.{u} (m + 1)).ι from rfl, Category.assoc, hlF1, ← Category.assoc, ← Category.assoc,
      ← Category.assoc]
    congr 1
    rw [← cancel_mono (Sp.{u} (m + 2)).ι, Category.assoc, spF_ι]
    change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
    rw [← Functor.map_comp, emb_vertex]
  have hA : fA ≫ p = A.ι ≫ b := by
    simp only [fA, Category.assoc]
    rw [hlF2, ← faceLift_ι, Category.assoc, IsIso.inv_hom_id_assoc]
  have hB : fB ≫ p = Bf.ι ≫ b := by
    simp only [fB, Category.assoc]
    rw [hφ]; rfl
  obtain ⟨φ', hφ'₁, hφ'₂, hφ'p⟩ := glue2 p b C A Bf hinf hCA hCB fA fB w hA hB
  have heq0 : ofFaces.{u} (𝒟₀ m) = A ⊔ Bf := by
    rw [show 𝒟₀ m = insert (F m) {Lst m} from rfl, ofFaces_insert, ← face_eq_ofFaces, sup_comm]
  let φ₀ : ((ofFaces (𝒟₀ m) : (Δ[m + 2] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E :=
    Subcomplex.homOfLE heq0.le ≫ φ'
  have hφ₀ : φ₀ ≫ p = (ofFaces (𝒟₀ m)).ι ≫ b := by
    simp only [φ₀, Category.assoc]; rw [hφ'p]; rfl
  have stage1 := stage p b (𝒟₀ m) φ₀ hφ₀ (𝒥 m) (cell m) (dim m) (card_cell m) (kk m)
    (fun J hJ W _ hWJ => by rw [exists_ne_iff, enum_kk]; exact H1 m hJ W hWJ)
    (fun J hJ J' hJ' hc hne W _ hW hW' => H2 m hJ hJ' hc hne W hW hW')
    (fun J hJ D _ ψ hψ _ hD => innerLift p (i := kk m J)
      (by rw [Fin.lt_def]; change 0 < (J.filter _).card; rw [filter_of_mem_𝒥 m hJ]
          exact card_pos.2 ((mem_𝒥 m).1 hJ).1)
      (by rw [Fin.lt_def]; change (J.filter _).card < dim m J; rw [dim]; omega)
      (hornToD _ _ _ D hD ≫ ψ) (faceEmb (cell m J) (card_cell m J) ≫ b)
      (by rw [Category.assoc, hψ, ← Category.assoc, hornToD_ι, Category.assoc]))
  obtain ⟨hle, φfin, hφfin, hres⟩ := stage1
  let Dfin := ofFaces.{u} (𝒟₀ m ∪ cell m '' (𝒥 m : Set (Finset (Fin (m + 3)))))
  have htop : Subcomplex.range (𝟙 (Δ[m + 2] : SSet.{u})) ≤ Dfin := by
    rintro U _ ⟨z, rfl⟩
    exact ⟨_, Or.inr ⟨_, univ_mem_𝒥 m, rfl⟩, by rw [cell_univ]; exact subset_univ _⟩
  let incl := Subcomplex.lift (𝟙 (Δ[m + 2] : SSet.{u})) htop
  have key : ∀ (V : Finset (Fin (m + 3))) {d : ℕ} (hV : V.card = d + 1) (hVA : face V ≤ A ⊔ Bf)
      (f : (Δ[d] : SSet.{u}) ⟶ (Δ[m + 2] : SSet.{u})), faceEmb V hV = f →
      f ≫ incl ≫ φfin = faceLift V hV ≫ Subcomplex.homOfLE hVA ≫ φ' := by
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
  refine ⟨incl ≫ φfin, Sp_hom_ext _ _ fun i => ?_, ?_⟩
  · rw [← Category.assoc, show spEdge i ≫ (Sp.{u} (m + 2)).ι = edgeMap i from rfl]
    induction i using Fin.lastCases with
    | last =>
      rw [key (Lst m) (card_edgeSet _) le_sup_right _ rfl, hφ'₂, ← Category.assoc]
      congr 1
    | cast j =>
      have hEA : face.{u} (edgeSet j.castSucc) ≤ A := (face_le_face_iff _ _).2 (edge_sub_F m j)
      rw [key _ (card_edgeSet _) (hEA.trans le_sup_left) _ rfl, ← Subcomplex.homOfLE_comp hEA le_sup_left,
        Category.assoc, hφ'₁]
      simp only [fA]
      rw [← Category.assoc, faceLift_homOfLE _ _ (card_F m) (edge_sub_F m j) _ (emb_edge m j), Category.assoc,
        IsIso.hom_inv_id_assoc,
        show stdSimplex.map (emb (edgeSet j) (card_edgeSet j)) = spEdge j ≫ (Sp.{u} (m + 1)).ι from rfl,
        Category.assoc, hlF1, ← Category.assoc, spEdge_spF]
  · rw [Category.assoc, hφfin]; rfl

end Step

/-- **The spine inclusions lift against inner fibrations.** -/
theorem P_all : ∀ n, P.{u} n
  | 0 => P_of_top (ite_eq_left_iff.2 fun h => absurd rfl h)
  | 1 => P_of_top Sp_one
  | m + 2 => step m (P_all (m + 1))

/-- **`Sp[n] ↪ Δ[n]` is inner anodyne.** -/
theorem spine_innerAnodyne (n : ℕ) : innerAnodyneExtensions (Sp.{u} n).ι := by
  intro E B p hp
  have : InnerFibration p := ⟨hp⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain ⟨l, h1, h2⟩ := P_all n p f g sq.w
  exact ⟨⟨{ l := l, fac_left := h1, fac_right := h2 }⟩⟩

end SpineAnodyne

end StableAdams.SectionedFibrationClassification
