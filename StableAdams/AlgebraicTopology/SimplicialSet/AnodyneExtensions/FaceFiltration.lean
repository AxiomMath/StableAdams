module

public import StableAdams.AlgebraicTopology.SimplicialSet.Join.HornCell
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Slice.Basic

@[expose] public section

/-!
# Extending maps along finite face filtrations of a standard simplex

A union of faces of `Δ[N]` is described by a family `𝒟` of vertex sets. To attach the face on a
vertex set `V` along a horn means: `V`, enumerated increasingly as `e : [d] ≅ V`, meets the current
union exactly in the image of `Λ^k[d]`, i.e. in the simplices missing some `e j`, `j ≠ k`. A filler
of the induced horn problem then extends a map over a fixed base simplex to the union with the face
`V`, keeping the old map. Attaching a finite family of cells in increasing cardinality, with
explicit intersection conditions, is the finite filtration used by the outer-horn and base-insertion
constructions.
-/

open CategoryTheory Simplicial Opposite SimplexCategory MorphismProperty

namespace StableAdams.SectionedFibrationClassification

namespace FaceFill

universe u

open SSet SSet.stdSimplex OrdJoin

variable {N : ℕ}

lemma vset_map {n : ℕ} {U U' : SimplexCategoryᵒᵖ} (φ : U ⟶ U') (z : (Δ[n] : SSet.{u}).obj U) :
    vset ((Δ[n] : SSet.{u}).map φ z) ⊆ vset z := by
  intro v hv
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hv
  exact Finset.mem_image.2 ⟨φ.unop.toOrderHom k, Finset.mem_univ _, rfl⟩

/-! ### Unions of faces -/

/-- The union of the faces of `Δ[N]` on the vertex sets in `𝒟`. -/
def ofFaces (𝒟 : Set (Finset (Fin (N + 1)))) : (Δ[N] : SSet.{u}).Subcomplex where
  obj U := {z | ∃ W ∈ 𝒟, vset z ⊆ W}
  map φ z hz := by
    obtain ⟨W, hW, h⟩ := hz
    exact ⟨W, hW, (vset_map φ z).trans h⟩

lemma mem_ofFaces {𝒟 : Set (Finset (Fin (N + 1)))} {U : SimplexCategoryᵒᵖ} (z : (Δ[N] : SSet.{u}).obj U) :
    z ∈ (ofFaces 𝒟).obj U ↔ ∃ W ∈ 𝒟, vset z ⊆ W := Iff.rfl

lemma ofFaces_insert (V : Finset (Fin (N + 1))) (𝒟 : Set (Finset (Fin (N + 1)))) :
    ofFaces.{u} (insert V 𝒟) = ofFaces 𝒟 ⊔ face V := by
  ext U z
  change (∃ W ∈ insert V 𝒟, vset z ⊆ W) ↔ (∃ W ∈ 𝒟, vset z ⊆ W) ∨ vset z ⊆ V
  constructor
  · rintro ⟨W, hW | hW, h⟩
    · subst hW; exact Or.inr h
    · exact Or.inl ⟨W, hW, h⟩
  · rintro (⟨W, hW, h⟩ | h)
    · exact ⟨W, Or.inr hW, h⟩
    · exact ⟨V, Or.inl rfl, h⟩

lemma face_eq_ofFaces (V : Finset (Fin (N + 1))) : face.{u} V = ofFaces {V} := by
  ext U z
  change vset z ⊆ V ↔ ∃ W ∈ ({V} : Set _), vset z ⊆ W
  exact ⟨fun h => ⟨V, rfl, h⟩, fun ⟨W, hW, h⟩ => hW ▸ h⟩

lemma notMem_range_iff_notMem_vset {n d : ℕ} (z : (Δ[n] : SSet.{u}) _⦋d⦌) (j : Fin (n + 1)) :
    j ∉ Set.range z ↔ j ∉ vset z := by
  constructor
  · intro h hj
    obtain ⟨l, -, hl⟩ := Finset.mem_image.1 hj
    exact h ⟨l, hl⟩
  · rintro h ⟨l, hl⟩
    exact h (Finset.mem_image.2 ⟨l, Finset.mem_univ _, hl⟩)

/-- **`Λ^i[N]` is the union of the faces deleting one vertex `j ≠ i`.** -/
lemma horn_eq_ofFaces (i : Fin (N + 1)) :
    horn.{u} N i = ofFaces {W | ∃ j ≠ i, W = Finset.univ.erase j} := by
  ext U z
  rw [mem_horn_iff_notMem_range (d := U.unop.len)]
  change _ ↔ ∃ W ∈ {W | ∃ j ≠ i, W = Finset.univ.erase j}, vset z ⊆ W
  constructor
  · rintro ⟨j, hj, h⟩
    refine ⟨_, ⟨j, hj, rfl⟩, fun v hv => Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
    rintro rfl
    exact (notMem_range_iff_notMem_vset z v).1 h hv
  · rintro ⟨W, ⟨j, hj, rfl⟩, h⟩
    exact ⟨j, hj, (notMem_range_iff_notMem_vset z j).2 fun hv => (Finset.mem_erase.1 (h hv)).1 rfl⟩

/-! ### Face embeddings -/

variable (V : Finset (Fin (N + 1))) {d : ℕ} (hV : V.card = d + 1)

/-- The increasing enumeration `[d] → [N]` of `V`. -/
def emb : ⦋d⦌ ⟶ ⦋N⦌ :=
  Hom.mk (V.orderEmbOfFin hV).toOrderHom

/-- The face embedding `Δ[d] → Δ[N]` onto the face on `V`. -/
abbrev faceEmb : (Δ[d] : SSet.{u}) ⟶ Δ[N] := stdSimplex.map (emb V hV)

lemma vset_faceEmb {U : SimplexCategoryᵒᵖ} (w : (Δ[d] : SSet.{u}).obj U) :
    vset ((faceEmb V hV).app U w) = (vset w).image (V.orderEmbOfFin hV) := by
  unfold vset
  rw [Finset.image_image]
  rfl

lemma faceEmb_app_injective (U : SimplexCategoryᵒᵖ) : Function.Injective ((faceEmb.{u} V hV).app U) := by
  intro x y h
  apply objEquiv.injective
  have h' : objEquiv x ≫ emb V hV = objEquiv y ≫ emb V hV :=
    (objEquiv_map_app _ x).symm.trans ((congrArg objEquiv h).trans (objEquiv_map_app _ y))
  ext k : 3
  exact (V.orderEmbOfFin hV).injective (congrArg (fun f => f.toOrderHom k) h')

lemma exists_faceEmb {U : SimplexCategoryᵒᵖ} (z : (Δ[N] : SSet.{u}).obj U) (hz : vset z ⊆ V) :
    ∃ w, (faceEmb V hV).app U w = z := by
  have hmem : ∀ k, (objEquiv z).toOrderHom k ∈ V := fun k =>
    hz (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  let g : Fin (U.unop.len + 1) → Fin (d + 1) := fun k => (V.orderIsoOfFin hV).symm ⟨_, hmem k⟩
  have hg : ∀ k, V.orderEmbOfFin hV (g k) = (objEquiv z).toOrderHom k := fun k => by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hmono : Monotone g := fun k k' hkk' =>
    (V.orderIsoOfFin hV).symm.monotone (Subtype.mk_le_mk.2 ((objEquiv z).toOrderHom.monotone hkk'))
  refine ⟨objEquiv.symm (Hom.mk ⟨g, hmono⟩), objEquiv.injective ?_⟩
  rw [objEquiv_map_app, Equiv.apply_symm_apply]
  ext k : 3
  exact hg k

lemma range_faceEmb_le : Subcomplex.range (faceEmb.{u} V hV) ≤ face V := by
  rintro U _ ⟨w, rfl⟩
  change vset _ ⊆ V
  rw [vset_faceEmb]
  intro v hv
  obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hv
  exact Finset.orderEmbOfFin_mem _ _ _

/-- `Δ[d] ≅ [V]`. -/
def faceLift : (Δ[d] : SSet.{u}) ⟶ (face V : SSet.{u}) :=
  Subcomplex.lift (faceEmb V hV) (range_faceEmb_le V hV)

@[reassoc (attr := simp)]
lemma faceLift_ι : faceLift.{u} V hV ≫ (face V).ι = faceEmb V hV := rfl

instance : IsIso (faceLift.{u} V hV) := by
  have : ∀ U, IsIso ((faceLift.{u} V hV).app U) := fun U =>
    (isIso_iff_bijective _).2 ⟨fun x y h => faceEmb_app_injective V hV U (congrArg Subtype.val h), fun z => by
      obtain ⟨w, hw⟩ := exists_faceEmb V hV z.1 z.2
      exact ⟨w, Subtype.ext hw⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-! ### Horns of faces -/

/-- The image of `Λ^k[d]` under the face embedding: vertex sets inside `V` missing some `e j`,
`j ≠ k`. -/
def HornCond (k : Fin (d + 1)) (W : Finset (Fin (N + 1))) : Prop :=
  W ⊆ V ∧ ∃ j ≠ k, V.orderEmbOfFin hV j ∉ W

lemma hornCond_faceEmb (k : Fin (d + 1)) {U : SimplexCategoryᵒᵖ} (w : ((horn.{u} d k : SSet.{u})).obj U) :
    HornCond V hV k (vset ((faceEmb V hV).app U w.1)) := by
  refine ⟨?_, ?_⟩
  · rw [vset_faceEmb]
    intro v hv
    obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 hv
    exact Finset.orderEmbOfFin_mem _ _ _
  · obtain ⟨j, hj, h⟩ := (mem_horn_iff_notMem_range (d := U.unop.len) w.1 k).1 w.2
    refine ⟨j, hj, fun hv => ?_⟩
    rw [vset_faceEmb] at hv
    obtain ⟨j', hj', e⟩ := Finset.mem_image.1 hv
    rw [(V.orderEmbOfFin hV).injective e] at hj'
    exact (notMem_range_iff_notMem_vset w.1 j).1 h hj'

/-- The horn `Λ^k[d] → D`, for `D` containing the image of the horn. -/
def hornToD (k : Fin (d + 1)) (D : (Δ[N] : SSet.{u}).Subcomplex)
    (hD : ∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U), HornCond V hV k (vset z) → z ∈ D.obj U) :
    (horn.{u} d k : SSet.{u}) ⟶ (D : SSet.{u}) :=
  Subcomplex.lift ((horn d k).ι ≫ faceEmb V hV) (by
    rintro U _ ⟨w, rfl⟩
    exact hD _ _ (hornCond_faceEmb V hV k w))

@[reassoc (attr := simp)]
lemma hornToD_ι (k : Fin (d + 1)) (D : (Δ[N] : SSet.{u}).Subcomplex) (hD) :
    hornToD V hV k D hD ≫ D.ι = (horn d k).ι ≫ faceEmb V hV := rfl

lemma isIso_hornToD (k : Fin (d + 1)) (D : (Δ[N] : SSet.{u}).Subcomplex) (hD)
    (hD' : ∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U), z ∈ D.obj U → HornCond V hV k (vset z)) :
    IsIso (hornToD V hV k D hD) := by
  have : ∀ U, IsIso ((hornToD V hV k D hD).app U) := fun U =>
    (isIso_iff_bijective _).2 ⟨fun x y h => Subtype.ext (faceEmb_app_injective V hV U (congrArg Subtype.val h)),
      fun z => by
        obtain ⟨hsub, j, hj, hjz⟩ := hD' U z.1 z.2
        obtain ⟨w, hw⟩ := exists_faceEmb V hV z.1 hsub
        refine ⟨⟨w, ?_⟩, Subtype.ext hw⟩
        rw [mem_horn_iff_notMem_range (d := U.unop.len)]
        refine ⟨j, hj, (notMem_range_iff_notMem_vset w j).2 fun hjw => hjz ?_⟩
        rw [← hw, vset_faceEmb]
        exact Finset.mem_image_of_mem _ hjw⟩
  exact NatIso.isIso_of_isIso_app _

/-! ### Attaching one face along a horn -/

variable {E S : SSet.{u}} (p : E ⟶ S) (b : (Δ[N] : SSet.{u}) ⟶ S)

/-- **Attaching a face along a horn**: if `[V]` meets `D` exactly in the image of `Λ^k[d]`, a filler
of the induced horn problem extends `φ : D → E` over `b` to `D ∪ [V]`, keeping `φ`. -/
theorem attach (D : (Δ[N] : SSet.{u}).Subcomplex) (φ : (D : SSet.{u}) ⟶ E) (hφ : φ ≫ p = D.ι ≫ b)
    (k : Fin (d + 1))
    (hD : ∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U), HornCond V hV k (vset z) → z ∈ D.obj U)
    (hD' : ∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U), z ∈ D.obj U → vset z ⊆ V →
      HornCond V hV k (vset z))
    (l : (Δ[d] : SSet.{u}) ⟶ E) (hl₁ : (horn d k).ι ≫ l = hornToD V hV k D hD ≫ φ)
    (hl₂ : l ≫ p = faceEmb V hV ≫ b) :
    ∃ ψ : ((D ⊔ face V : (Δ[N] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E,
      Subcomplex.homOfLE le_sup_left ≫ ψ = φ ∧ ψ ≫ p = (D ⊔ face V).ι ≫ b := by
  let I := D ⊓ face V
  let hI := hornToD V hV k I (fun U z hz => ⟨hD U z hz, hz.1⟩)
  have : IsIso hI := isIso_hornToD V hV k I _ (fun U z hz => hD' U z hz.1 hz.2)
  let ψV : (face V : SSet.{u}) ⟶ E := inv (faceLift V hV) ≫ l
  have w : Subcomplex.homOfLE (inf_le_left : I ≤ D) ≫ φ = Subcomplex.homOfLE (inf_le_right : I ≤ face V) ≫ ψV := by
    rw [← cancel_epi hI]
    have e1 : hI ≫ Subcomplex.homOfLE (inf_le_left : I ≤ D) = hornToD V hV k D hD := by
      rw [← cancel_mono D.ι]; rfl
    have e2 : hI ≫ Subcomplex.homOfLE (inf_le_right : I ≤ face V) = (horn d k).ι ≫ faceLift V hV := by
      rw [← cancel_mono (face V).ι]; rfl
    rw [← Category.assoc, e1, ← hl₁, ← Category.assoc, e2]
    simp [ψV]
  let sq : Subcomplex.BicartSq I D (face V) (D ⊔ face V) := { sup_eq := rfl, inf_eq := rfl }
  refine ⟨sq.isPushout.desc φ ψV w, sq.isPushout.inl_desc _ _ _, ?_⟩
  refine sq.isPushout.hom_ext ?_ ?_
  · rw [← Category.assoc, sq.isPushout.inl_desc, hφ]; rfl
  · rw [← Category.assoc, sq.isPushout.inr_desc]
    change inv (faceLift V hV) ≫ l ≫ p = _
    rw [hl₂, ← faceLift_ι]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    rfl

/-! ### Finite filtrations in increasing cardinality -/

/-- `φ₀ : D₀ → E` over `b` extends to `D`. -/
def Ext (D₀ : (Δ[N] : SSet.{u}).Subcomplex) (φ₀ : (D₀ : SSet.{u}) ⟶ E) (D : (Δ[N] : SSet.{u}).Subcomplex) : Prop :=
  ∃ (h : D₀ ≤ D) (φ : (D : SSet.{u}) ⟶ E), φ ≫ p = D.ι ≫ b ∧ Subcomplex.homOfLE h ≫ φ = φ₀

/-- **Attaching a finite family of cells in increasing cardinality.** Cell `cell J`, enumerated by
`e_J`, is attached along `Λ^{k J}`; `H1` says it meets the faces in `𝒟₀` and the strictly smaller
cells exactly in that horn, `H2` that a cell of the same cardinality meets it inside those, and
`hfill` supplies the fillers. -/
theorem stage (𝒟₀ : Set (Finset (Fin (N + 1))))
    (φ₀ : ((ofFaces 𝒟₀ : (Δ[N] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E) (hφ₀ : φ₀ ≫ p = (ofFaces 𝒟₀).ι ≫ b)
    (𝒥 : Finset (Finset (Fin (N + 1)))) (cell : Finset (Fin (N + 1)) → Finset (Fin (N + 1)))
    (d : Finset (Fin (N + 1)) → ℕ) (hc : ∀ J, (cell J).card = d J + 1) (k : ∀ J, Fin (d J + 1))
    (H1 : ∀ J ∈ 𝒥, ∀ W : Finset (Fin (N + 1)), W.Nonempty → W ⊆ cell J →
      (((∃ U ∈ 𝒟₀, W ⊆ U) ∨ ∃ J' ∈ 𝒥, J'.card < J.card ∧ W ⊆ cell J') ↔
        ∃ j ≠ k J, (cell J).orderEmbOfFin (hc J) j ∉ W))
    (H2 : ∀ J ∈ 𝒥, ∀ J' ∈ 𝒥, J'.card = J.card → J' ≠ J → ∀ W : Finset (Fin (N + 1)), W.Nonempty →
      W ⊆ cell J → W ⊆ cell J' → (∃ U ∈ 𝒟₀, W ⊆ U) ∨ ∃ J'' ∈ 𝒥, J''.card < J.card ∧ W ⊆ cell J'')
    (hfill : ∀ J ∈ 𝒥, ∀ (D : (Δ[N] : SSet.{u}).Subcomplex) (h₀ : ofFaces 𝒟₀ ≤ D) (φ : (D : SSet.{u}) ⟶ E),
      φ ≫ p = D.ι ≫ b → Subcomplex.homOfLE h₀ ≫ φ = φ₀ →
      ∀ hD : (∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U),
        HornCond (cell J) (hc J) (k J) (vset z) → z ∈ D.obj U),
      ∃ l : (Δ[d J] : SSet.{u}) ⟶ E, (horn (d J) (k J)).ι ≫ l = hornToD _ _ _ D hD ≫ φ ∧
        l ≫ p = faceEmb (cell J) (hc J) ≫ b) :
    Ext p b (ofFaces 𝒟₀) φ₀ (ofFaces (𝒟₀ ∪ cell '' (𝒥 : Set (Finset (Fin (N + 1)))))) := by
  classical
  suffices key : ∀ (n : ℕ) (𝒢 : Finset (Finset (Fin (N + 1)))), 𝒢.card = n → 𝒢 ⊆ 𝒥 →
      (∀ J ∈ 𝒢, ∀ J' ∈ 𝒥, J'.card < J.card → J' ∈ 𝒢) →
      Ext p b (ofFaces 𝒟₀) φ₀ (ofFaces (𝒟₀ ∪ cell '' (𝒢 : Set (Finset (Fin (N + 1)))))) from
    key _ 𝒥 rfl subset_rfl fun _ _ _ h _ => h
  intro n
  induction n with
  | zero =>
    intro 𝒢 h𝒢 _ _
    rw [Finset.card_eq_zero.1 h𝒢, Finset.coe_empty, Set.image_empty, Set.union_empty]
    exact ⟨le_rfl, φ₀, hφ₀, by rw [Subcomplex.homOfLE_refl, Category.id_comp]⟩
  | succ n ih =>
    intro 𝒢 h𝒢 hsub hinit
    obtain ⟨J, hJ𝒢, hJmax⟩ := Finset.exists_max_image 𝒢 Finset.card
      (Finset.card_pos.1 (by rw [h𝒢]; omega))
    have hJ : J ∈ 𝒥 := hsub hJ𝒢
    let 𝒢' := 𝒢.erase J
    have hinit' : ∀ J₁ ∈ 𝒢', ∀ J' ∈ 𝒥, J'.card < J₁.card → J' ∈ 𝒢' := by
      intro J₁ hJ₁ J' hJ' hlt
      have hJ₁𝒢 := Finset.mem_of_mem_erase hJ₁
      refine Finset.mem_erase.2 ⟨fun e => ?_, hinit J₁ hJ₁𝒢 J' hJ' hlt⟩
      subst e
      exact absurd (hJmax J₁ hJ₁𝒢) (by omega)
    obtain ⟨h₀, φ, hφ, hφ₀'⟩ := ih 𝒢' (by rw [Finset.card_erase_of_mem hJ𝒢, h𝒢]; rfl)
      ((Finset.erase_subset _ _).trans hsub) hinit'
    let D := ofFaces.{u} (𝒟₀ ∪ cell '' (𝒢' : Set (Finset (Fin (N + 1)))))
    have hcond : ∀ W : Finset (Fin (N + 1)), W.Nonempty → W ⊆ cell J →
        ((∃ U ∈ 𝒟₀ ∪ cell '' (𝒢' : Set (Finset (Fin (N + 1)))), W ⊆ U) ↔
          ∃ j ≠ k J, (cell J).orderEmbOfFin (hc J) j ∉ W) := by
      intro W hW hWJ
      rw [← H1 J hJ W hW hWJ]
      constructor
      · rintro ⟨U, hU | ⟨J', hJ', rfl⟩, hWU⟩
        · exact Or.inl ⟨U, hU, hWU⟩
        · have hJ'𝒢 := Finset.mem_of_mem_erase hJ'
          have hne : J' ≠ J := Finset.ne_of_mem_erase hJ'
          rcases (hJmax J' hJ'𝒢).lt_or_eq with hlt | heq
          · exact Or.inr ⟨J', hsub hJ'𝒢, hlt, hWU⟩
          · exact H2 J hJ J' (hsub hJ'𝒢) heq hne W hW hWJ hWU
      · rintro (⟨U, hU, hWU⟩ | ⟨J', hJ', hlt, hWU⟩)
        · exact ⟨U, Or.inl hU, hWU⟩
        · refine ⟨cell J', Or.inr ⟨J', Finset.mem_erase.2 ⟨?_, hinit J hJ𝒢 J' hJ' hlt⟩, rfl⟩, hWU⟩
          rintro rfl; exact absurd hlt (lt_irrefl _)
    have hD : ∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U),
        HornCond (cell J) (hc J) (k J) (vset z) → z ∈ D.obj U := fun U z hz =>
      (hcond _ (vset_nonempty z) hz.1).2 hz.2
    have hD' : ∀ (U : SimplexCategoryᵒᵖ) (z : (Δ[N] : SSet.{u}).obj U), z ∈ D.obj U → vset z ⊆ cell J →
        HornCond (cell J) (hc J) (k J) (vset z) := fun U z hz hzJ =>
      ⟨hzJ, (hcond _ (vset_nonempty z) hzJ).1 hz⟩
    obtain ⟨l, hl₁, hl₂⟩ := hfill J hJ D h₀ φ hφ hφ₀' hD
    obtain ⟨ψ, hψ₁, hψ₂⟩ := attach (cell J) (hc J) p b D φ hφ (k J) hD hD' l hl₁ hl₂
    have hset : 𝒟₀ ∪ cell '' (𝒢 : Set (Finset (Fin (N + 1)))) =
        insert (cell J) (𝒟₀ ∪ cell '' (𝒢' : Set (Finset (Fin (N + 1))))) := by
      ext U
      constructor
      · rintro (h | ⟨J', hJ', rfl⟩)
        · exact Or.inr (Or.inl h)
        · by_cases hJJ : J' = J
          · subst hJJ; exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨J', Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hJJ, hJ'⟩), rfl⟩)
      · rintro (rfl | h | ⟨J', hJ', rfl⟩)
        · exact Or.inr ⟨J, Finset.mem_coe.2 hJ𝒢, rfl⟩
        · exact Or.inl h
        · exact Or.inr ⟨J', Finset.mem_coe.2 (Finset.mem_of_mem_erase hJ'), rfl⟩
    rw [hset, ofFaces_insert]
    refine ⟨h₀.trans le_sup_left, ψ, hψ₂, ?_⟩
    rw [← Subcomplex.homOfLE_comp h₀ le_sup_left, Category.assoc, hψ₁, hφ₀']

/-! ### Enumerations, restrictions and gluing -/

section Tools

variable (V : Finset (Fin (N + 1))) {d : ℕ} (hV : V.card = d + 1)

/-- Any strictly increasing map onto `V` is the increasing enumeration of `V`. -/
lemma emb_eq_of (f : ⦋d⦌ ⟶ ⦋N⦌) (hf : StrictMono f.toOrderHom) (hfV : ∀ x, f.toOrderHom x ∈ V) :
    emb V hV = f := by
  ext x : 3
  exact (congrFun (Finset.orderEmbOfFin_unique hV hfV hf) x).symm

/-- The enumeration of `V` sends `i` to `c` when exactly `i` elements of `V` lie below `c`. -/
lemma orderEmbOfFin_eq_of_card (c : Fin (N + 1)) (hc : c ∈ V) (i : ℕ) (hi : i < d + 1)
    (h : (V.filter (· < c)).card = i) : V.orderEmbOfFin hV ⟨i, hi⟩ = c := by
  let k := (V.orderIsoOfFin hV).symm ⟨c, hc⟩
  have hk : V.orderEmbOfFin hV k = c := by
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hfil : V.filter (· < c) = (Finset.Iio k).image (V.orderEmbOfFin hV) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvV, hvc⟩ := Finset.mem_filter.1 hv
      obtain ⟨j, rfl⟩ : v ∈ Set.range (V.orderEmbOfFin hV) := by
        rw [Finset.range_orderEmbOfFin]; exact hvV
      refine Finset.mem_image.2 ⟨j, Finset.mem_Iio.2 ?_, rfl⟩
      rw [← hk] at hvc
      exact (V.orderEmbOfFin hV).lt_iff_lt.1 hvc
    · intro hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hv
      refine Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem _ _ _, ?_⟩
      rw [← hk]
      exact (V.orderEmbOfFin hV).lt_iff_lt.2 (Finset.mem_Iio.1 hj)
  have : k = ⟨i, hi⟩ := by
    apply Fin.ext
    change k.val = i
    rw [← h, hfil, Finset.card_image_of_injective _ (V.orderEmbOfFin hV).injective, Fin.card_Iio]
  rw [← this, hk]

lemma exists_ne_iff (k : Fin (d + 1)) (W : Finset (Fin (N + 1))) :
    (∃ j ≠ k, V.orderEmbOfFin hV j ∉ W) ↔ ∃ v ∈ V, v ≠ V.orderEmbOfFin hV k ∧ v ∉ W := by
  constructor
  · rintro ⟨j, hj, h⟩
    exact ⟨_, Finset.orderEmbOfFin_mem _ _ _, fun e => hj ((V.orderEmbOfFin hV).injective e), h⟩
  · rintro ⟨v, hv, hvk, h⟩
    obtain ⟨j, rfl⟩ : v ∈ Set.range (V.orderEmbOfFin hV) := by
      rw [Finset.range_orderEmbOfFin]; exact hv
    exact ⟨j, fun e => hvk (e ▸ rfl), h⟩

/-- Restricting the simplex on `V'` to a smaller face. -/
lemma faceLift_homOfLE {V' : Finset (Fin (N + 1))} {d' : ℕ} (hV' : V'.card = d' + 1) (hle : V ⊆ V')
    (θ : ⦋d⦌ ⟶ ⦋d'⦌) (hθ : θ ≫ emb V' hV' = emb V hV) :
    faceLift.{u} V hV ≫ Subcomplex.homOfLE ((face_le_face_iff _ _).2 hle) = stdSimplex.map θ ≫ faceLift V' hV' := by
  rw [← cancel_mono (face V').ι]
  change faceEmb V hV = stdSimplex.map θ ≫ faceEmb V' hV'
  rw [← Functor.map_comp, hθ]

end Tools

/-- **Gluing two maps** agreeing on the intersection of their domains. -/
theorem glue2 (C A B : (Δ[N] : SSet.{u}).Subcomplex) (hinf : A ⊓ B = C) (hCA : C ≤ A) (hCB : C ≤ B)
    (fA : (A : SSet.{u}) ⟶ E) (fB : (B : SSet.{u}) ⟶ E)
    (w : Subcomplex.homOfLE hCA ≫ fA = Subcomplex.homOfLE hCB ≫ fB)
    (hA : fA ≫ p = A.ι ≫ b) (hB : fB ≫ p = B.ι ≫ b) :
    ∃ φ : ((A ⊔ B : (Δ[N] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ E, Subcomplex.homOfLE le_sup_left ≫ φ = fA ∧
      Subcomplex.homOfLE le_sup_right ≫ φ = fB ∧ φ ≫ p = (A ⊔ B).ι ≫ b := by
  let sq : Subcomplex.BicartSq C A B (A ⊔ B) := { sup_eq := rfl, inf_eq := hinf }
  refine ⟨sq.isPushout.desc fA fB w, sq.isPushout.inl_desc _ _ _, sq.isPushout.inr_desc _ _ _, ?_⟩
  refine sq.isPushout.hom_ext ?_ ?_
  · rw [← Category.assoc, sq.isPushout.inl_desc, hA]; rfl
  · rw [← Category.assoc, sq.isPushout.inr_desc, hB]; rfl

lemma Ext.trans {D₀ D₁ D₂ : (Δ[N] : SSet.{u}).Subcomplex} {φ₀ : (D₀ : SSet.{u}) ⟶ E}
    (h : Ext p b D₀ φ₀ D₁)
    (h' : ∀ (φ₁ : (D₁ : SSet.{u}) ⟶ E), φ₁ ≫ p = D₁.ι ≫ b → ∀ (hle : D₀ ≤ D₁),
      Subcomplex.homOfLE hle ≫ φ₁ = φ₀ → Ext p b D₁ φ₁ D₂) : Ext p b D₀ φ₀ D₂ := by
  obtain ⟨h01, φ₁, hφ₁, hr₁⟩ := h
  obtain ⟨h12, φ₂, hφ₂, hr₂⟩ := h' φ₁ hφ₁ h01 hr₁
  exact ⟨h01.trans h12, φ₂, hφ₂, by rw [← Subcomplex.homOfLE_comp h01 h12, Category.assoc, hr₂, hr₁]⟩

end FaceFill

end StableAdams.SectionedFibrationClassification
