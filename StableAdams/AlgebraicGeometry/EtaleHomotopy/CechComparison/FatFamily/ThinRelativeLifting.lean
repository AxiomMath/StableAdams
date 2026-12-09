module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.SimplicialScheme
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinMap
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.FatGermBijection
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtension
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopyExtensionAtOne
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.PiBijectiveFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Relative fat/thin comparison and thin relative lifting

`Fat.FatThinRel Y E` is the relative form of the fat/thin comparison. A fully compatible fat
family on a parameter space `L` that is thin on a subcomplex `K ⊆ L` is fat homotopic, relative
to `K`, to a thin family. Equivalently, the restriction map from maps out of the diagonal to the
fat mapping space has the relative homotopy lifting property. Classically, this is the
statement that the restriction is a weak equivalence of Kan complexes.

* `fatDesc₂`: the glued fat family on `L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]`; fat families on this union are
  determined by the two ends and the side (`fat_ext_union`).
* `fatHEP`: the fat homotopy extension property into an `N`-coskeletal Kan complex with a vertex.
* `thinRelSimp`: thin relative homotopy lifting for the diagonal comparison of the bisimplicial
  types `PB S` and `QB S` of a simplicial scheme, given `FatThinRel` for both.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet

namespace StableAdams.EtaleHomotopyType

namespace Fat

variable {Y : SimplicialObject SSet.{u}} {E : SSet.{u}}

variable (Y E) in
/-- **The relative fat/thin comparison** (requested interface). -/
def FatThinRel : Prop :=
  ∀ (L : SSet.{u}) (K : L.Subcomplex) (f : FatFam Y L E), CompatAll f →
    ∀ gK : diag Y ⊗ (K : SSet.{u}) ⟶ E, par K.ι f = thinFam Y gK →
      ∃ (g : diag Y ⊗ L ⟶ E) (G : FatFam Y (L ⊗ Δ[1]) E),
        (diag Y ◁ K.ι) ≫ g = gK ∧ CompatAll G ∧ par ι₀ G = f ∧ par ι₁ G = thinFam Y g ∧
        par (K.ι ▷ Δ[1]) G = thinFam Y ((diag Y ◁ CartesianMonoidalCategory.fst _ _) ≫ gK)

/-- The functor `Y_q ⊗ (Δ[q] ⊗ -)`. -/
abbrev tl (Y : SimplicialObject SSet.{u}) (q : ℕ) : SSet.{u} ⥤ SSet.{u} :=
  tensorLeft Δ[q] ⋙ tensorLeft (Y.obj (op ⦋q⦌))

/-! ### Gluing on `L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]` -/

section Desc₂

open StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor

variable {L : SSet.{u}} (K : L.Subcomplex) (f₀ f₁ : FatFam Y L E)
  (hK : FatFam Y ((K : SSet.{u}) ⊗ Δ[1]) E)

open Classical in
/-- The value of the glued family. -/
def d2App (q : ℕ) (n : SimplexCategoryᵒᵖ)
    (x : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K.unionProd ∂Δ[1] : SSet.{u}))).obj n) : E.obj n :=
  if h : x.2.2.1.1 ∈ K.obj n then (hK q).app n (x.1, (x.2.1, (⟨x.2.2.1.1, h⟩, x.2.2.1.2)))
  else if x.2.2.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n then
    (f₀ q).app n (x.1, (x.2.1, x.2.2.1.1))
  else (f₁ q).app n (x.1, (x.2.1, x.2.2.1.1))

variable {K f₀ f₁ hK}

lemma d2_bd {n : SimplexCategoryᵒᵖ} {l : L.obj n} {t : (Δ[1] : SSet.{u}).obj n}
    (hx : (l, t) ∈ (K.unionProd ∂Δ[1]).obj n) (hl : l ∉ K.obj n) :
    t ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj n := by
  rcases (Subcomplex.mem_unionProd_iff _ _ (l, t)).1 hx with h | h
  · exact h
  · exact absurd h hl

open Classical in
/-- **The glued fat family** on `L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]`. -/
def fatDesc₂ (h₀ : par ι₀ hK = par K.ι f₀) (h₁ : par ι₁ hK = par K.ι f₁) :
    FatFam Y (K.unionProd ∂Δ[1] : SSet.{u}) E := fun q =>
  { app := fun n => TypeCat.ofHom (d2App K f₀ f₁ hK q n)
    naturality := fun n m φ => by
      ext ⟨y, s, ⟨⟨l, t⟩, hx⟩⟩
      change d2App K f₀ f₁ hK q m ((Y.obj (op ⦋q⦌)).map φ y,
        ((Δ[q] : SSet.{u}).map φ s, ⟨(L.map φ l, (Δ[1] : SSet.{u}).map φ t), _⟩)) =
        E.map φ (d2App K f₀ f₁ hK q n (y, (s, ⟨(l, t), hx⟩)))
      unfold d2App
      dsimp only
      by_cases hl : l ∈ K.obj n
      · have hl' : L.map φ l ∈ K.obj m := K.map φ hl
        simp only [hl, hl', ↓reduceDIte]
        let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ ((K : SSet.{u}) ⊗ Δ[1]))).obj n := (y, (s, (⟨l, hl⟩, t)))
        exact NatTrans.naturality_apply (hK q) φ z
      · have hb := d2_bd hx hl
        simp only [hl, ↓reduceDIte]
        by_cases h0 : t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n
        · have h0' : (Δ[1] : SSet.{u}).map φ t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
            Λ[1, 0].map φ h0
          simp only [h0, h0', ↓reduceIte]
          by_cases hl' : L.map φ l ∈ K.obj m
          · simp only [hl', ↓reduceDIte]
            let k' : ((K : SSet.{u})).obj m := ⟨L.map φ l, hl'⟩
            let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K : SSet.{u}))).obj m :=
              ((Y.obj (op ⦋q⦌)).map φ y, ((Δ[q] : SSet.{u}).map φ s, k'))
            have e : ((k', (Δ[1] : SSet.{u}).map φ t) : ((K : SSet.{u}) ⊗ Δ[1]).obj m) =
                ι₀.app m k' := eq_ι₀_of_mem_horn (X := (K : SSet.{u})) _ h0'
            have h0q := ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h₀ q) m) w
            let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L)).obj n := (y, (s, l))
            refine Eq.trans ?_ ((h0q.trans rfl).trans (NatTrans.naturality_apply (f₀ q) φ z))
            change (hK q).app m (w.1, (w.2.1, (k', (Δ[1] : SSet.{u}).map φ t))) =
              (hK q).app m (w.1, (w.2.1, ι₀.app m k'))
            rw [e]
          · simp only [hl', ↓reduceDIte, h0', ↓reduceIte]
            let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L)).obj n := (y, (s, l))
            exact NatTrans.naturality_apply (f₀ q) φ z
        · have h1 := mem_horn₁₁_of_boundary hb h0
          have h1' : (Δ[1] : SSet.{u}).map φ t ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
            Λ[1, 1].map φ h1
          have h0' := not_mem_horn₁₀_of_mem_horn₁₁ h1'
          simp only [h0, h0', ↓reduceIte]
          by_cases hl' : L.map φ l ∈ K.obj m
          · simp only [hl', ↓reduceDIte]
            let k' : ((K : SSet.{u})).obj m := ⟨L.map φ l, hl'⟩
            let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K : SSet.{u}))).obj m :=
              ((Y.obj (op ⦋q⦌)).map φ y, ((Δ[q] : SSet.{u}).map φ s, k'))
            have e : ((k', (Δ[1] : SSet.{u}).map φ t) : ((K : SSet.{u}) ⊗ Δ[1]).obj m) =
                ι₁.app m k' := eq_ι₁_of_mem_horn (X := (K : SSet.{u})) _ h1'
            have h1q := ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h₁ q) m) w
            let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L)).obj n := (y, (s, l))
            refine Eq.trans ?_ ((h1q.trans rfl).trans (NatTrans.naturality_apply (f₁ q) φ z))
            change (hK q).app m (w.1, (w.2.1, (k', (Δ[1] : SSet.{u}).map φ t))) =
              (hK q).app m (w.1, (w.2.1, ι₁.app m k'))
            rw [e]
          · simp only [hl', ↓reduceDIte]
            let z : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L)).obj n := (y, (s, l))
            exact NatTrans.naturality_apply (f₁ q) φ z }

variable (K) in
/-- The end `L ⟶ L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]` at `0`. -/
def e₀ : L ⟶ (K.unionProd ∂Δ[1] : SSet.{u}) :=
  Subcomplex.lift ι₀ (by
    rintro n _ ⟨l, rfl⟩
    induction n using Opposite.rec with | op n => ?_
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (horn_le_boundary' _ _ ((mem_horn₁₀ _).2 fun k => rfl))))

variable (K) in
/-- The end at `1`. -/
def e₁ : L ⟶ (K.unionProd ∂Δ[1] : SSet.{u}) :=
  Subcomplex.lift ι₁ (by
    rintro n _ ⟨l, rfl⟩
    induction n using Opposite.rec with | op n => ?_
    exact (Subcomplex.mem_unionProd_iff _ _ _).2
      (Or.inl (horn_le_boundary' _ _ ((mem_horn₁₁ _).2 fun k => rfl))))

lemma e₀_ι : e₀ K ≫ (K.unionProd ∂Δ[1]).ι = ι₀ := rfl
lemma e₁_ι : e₁ K ≫ (K.unionProd ∂Δ[1]).ι = ι₁ := rfl

variable (h₀ : par ι₀ hK = par K.ι f₀) (h₁ : par ι₁ hK = par K.ι f₁)

include h₀ h₁ in
lemma par_e₀_fatDesc₂ : par (e₀ K) (fatDesc₂ h₀ h₁) = f₀ := by
  funext q
  ext n ⟨y, s, l⟩
  induction n using Opposite.rec with | op n => ?_
  change d2App K f₀ f₁ hK q _ (y, (s, ⟨(l, (ι₀.app _ l).2), _⟩)) = _
  unfold d2App
  split_ifs with hl h0
  · let k : ((K : SSet.{u})).obj _ := ⟨l, hl⟩
    let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K : SSet.{u}))).obj _ := (y, (s, k))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h₀ q) _) w
  · rfl
  · exact absurd ((mem_horn₁₀ _).2 fun k => rfl) h0

include h₀ h₁ in
lemma par_e₁_fatDesc₂ : par (e₁ K) (fatDesc₂ h₀ h₁) = f₁ := by
  funext q
  ext n ⟨y, s, l⟩
  induction n using Opposite.rec with | op n => ?_
  change d2App K f₀ f₁ hK q _ (y, (s, ⟨(l, (ι₁.app _ l).2), _⟩)) = _
  unfold d2App
  split_ifs with hl h0
  · let k : ((K : SSet.{u})).obj _ := ⟨l, hl⟩
    let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K : SSet.{u}))).obj _ := (y, (s, k))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h₁ q) _) w
  · exact absurd ((mem_horn₁₀ _).1 h0 0) (show ¬ ((1 : Fin 2) = 0) by decide)
  · rfl

include h₀ h₁ in
lemma par_ι₂_fatDesc₂ : par (Subcomplex.unionProd.ι₂ K ∂Δ[1]) (fatDesc₂ h₀ h₁) = hK := by
  funext q
  ext n ⟨y, s, k, t⟩
  change d2App K f₀ f₁ hK q _ (y, (s, ⟨(k.1, t), _⟩)) = _
  unfold d2App
  rw [dite_eq_left k.2]
  rfl

omit h₀ h₁ in
/-- **Fat families on `L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]` are determined by the two ends and the side.** -/
lemma fat_ext_union {F F' : FatFam Y (K.unionProd ∂Δ[1] : SSet.{u}) E}
    (h0 : par (e₀ K) F = par (e₀ K) F') (h1 : par (e₁ K) F = par (e₁ K) F')
    (hk : par (Subcomplex.unionProd.ι₂ K ∂Δ[1]) F = par (Subcomplex.unionProd.ι₂ K ∂Δ[1]) F') :
    F = F' := by
  funext q
  ext n ⟨y, s, ⟨⟨l, t⟩, hx⟩⟩
  by_cases hl : l ∈ K.obj n
  · let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ ((K : SSet.{u}) ⊗ Δ[1]))).obj n := (y, (s, (⟨l, hl⟩, t)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun hk q) n) w
  · have hb := d2_bd hx hl
    let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ L)).obj n := (y, (s, l))
    by_cases h0' : t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n
    · have e : ((y, (s, ⟨(l, t), hx⟩)) :
          (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K.unionProd ∂Δ[1] : SSet.{u}))).obj n) =
          (Y.obj (op ⦋q⦌) ◁ (Δ[q] ◁ e₀ K)).app n w :=
        Prod.ext rfl (Prod.ext rfl (Subtype.ext (eq_ι₀_of_mem_horn (X := L) (l, t) h0')))
      rw [e]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h0 q) n) w
    · have h1' := mem_horn₁₁_of_boundary hb h0'
      have e : ((y, (s, ⟨(l, t), hx⟩)) :
          (Y.obj (op ⦋q⦌) ⊗ (Δ[q] ⊗ (K.unionProd ∂Δ[1] : SSet.{u}))).obj n) =
          (Y.obj (op ⦋q⦌) ◁ (Δ[q] ◁ e₁ K)).app n w :=
        Prod.ext rfl (Prod.ext rfl (Subtype.ext (eq_ι₁_of_mem_horn (X := L) (l, t) h1')))
      rw [e]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrFun h1 q) n) w

include h₀ h₁ in
/-- The glued family is fully compatible. -/
lemma compatAll_fatDesc₂ (hf₀ : CompatAll f₀) (hf₁ : CompatAll f₁) (hhK : CompatAll hK) :
    CompatAll (fatDesc₂ h₀ h₁) := by
  intro p q' q θ _ hpq
  ext n ⟨y, s, ⟨⟨l, t⟩, hx⟩⟩
  change d2App K f₀ f₁ hK q' n ((Y.map θ.op).app n y, (s, ⟨(l, t), hx⟩)) =
    d2App K f₀ f₁ hK q n (y, ((SSet.stdSimplex.map θ).app n s, ⟨(l, t), hx⟩))
  unfold d2App
  split_ifs with hl h0
  · let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q'] ⊗ ((K : SSet.{u}) ⊗ Δ[1]))).obj n := (y, (s, (⟨l, hl⟩, t)))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hhK p θ hpq) n) w
  · let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q'] ⊗ L)).obj n := (y, (s, l))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf₀ p θ hpq) n) w
  · let w : (Y.obj (op ⦋q⦌) ⊗ (Δ[q'] ⊗ L)).obj n := (y, (s, l))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (hf₁ p θ hpq) n) w

end Desc₂

/-! ### The fat homotopy extension property -/

section HEP

variable (Y) in
/-- The constant diagram at `Y`. -/
abbrev constF : Discrete PUnit.{1} ⥤ SimplicialObject SSet.{u} := (Functor.const _).obj Y

variable (Y) in
/-- **The column lifting property for the identity** is homotopy extension. -/
lemma colRel_id [KanComplex E] (p : ℕ) : ColRel (𝟙 (constF Y)) p E := by
  intro S L K b a HK h0 h1
  obtain ⟨Lh, hL0, hLK⟩ := KanLift.hep_mono ((Y.obj (op ⦋p⦌)) ◁ K.ι) b HK h0
  refine ⟨S, 𝟙 S, ι₁ ≫ Lh, Lh, ?_, ?_, ?_, ?_⟩
  · change (Y.obj (op ⦋p⦌) ◁ K.ι) ≫ ι₁ ≫ Lh = (𝟙 _ ▷ (K : SSet.{u})) ≫ a
    rw [← Category.assoc, ← ι₁_comp, Category.assoc, hLK, h1]
    rfl
  · change ι₀ ≫ Lh = (𝟙 _ ▷ L) ≫ b
    rw [hL0, MonoidalCategory.id_whiskerRight, Category.id_comp]
  · change ι₁ ≫ Lh = (𝟙 _ ▷ L) ≫ ι₁ ≫ Lh
    rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  · change ((Y.obj (op ⦋p⦌) ◁ K.ι) ▷ Δ[1]) ≫ Lh = ((𝟙 _ ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ HK
    rw [hLK, MonoidalCategory.id_whiskerRight, MonoidalCategory.id_whiskerRight, Category.id_comp]

/-- **The fat homotopy extension property** into an `N`-coskeletal Kan complex with a vertex. -/
theorem fatHEP {N : ℕ} [KanComplex E] [SimplicialObject.IsCoskeletal E N] (e₀ : E _⦋0⦌)
    {L : SSet.{u}} (K : L.Subcomplex) {b : FatFam Y L E} {a : FatFam Y (K : SSet.{u}) E}
    {HK : FatFam Y ((K : SSet.{u}) ⊗ Δ[1]) E} (hb : CompatAll b) (ha : CompatAll a)
    (hHK : CompatAll HK) (h0 : par ι₀ HK = par K.ι b) (h1 : par ι₁ HK = a) :
    ∃ (c : FatFam Y L E) (H : FatFam Y (L ⊗ Δ[1]) E), CompatAll c ∧ CompatAll H ∧
      par K.ι c = a ∧ par ι₀ H = b ∧ par ι₁ H = c ∧ par (K.ι ▷ Δ[1]) H = HK := by
  obtain ⟨S', h, c, H, hc, hH, e1, e2, e3, e4⟩ := fatRel (N := N) (α := 𝟙 (constF Y)) (S := ⟨PUnit.unit⟩)
    e₀ (fun p _ => colRel_id Y p) hb ha hHK h0 (by rw [NatTrans.id_app, pull_id]; exact h1)
  refine ⟨c, H, hc, hH, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact pull_id a
  · rw [e2]; exact pull_id b
  · rw [e3]; exact pull_id c
  · rw [e4]; exact pull_id HK

end HEP

/-! ### Thin gluing on `L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]` -/

section ThinD2

open StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen.Milnor

variable {D : SSet.{u}} {L : SSet.{u}} (K : L.Subcomplex) (b₀ b₁ : D ⊗ L ⟶ E)
  (k : D ⊗ ((K : SSet.{u}) ⊗ Δ[1]) ⟶ E)

open Classical in
/-- The value of the thin gluing. -/
def t2App (n : SimplexCategoryᵒᵖ) (x : (D ⊗ (K.unionProd ∂Δ[1] : SSet.{u})).obj n) : E.obj n :=
  if h : x.2.1.1 ∈ K.obj n then k.app n (x.1, (⟨x.2.1.1, h⟩, x.2.1.2))
  else if x.2.1.2 ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n then b₀.app n (x.1, x.2.1.1)
  else b₁.app n (x.1, x.2.1.1)

variable {K b₀ b₁ k}

open Classical in
/-- **The thin gluing.** -/
def thinD2 (h₀ : (D ◁ ι₀) ≫ k = (D ◁ K.ι) ≫ b₀) (h₁ : (D ◁ ι₁) ≫ k = (D ◁ K.ι) ≫ b₁) :
    D ⊗ (K.unionProd ∂Δ[1] : SSet.{u}) ⟶ E where
  app n := TypeCat.ofHom (t2App K b₀ b₁ k n)
  naturality n m φ := by
    ext ⟨y, ⟨⟨l, t⟩, hx⟩⟩
    change t2App K b₀ b₁ k m (D.map φ y, ⟨(L.map φ l, (Δ[1] : SSet.{u}).map φ t), _⟩) =
      E.map φ (t2App K b₀ b₁ k n (y, ⟨(l, t), hx⟩))
    unfold t2App
    dsimp only
    by_cases hl : l ∈ K.obj n
    · have hl' : L.map φ l ∈ K.obj m := K.map φ hl
      simp only [hl, hl', ↓reduceDIte]
      let z : (D ⊗ ((K : SSet.{u}) ⊗ Δ[1])).obj n := (y, (⟨l, hl⟩, t))
      exact NatTrans.naturality_apply k φ z
    · have hb := d2_bd hx hl
      simp only [hl, ↓reduceDIte]
      let z : (D ⊗ L).obj n := (y, l)
      by_cases h0 : t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj n
      · have h0' : (Δ[1] : SSet.{u}).map φ t ∈ (Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
          Λ[1, 0].map φ h0
        simp only [h0, h0', ↓reduceIte]
        by_cases hl' : L.map φ l ∈ K.obj m
        · simp only [hl', ↓reduceDIte]
          let k' : ((K : SSet.{u})).obj m := ⟨L.map φ l, hl'⟩
          have e : ((k', (Δ[1] : SSet.{u}).map φ t) : ((K : SSet.{u}) ⊗ Δ[1]).obj m) =
              ι₀.app m k' := eq_ι₀_of_mem_horn (X := (K : SSet.{u})) _ h0'
          let w : (D ⊗ (K : SSet.{u})).obj m := (D.map φ y, k')
          have h0q := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ m) w
          refine Eq.trans ?_ ((h0q.trans rfl).trans (NatTrans.naturality_apply b₀ φ z))
          change k.app m (w.1, (k', (Δ[1] : SSet.{u}).map φ t)) = k.app m (w.1, ι₀.app m k')
          rw [e]
        · simp only [hl', ↓reduceDIte, h0', ↓reduceIte]
          exact NatTrans.naturality_apply b₀ φ z
      · have h1 := mem_horn₁₁_of_boundary hb h0
        have h1' : (Δ[1] : SSet.{u}).map φ t ∈ (Λ[1, 1] : (Δ[1] : SSet.{u}).Subcomplex).obj m :=
          Λ[1, 1].map φ h1
        have h0' := not_mem_horn₁₀_of_mem_horn₁₁ h1'
        simp only [h0, h0', ↓reduceIte]
        by_cases hl' : L.map φ l ∈ K.obj m
        · simp only [hl', ↓reduceDIte]
          let k' : ((K : SSet.{u})).obj m := ⟨L.map φ l, hl'⟩
          have e : ((k', (Δ[1] : SSet.{u}).map φ t) : ((K : SSet.{u}) ⊗ Δ[1]).obj m) =
              ι₁.app m k' := eq_ι₁_of_mem_horn (X := (K : SSet.{u})) _ h1'
          let w : (D ⊗ (K : SSet.{u})).obj m := (D.map φ y, k')
          have h1q := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ m) w
          refine Eq.trans ?_ ((h1q.trans rfl).trans (NatTrans.naturality_apply b₁ φ z))
          change k.app m (w.1, (k', (Δ[1] : SSet.{u}).map φ t)) = k.app m (w.1, ι₁.app m k')
          rw [e]
        · simp only [hl', ↓reduceDIte]
          exact NatTrans.naturality_apply b₁ φ z

variable (h₀ : (D ◁ ι₀) ≫ k = (D ◁ K.ι) ≫ b₀) (h₁ : (D ◁ ι₁) ≫ k = (D ◁ K.ι) ≫ b₁)

include h₀ h₁ in
lemma e₀_thinD2 : (D ◁ e₀ K) ≫ thinD2 h₀ h₁ = b₀ := by
  ext n ⟨y, l⟩
  induction n using Opposite.rec with | op n => ?_
  change t2App K b₀ b₁ k _ (y, ⟨(l, (ι₀.app _ l).2), _⟩) = _
  unfold t2App
  split_ifs with hl h0
  · let w : (D ⊗ (K : SSet.{u})).obj _ := (y, ⟨l, hl⟩)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ _) w
  · rfl
  · exact absurd ((mem_horn₁₀ _).2 fun k => rfl) h0

include h₀ h₁ in
lemma e₁_thinD2 : (D ◁ e₁ K) ≫ thinD2 h₀ h₁ = b₁ := by
  ext n ⟨y, l⟩
  induction n using Opposite.rec with | op n => ?_
  change t2App K b₀ b₁ k _ (y, ⟨(l, (ι₁.app _ l).2), _⟩) = _
  unfold t2App
  split_ifs with hl h0
  · let w : (D ⊗ (K : SSet.{u})).obj _ := (y, ⟨l, hl⟩)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) w
  · exact absurd ((mem_horn₁₀ _).1 h0 0) (show ¬ ((1 : Fin 2) = 0) by decide)
  · rfl

include h₀ h₁ in
lemma ι₂_thinD2 : (D ◁ Subcomplex.unionProd.ι₂ K ∂Δ[1]) ≫ thinD2 h₀ h₁ = k := by
  ext n ⟨y, k', t⟩
  change t2App K b₀ b₁ k _ (y, ⟨(k'.1, t), _⟩) = _
  unfold t2App
  rw [dite_eq_left k'.2]
  rfl

end ThinD2

/-! ### Swapping the homotopy and boundary coordinates -/

section Swap

variable {L : SSet.{u}} (K : L.Subcomplex)

/-- `(L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (L ⊗ Δ[1]) ⊗ ∂Δ[1] ∪ (K ⊗ Δ[1]) ⊗ Δ[1]`, swapping the two
`Δ[1]` coordinates. -/
def sw : (K.unionProd ∂Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ ((cylK K).unionProd ∂Δ[1] : SSet.{u}) where
  app _ := TypeCat.ofHom fun x => ⟨((x.1.1.1, x.2), x.1.1.2),
    (Subcomplex.mem_unionProd_iff _ _ _).2 ((Subcomplex.mem_unionProd_iff _ _ _).1 x.1.2)⟩
  naturality _ _ _ := rfl

/-- `(K ⊗ Δ[1] as a subcomplex) ⊗ Δ[1] ⟶ K ⊗ Δ[1]`, forgetting the homotopy coordinate. -/
def kk' : (cylK K : SSet.{u}) ⊗ Δ[1] ⟶ (K : SSet.{u}) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x => (⟨x.1.1.1, x.1.2⟩, x.2)
  naturality _ _ _ := rfl

/-- Insertion of the homotopy coordinate `0`. -/
def kv₀ : (K : SSet.{u}) ⊗ Δ[1] ⟶ (cylK K : SSet.{u}) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x => (⟨ι₀.app _ x.1.1, x.1.2⟩, x.2)
  naturality _ _ _ := rfl

/-- Insertion of the homotopy coordinate `1`. -/
def kv₁ : (K : SSet.{u}) ⊗ Δ[1] ⟶ (cylK K : SSet.{u}) ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x => (⟨ι₁.app _ x.1.1, x.1.2⟩, x.2)
  naturality _ _ _ := rfl

lemma e₀_ι₀_sw : e₀ K ≫ ι₀ ≫ sw K = ι₀ ≫ e₀ (cylK K) := rfl
lemma e₁_ι₀_sw : e₁ K ≫ ι₀ ≫ sw K = ι₀ ≫ e₁ (cylK K) := rfl
lemma e₀_ι₁_sw : e₀ K ≫ ι₁ ≫ sw K = ι₁ ≫ e₀ (cylK K) := rfl
lemma e₁_ι₁_sw : e₁ K ≫ ι₁ ≫ sw K = ι₁ ≫ e₁ (cylK K) := rfl
lemma ι₂_ι₀_sw : Subcomplex.unionProd.ι₂ K ∂Δ[1] ≫ ι₀ ≫ sw K =
    kv₀ K ≫ Subcomplex.unionProd.ι₂ (cylK K) ∂Δ[1] := rfl
lemma ι₂_ι₁_sw : Subcomplex.unionProd.ι₂ K ∂Δ[1] ≫ ι₁ ≫ sw K =
    kv₁ K ≫ Subcomplex.unionProd.ι₂ (cylK K) ∂Δ[1] := rfl
lemma kv₀_kk' : kv₀ K ≫ kk' K = 𝟙 _ := rfl
lemma kv₁_kk' : kv₁ K ≫ kk' K = 𝟙 _ := rfl
lemma ι₀_kk' : ι₀ ≫ kk' K = kk K ≫ CartesianMonoidalCategory.fst _ _ ≫ ι₀ := rfl
lemma ι₁_kk' : ι₁ ≫ kk' K = kk K ≫ CartesianMonoidalCategory.fst _ _ ≫ ι₁ := rfl
lemma cyl_ι_fst : (cylK K).ι ≫ CartesianMonoidalCategory.fst L Δ[1] =
    kk K ≫ CartesianMonoidalCategory.fst _ _ ≫ K.ι := rfl

end Swap

end Fat

/-! ### Thin relative lifting for the simplicial-scheme comparison -/

namespace FatSimplicial

open Fat AlgebraicGeometry

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)] [IsSepClosed Ω] {N : ℕ}

@[reassoc] lemma assoc_ι₀ (D K : SSet.{u}) :
    (D ◁ (ι₀ : K ⟶ K ⊗ Δ[1])) ≫ (α_ D K Δ[1]).inv = ι₀ := rfl

@[reassoc] lemma assoc_ι₁ (D K : SSet.{u}) :
    (D ◁ (ι₁ : K ⟶ K ⊗ Δ[1])) ≫ (α_ D K Δ[1]).inv = ι₁ := rfl

/-- **Thin relative homotopy lifting for the diagonal comparison**, given the relative fat/thin
comparison: the analogue of `ColumnLift.relLift` for the diagonals of the bisimplicial types. -/
theorem thinRelSimp
    (hΩ₀ : ∀ p ≤ N, ∀ z : X.obj (op ⦋p⦌),
      Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
    (hT : ∀ p ≤ N, TruncCechRefine Ω (X.obj (op ⦋p⦌)) N)
    {E : SSet.{u}} [KanComplex E] [SimplicialObject.IsCoskeletal E N] (v₀ : E _⦋0⦌)
    (hR : ∀ S, FatThinRel ((PB Ω X).obj S) E ∧ FatThinRel ((QB Ω X).obj S) E)
    {L : SSet.{u}} (K : L.Subcomplex) {S : SimplicialRigidHypercover Ω X}
    (b : Fat.diag ((PB Ω X).obj S) ⊗ L ⟶ E) (a : Fat.diag ((QB Ω X).obj S) ⊗ (K : SSet.{u}) ⟶ E)
    (HK : (Fat.diag ((PB Ω X).obj S) ⊗ (K : SSet.{u})) ⊗ Δ[1] ⟶ E)
    (h0 : ι₀ ≫ HK = (Fat.diag ((PB Ω X).obj S) ◁ K.ι) ≫ b)
    (h1 : ι₁ ≫ HK = (diagMap ((αB Ω X).app S) ▷ (K : SSet.{u})) ≫ a) :
    ∃ (S' : SimplicialRigidHypercover Ω X) (h : S' ⟶ S)
      (c : Fat.diag ((QB Ω X).obj S') ⊗ L ⟶ E)
      (H : (Fat.diag ((PB Ω X).obj S') ⊗ L) ⊗ Δ[1] ⟶ E),
      (Fat.diag ((QB Ω X).obj S') ◁ K.ι) ≫ c = (diagMap ((QB Ω X).map h) ▷ (K : SSet.{u})) ≫ a ∧
      ι₀ ≫ H = (diagMap ((PB Ω X).map h) ▷ L) ≫ b ∧
      ι₁ ≫ H = (diagMap ((αB Ω X).app S') ▷ L) ≫ c ∧
      ((Fat.diag ((PB Ω X).obj S') ◁ K.ι) ▷ Δ[1]) ≫ H =
        ((diagMap ((PB Ω X).map h) ▷ (K : SSet.{u})) ▷ Δ[1]) ≫ HK := by
  -- the fat data
  let bF := thinFam _ b
  let aF := thinFam _ a
  let HKF := thinFam _ ((α_ _ _ _).inv ≫ HK)
  have h0F : par ι₀ HKF = par K.ι bF := by
    simp only [HKF, bF, par_thinFam]
    rw [← Category.assoc, assoc_ι₀, h0]
  have h1F : par ι₁ HKF = pull ((αB Ω X).app S) aF := by
    simp only [HKF, aF, par_thinFam, pull_thinFam]
    rw [← Category.assoc, assoc_ι₁, h1]
  obtain ⟨S', h, cF, HF, hcF, hHF, eK, e0, e1, e4⟩ := fatRelSimp hΩ₀ hT v₀ K
    (compatAll_thinFam (Y := (PB Ω X).obj S) b) (compatAll_thinFam (Y := (QB Ω X).obj S) a)
    (compatAll_thinFam (Y := (PB Ω X).obj S) _) h0F h1F
  -- the Čech side: a thin `c`
  let gK := (diagMap ((QB Ω X).map h) ▷ (K : SSet.{u})) ≫ a
  have hgK : par K.ι cF = thinFam _ gK := by rw [eK, pull_thinFam]
  obtain ⟨c, G, hcK, hG, hG0, hG1, hGK⟩ := (hR S').2 L K cF hcF gK hgK
  -- the boundary data on `L ⊗ ∂Δ[1] ∪ K ⊗ Δ[1]` over `PB S'`
  let αS' := (αB Ω X).app S'
  let f₀ : FatFam ((PB Ω X).obj S') L E := pull ((PB Ω X).map h) bF
  let f₁ : FatFam ((PB Ω X).obj S') L E := pull αS' (thinFam _ c)
  let hKf : FatFam ((PB Ω X).obj S') ((K : SSet.{u}) ⊗ Δ[1]) E := pull ((PB Ω X).map h) HKF
  have hf₀ : CompatAll f₀ := (compatAll_thinFam b).pull _
  have hf₁ : CompatAll f₁ := (compatAll_thinFam c).pull _
  have hhKf : CompatAll hKf := (compatAll_thinFam _).pull _
  have h₀' : par ι₀ hKf = par K.ι f₀ := by
    simp only [hKf, f₀]
    rw [← pull_par, h0F, pull_par]
  have hpc : pull αS' (pull ((QB Ω X).map h) aF) = pull αS' (thinFam _ gK) := by
    rw [pull_thinFam]
  have h₁' : par ι₁ hKf = par K.ι f₁ := by
    simp only [hKf, f₁]
    rw [← pull_par, h1F, ← pull_comp, (αB Ω X).naturality, pull_comp, hpc, ← pull_par,
      par_thinFam, hcK]
  let a' := fatDesc₂ h₀' h₁'
  have ha' : CompatAll a' := compatAll_fatDesc₂ h₀' h₁' hf₀ hf₁ hhKf
  -- the homotopy data
  let g₀ : FatFam ((PB Ω X).obj S') (L ⊗ Δ[1]) E := par (CartesianMonoidalCategory.fst L Δ[1]) f₀
  let g₁ : FatFam ((PB Ω X).obj S') (L ⊗ Δ[1]) E := pull αS' G
  let gK' : FatFam ((PB Ω X).obj S') ((cylK K : SSet.{u}) ⊗ Δ[1]) E := par (kk' K) hKf
  have h₀'' : par ι₀ gK' = par (cylK K).ι g₀ := by
    show par ι₀ (par (kk' K) hKf) = par (cylK K).ι (par (CartesianMonoidalCategory.fst L Δ[1]) f₀)
    rw [← par_comp, ← par_comp,
      show ι₀ ≫ kk' K = (kk K ≫ CartesianMonoidalCategory.fst _ _) ≫ ι₀ from rfl, par_comp, h₀',
      ← par_comp]
    rfl
  have hR1 : par (K.ι ▷ Δ[1]) (pull αS' G) =
      pull αS' (thinFam _ ((Fat.diag _ ◁ CartesianMonoidalCategory.fst _ _) ≫ gK)) := by
    rw [← pull_par, hGK]
  have hL1 : par (CartesianMonoidalCategory.fst (K : SSet.{u}) Δ[1]) (par K.ι (thinFam _ c)) =
      thinFam _ ((Fat.diag _ ◁ CartesianMonoidalCategory.fst _ _) ≫ gK) := by
    rw [par_thinFam, par_thinFam, ← hcK]
  have h₁'' : par ι₁ gK' = par (cylK K).ι g₁ := by
    show par ι₁ (par (kk' K) hKf) = par (cylK K).ι (pull αS' G)
    rw [← par_comp, show ι₁ ≫ kk' K = (kk K ≫ CartesianMonoidalCategory.fst _ _) ≫ ι₁ from rfl,
      par_comp, h₁', show (cylK K).ι = kk K ≫ (K.ι ▷ Δ[1]) from rfl, par_comp (kk K) (K.ι ▷ Δ[1]),
      hR1, par_comp]
    show par (kk K) (par (CartesianMonoidalCategory.fst _ _) (par K.ι (pull αS' (thinFam _ c)))) = _
    rw [← pull_par, ← pull_par, hL1]
  let D := fatDesc₂ h₀'' h₁''
  have hD : CompatAll D := compatAll_fatDesc₂ h₀'' h₁'' (hf₀.par _) (hG.pull _) (hhKf.par _)
  let HK' : FatFam ((PB Ω X).obj S') ((K.unionProd ∂Δ[1] : SSet.{u}) ⊗ Δ[1]) E := par (sw K) D
  have pD0 : par (e₀ (cylK K)) D = g₀ := par_e₀_fatDesc₂ h₀'' h₁''
  have pD1 : par (e₁ (cylK K)) D = g₁ := par_e₁_fatDesc₂ h₀'' h₁''
  have pD2 : par (Subcomplex.unionProd.ι₂ (cylK K) ∂Δ[1]) D = gK' := par_ι₂_fatDesc₂ h₀'' h₁''
  have g₀0 : par ι₀ g₀ = f₀ := by
    show par ι₀ (par (CartesianMonoidalCategory.fst L Δ[1]) f₀) = f₀
    rw [← par_comp, ι₀_fst, par_id]
  have g₀1 : par ι₁ g₀ = f₀ := by
    show par ι₁ (par (CartesianMonoidalCategory.fst L Δ[1]) f₀) = f₀
    rw [← par_comp, ι₁_fst, par_id]
  have gK'0 : par (kv₀ K) gK' = hKf := by
    show par (kv₀ K) (par (kk' K) hKf) = hKf
    rw [← par_comp, kv₀_kk', par_id]
  have gK'1 : par (kv₁ K) gK' = hKf := by
    show par (kv₁ K) (par (kk' K) hKf) = hKf
    rw [← par_comp, kv₁_kk', par_id]
  have c1 : par ι₀ HK' = par (K.unionProd ∂Δ[1]).ι HF := by
    refine fat_ext_union ?_ ?_ ?_
    · show par (e₀ K) (par ι₀ (par (sw K) D)) = _
      rw [← par_comp, ← par_comp, show (e₀ K ≫ ι₀) ≫ sw K = ι₀ ≫ e₀ (cylK K) from rfl, par_comp,
        pD0, g₀0, ← par_comp, e₀_ι, e0]
    · show par (e₁ K) (par ι₀ (par (sw K) D)) = _
      rw [← par_comp, ← par_comp, show (e₁ K ≫ ι₀) ≫ sw K = ι₀ ≫ e₁ (cylK K) from rfl, par_comp,
        pD1, ← par_comp, e₁_ι, e1]
      show par ι₀ (pull αS' G) = _
      rw [← pull_par, hG0]
    · show par (Subcomplex.unionProd.ι₂ K ∂Δ[1]) (par ι₀ (par (sw K) D)) = _
      rw [← par_comp, ← par_comp, show (Subcomplex.unionProd.ι₂ K ∂Δ[1] ≫ ι₀) ≫ sw K =
          kv₀ K ≫ Subcomplex.unionProd.ι₂ (cylK K) ∂Δ[1] from rfl, par_comp, pD2, gK'0,
        ← par_comp, Subcomplex.unionProd.ι₂_ι, e4]
  have c2 : par ι₁ HK' = a' := by
    refine fat_ext_union ?_ ?_ ?_
    · show par (e₀ K) (par ι₁ (par (sw K) D)) = _
      rw [← par_comp, ← par_comp, show (e₀ K ≫ ι₁) ≫ sw K = ι₁ ≫ e₀ (cylK K) from rfl, par_comp,
        pD0, g₀1, par_e₀_fatDesc₂]
    · show par (e₁ K) (par ι₁ (par (sw K) D)) = _
      rw [← par_comp, ← par_comp, show (e₁ K ≫ ι₁) ≫ sw K = ι₁ ≫ e₁ (cylK K) from rfl, par_comp,
        pD1, par_e₁_fatDesc₂]
      show par ι₁ (pull αS' G) = _
      rw [← pull_par, hG1]
    · show par (Subcomplex.unionProd.ι₂ K ∂Δ[1]) (par ι₁ (par (sw K) D)) = _
      rw [← par_comp, ← par_comp, show (Subcomplex.unionProd.ι₂ K ∂Δ[1] ≫ ι₁) ≫ sw K =
          kv₁ K ≫ Subcomplex.unionProd.ι₂ (cylK K) ∂Δ[1] from rfl, par_comp, pD2, gK'1,
        par_ι₂_fatDesc₂]
  obtain ⟨c'', -, hc'', -, hc''K, -, -, -⟩ := fatHEP (N := N) v₀ (K.unionProd ∂Δ[1]) hHF ha' (hD.par _)
    c1 c2
  -- the thin boundary data
  let DP' := Fat.diag ((PB Ω X).obj S')
  let b₀ : DP' ⊗ L ⟶ E := (diagMap ((PB Ω X).map h) ▷ L) ≫ b
  let b₁ : DP' ⊗ L ⟶ E := (diagMap αS' ▷ L) ≫ c
  let kt : DP' ⊗ ((K : SSet.{u}) ⊗ Δ[1]) ⟶ E :=
    (diagMap ((PB Ω X).map h) ▷ ((K : SSet.{u}) ⊗ Δ[1])) ≫ (α_ _ _ _).inv ≫ HK
  have ht₀ : (DP' ◁ ι₀) ≫ kt = (DP' ◁ K.ι) ≫ b₀ := by
    simp only [kt, b₀]
    rw [whisker_exchange_assoc, assoc_ι₀_assoc, h0, ← whisker_exchange_assoc]
  have hn := diag_naturality (Ω := Ω) (X := X) h
  have ht₁ : (DP' ◁ ι₁) ≫ kt = (DP' ◁ K.ι) ≫ b₁ := by
    simp only [kt, b₁]
    rw [whisker_exchange_assoc, assoc_ι₁_assoc, h1, ← comp_whiskerRight_assoc, hn,
      comp_whiskerRight_assoc, whisker_exchange_assoc, hcK]
  let g' := thinD2 ht₀ ht₁
  have hg' : par (K.unionProd ∂Δ[1]).ι c'' = thinFam _ g' := by
    rw [hc''K]
    refine fat_ext_union ?_ ?_ ?_
    · rw [par_e₀_fatDesc₂, par_thinFam, e₀_thinD2]
      simp only [f₀, bF, b₀]
      rw [pull_thinFam]
    · rw [par_e₁_fatDesc₂, par_thinFam, e₁_thinD2]
      simp only [f₁, b₁]
      rw [pull_thinFam]
    · rw [par_ι₂_fatDesc₂, par_thinFam, ι₂_thinD2]
      simp only [hKf, HKF, kt]
      rw [pull_thinFam]
  obtain ⟨g'', -, hg''K, -, -, -, -⟩ := (hR S').1 (L ⊗ Δ[1]) (K.unionProd ∂Δ[1]) c'' hc'' g' hg'
  refine ⟨S', h, c, (α_ _ _ _).hom ≫ g'', hcK, ?_, ?_, ?_⟩
  · have e : (ι₀ : DP' ⊗ L ⟶ _) ≫ (α_ DP' L Δ[1]).hom =
        DP' ◁ (Fat.e₀ K ≫ (K.unionProd ∂Δ[1]).ι) := rfl
    rw [← Category.assoc, e, MonoidalCategory.whiskerLeft_comp_assoc, hg''K, e₀_thinD2]
  · have e : (ι₁ : DP' ⊗ L ⟶ _) ≫ (α_ DP' L Δ[1]).hom =
        DP' ◁ (Fat.e₁ K ≫ (K.unionProd ∂Δ[1]).ι) := rfl
    rw [← Category.assoc, e, MonoidalCategory.whiskerLeft_comp_assoc, hg''K, e₁_thinD2]
  · have e : ((DP' ◁ K.ι) ▷ Δ[1]) ≫ (α_ DP' L Δ[1]).hom =
        (α_ DP' (K : SSet.{u}) Δ[1]).hom ≫
          (DP' ◁ (Subcomplex.unionProd.ι₂ K ∂Δ[1] ≫ (K.unionProd ∂Δ[1]).ι)) := rfl
    rw [← Category.assoc, e, Category.assoc, MonoidalCategory.whiskerLeft_comp_assoc, hg''K,
      ι₂_thinD2]
    simp only [kt]
    rw [← Category.assoc, ← Category.assoc]
    rfl

end FatSimplicial

end StableAdams.EtaleHomotopyType
