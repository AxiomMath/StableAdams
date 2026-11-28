module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Representing objects: induced maps and pullbacks; maps out of `A ⊗ ∂Δ[1]`

* `repMap α r s`: the morphism `Y ⟶ Z` induced by a natural transformation `α : F ⟶ G` of
  presheaves represented by `Y` and `Z`, with `repMap_homEquiv`, `repMap_comp`, `repMap_id`.
* `pbFun α β` and `pbRep`: the fibre product of presheaves `F₁ ×_{F₃} F₂` is represented by the
  pullback of the induced morphisms.
* `bdPair u₀ u₁ : A ⊗ ∂Δ[1] ⟶ S`: the map that is `u₀` over the vertex `0` and `u₁` over the vertex
  `1` (every simplex of `∂Δ[1]` is constant), and `whisker_bd`: the restriction of
  `h : A ⊗ Δ[1] ⟶ S` to `A ⊗ ∂Δ[1]` is `bdPair (ι₀ ≫ h) (ι₁ ≫ h)`.
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory

namespace StableAdams.EtaleHomotopyType

section Rep

variable {D : Type u} [Category.{v} D]

/-- The morphism induced by a natural transformation of represented presheaves. -/
def repMap {F G : Dᵒᵖ ⥤ Type v} (α : F ⟶ G) {Y Z : D} (r : F.RepresentableBy Y)
    (s : G.RepresentableBy Z) : Y ⟶ Z :=
  s.homEquiv.symm (α.app _ (r.homEquiv (𝟙 Y)))

lemma repMap_homEquiv {F G : Dᵒᵖ ⥤ Type v} (α : F ⟶ G) {Y Z : D} (r : F.RepresentableBy Y)
    (s : G.RepresentableBy Z) {X : D} (u : X ⟶ Y) :
    s.homEquiv (u ≫ repMap α r s) = α.app _ (r.homEquiv u) := by
  rw [s.homEquiv_comp, repMap, Equiv.apply_symm_apply, ← NatTrans.naturality_apply,
    ← r.homEquiv_comp, Category.comp_id]

lemma repMap_comp {F G H : Dᵒᵖ ⥤ Type v} (α : F ⟶ G) (β : G ⟶ H) {Y Z T : D}
    (r : F.RepresentableBy Y) (s : G.RepresentableBy Z) (t : H.RepresentableBy T) :
    repMap α r s ≫ repMap β s t = repMap (α ≫ β) r t := by
  apply t.homEquiv.injective
  rw [repMap_homEquiv]
  simp [repMap]

lemma repMap_id {F : Dᵒᵖ ⥤ Type v} {Y : D} (r : F.RepresentableBy Y) :
    repMap (𝟙 F) r r = 𝟙 Y := by
  apply r.homEquiv.injective
  simp [repMap]

variable {F₁ F₂ F₃ : Dᵒᵖ ⥤ Type v} (α : F₁ ⟶ F₃) (β : F₂ ⟶ F₃)

/-- The fibre product `F₁ ×_{F₃} F₂` of presheaves. -/
def pbFun : Dᵒᵖ ⥤ Type v where
  obj X := {p : F₁.obj X × F₂.obj X // α.app X p.1 = β.app X p.2}
  map u := TypeCat.ofHom fun p => ⟨(F₁.map u p.1.1, F₂.map u p.1.2), by
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply, p.2]⟩
  map_id X := by
    ext p
    · simp
    · simp
  map_comp u u' := by
    ext p
    · simp
    · simp

@[simp]
lemma pbFun_map_coe {X X' : Dᵒᵖ} (u : X ⟶ X') (p : (pbFun α β).obj X) :
    ((pbFun α β).map u p).1 = (F₁.map u p.1.1, F₂.map u p.1.2) := rfl

variable {Y₁ Y₂ Y₃ : D} (r₁ : F₁.RepresentableBy Y₁) (r₂ : F₂.RepresentableBy Y₂)
  (r₃ : F₃.RepresentableBy Y₃) [HasPullback (repMap α r₁ r₃) (repMap β r₂ r₃)]

/-- **The fibre product of represented presheaves is represented by the pullback.** -/
def pbRep : (pbFun α β).RepresentableBy (pullback (repMap α r₁ r₃) (repMap β r₂ r₃)) where
  homEquiv {X} :=
    { toFun := fun u => ⟨(r₁.homEquiv (u ≫ pullback.fst _ _), r₂.homEquiv (u ≫ pullback.snd _ _)),
        by rw [← repMap_homEquiv, ← repMap_homEquiv, Category.assoc, Category.assoc,
          pullback.condition]⟩
      invFun := fun p => pullback.lift (r₁.homEquiv.symm p.1.1) (r₂.homEquiv.symm p.1.2) (by
        apply r₃.homEquiv.injective
        rw [repMap_homEquiv, repMap_homEquiv, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact p.2)
      left_inv := fun u => by
        apply pullback.hom_ext
        · rw [pullback.lift_fst, Equiv.symm_apply_apply]
        · rw [pullback.lift_snd, Equiv.symm_apply_apply]
      right_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · change r₁.homEquiv (pullback.lift _ _ _ ≫ pullback.fst _ _) = p.1.1
          rw [pullback.lift_fst, Equiv.apply_symm_apply]
        · change r₂.homEquiv (pullback.lift _ _ _ ≫ pullback.snd _ _) = p.1.2
          rw [pullback.lift_snd, Equiv.apply_symm_apply] }
  homEquiv_comp {X X'} u u' := by
    apply Subtype.ext
    apply Prod.ext
    · change r₁.homEquiv ((u ≫ u') ≫ pullback.fst _ _) = F₁.map u.op (r₁.homEquiv (u' ≫ pullback.fst _ _))
      rw [Category.assoc, r₁.homEquiv_comp]
    · change r₂.homEquiv ((u ≫ u') ≫ pullback.snd _ _) = F₂.map u.op (r₂.homEquiv (u' ≫ pullback.snd _ _))
      rw [Category.assoc, r₂.homEquiv_comp]

@[simp]
lemma pbRep_homEquiv_fst {X : D} (u : X ⟶ pullback (repMap α r₁ r₃) (repMap β r₂ r₃)) :
    ((pbRep α β r₁ r₂ r₃).homEquiv u).1.1 = r₁.homEquiv (u ≫ pullback.fst _ _) := rfl

@[simp]
lemma pbRep_homEquiv_snd {X : D} (u : X ⟶ pullback (repMap α r₁ r₃) (repMap β r₂ r₃)) :
    ((pbRep α β r₁ r₂ r₃).homEquiv u).1.2 = r₂.homEquiv (u ≫ pullback.snd _ _) := rfl

end Rep

/-! ### Maps out of `A ⊗ ∂Δ[1]` -/

namespace SSetBd

/-- Every simplex of `∂Δ[1]` is constant: its value at the first vertex. -/
def val {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m) : Fin 2 :=
  (SSet.stdSimplex.asOrderHom t.1) ⟨0, Nat.succ_pos _⟩

lemma apply_eq_val {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m)
    (j : Fin (m.unop.len + 1)) : SSet.stdSimplex.asOrderHom t.1 j = val t := by
  by_contra hne
  apply t.2
  have hle := (SSet.stdSimplex.asOrderHom t.1).monotone
    (show (⟨0, Nat.succ_pos _⟩ : Fin (m.unop.len + 1)) ≤ j from Fin.zero_le j)
  have key : ∀ a b : Fin 2, a ≤ b → b ≠ a → a = 0 ∧ b = 1 := by decide
  obtain ⟨ha, hb⟩ := key _ _ hle hne
  intro k
  rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · exact ⟨⟨0, Nat.succ_pos _⟩, ha⟩
  · exact ⟨j, hb⟩

lemma val_map {m m' : SimplexCategoryᵒᵖ} (θ : m ⟶ m') (t : (∂Δ[1] : SSet.{u}).obj m) :
    val ((∂Δ[1] : SSet.{u}).map θ t) = val t := by
  have h : SSet.stdSimplex.asOrderHom ((∂Δ[1] : SSet.{u}).map θ t).1 ⟨0, Nat.succ_pos _⟩ =
      SSet.stdSimplex.asOrderHom t.1 (θ.unop.toOrderHom ⟨0, Nat.succ_pos _⟩) := rfl
  unfold val
  rw [h]
  exact apply_eq_val t _

end SSetBd

namespace SSetBd

variable {A S : SSet.{u}}

/-- The map `A ⊗ ∂Δ[1] ⟶ S` which is `u₀` over the vertex `0` and `u₁` over the vertex `1`. -/
def bdPair (u₀ u₁ : A ⟶ S) : A ⊗ (∂Δ[1] : SSet.{u}) ⟶ S where
  app m := TypeCat.ofHom fun p => if val p.2 = 0 then u₀.app m p.1 else u₁.app m p.1
  naturality m m' θ := by
    ext p
    change (if val ((∂Δ[1] : SSet.{u}).map θ p.2) = 0 then u₀.app m' (A.map θ p.1)
      else u₁.app m' (A.map θ p.1)) = S.map θ (if val p.2 = 0 then u₀.app m p.1 else u₁.app m p.1)
    rw [val_map]
    split_ifs <;> simp [NatTrans.naturality_apply]

lemma bdPair_app (u₀ u₁ : A ⟶ S) {m : SimplexCategoryᵒᵖ} (a : A.obj m)
    (t : (∂Δ[1] : SSet.{u}).obj m) :
    (bdPair u₀ u₁).app m (a, t) = if val t = 0 then u₀.app m a else u₁.app m a := rfl

/-- A simplex of `Δ[1]` that is constant with value `ε`. -/
lemma eq_ι_snd {m : SimplexCategoryᵒᵖ} (t : (∂Δ[1] : SSet.{u}).obj m) (a : A.obj m) :
    t.1 = (if val t = 0 then (SSet.ι₀.app m a).2 else (SSet.ι₁.app m a).2) := by
  apply SSet.stdSimplex.objEquiv.injective
  ext j : 3
  change SSet.stdSimplex.asOrderHom t.1 j = _
  rw [apply_eq_val]
  split_ifs with hv
  · rw [hv]
    rfl
  · have : val t = 1 := by
      have := (val t).isLt
      omega
    rw [this]
    rfl

/-- **Restriction of a prism to `A ⊗ ∂Δ[1]`** is determined by its two ends. -/
lemma whisker_bd (h : A ⊗ Δ[1] ⟶ S) :
    (A ◁ (SSet.boundary.{u} 1).ι) ≫ h = bdPair (SSet.ι₀ ≫ h) (SSet.ι₁ ≫ h) := by
  ext m ⟨a, t⟩
  change h.app m (a, t.1) = if val t = 0 then h.app m (SSet.ι₀.app m a)
    else h.app m (SSet.ι₁.app m a)
  have e := eq_ι_snd t a
  split_ifs with hv
  · simp only [hv, ↓reduceIte] at e
    rw [e]
    rfl
  · simp only [hv, ↓reduceIte] at e
    rw [e]
    rfl

lemma bdPair_comp (u₀ u₁ : A ⟶ S) {S' : SSet.{u}} (q : S ⟶ S') :
    bdPair u₀ u₁ ≫ q = bdPair (u₀ ≫ q) (u₁ ≫ q) := by
  ext m ⟨a, t⟩
  change q.app m (if val t = 0 then u₀.app m a else u₁.app m a) =
    if val t = 0 then q.app m (u₀.app m a) else q.app m (u₁.app m a)
  split_ifs <;> rfl

lemma whiskerRight_bdPair {A' : SSet.{u}} (p : A' ⟶ A) (u₀ u₁ : A ⟶ S) :
    (p ▷ (∂Δ[1] : SSet.{u})) ≫ bdPair u₀ u₁ = bdPair (p ≫ u₀) (p ≫ u₁) := by
  ext m ⟨a, t⟩
  rfl

end SSetBd

end StableAdams.EtaleHomotopyType
