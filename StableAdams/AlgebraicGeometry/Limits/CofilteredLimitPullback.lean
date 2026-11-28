module

public import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Fibre products of cofiltered limits

For cofiltered diagrams `D₁`, `D₂` over `Y` with limit cones `c₁`, `c₂`, the fibre product
`c₁.pt ×_Y c₂.pt` is the limit over `I₁ × I₂` of the fibre products `D₁ i ×_Y D₂ j`
(`PbLimit.isLimit`), in any category with pullbacks.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.EtaleHomotopyType

namespace PbLimit

variable {C : Type*} [Category C] [HasPullbacks C] {I₁ I₂ : Type*} [Category I₁] [Category I₂]
  {Y : C} {D₁ : I₁ ⥤ C} {D₂ : I₂ ⥤ C} (τ₁ : D₁ ⟶ (Functor.const I₁).obj Y)
  (τ₂ : D₂ ⟶ (Functor.const I₂).obj Y)

/-- The transition maps of the fibre-product diagram. -/
def dmap {p q : I₁ × I₂} (f : p ⟶ q) :
    pullback (τ₁.app p.1) (τ₂.app p.2) ⟶ pullback (τ₁.app q.1) (τ₂.app q.2) :=
  pullback.lift (pullback.fst _ _ ≫ D₁.map f.1) (pullback.snd _ _ ≫ D₂.map f.2) (by
    rw [Category.assoc, Category.assoc, τ₁.naturality, τ₂.naturality]
    exact pullback.condition_assoc (f := τ₁.app p.1) (g := τ₂.app p.2) (𝟙 Y))

/-- The diagram of fibre products `D₁ i ×_Y D₂ j`. -/
def diagram : I₁ × I₂ ⥤ C where
  obj p := pullback (τ₁.app p.1) (τ₂.app p.2)
  map f := dmap τ₁ τ₂ f
  map_id p := by apply pullback.hom_ext <;> simp [dmap]
  map_comp f g := by
    apply pullback.hom_ext
    · change dmap τ₁ τ₂ (f ≫ g) ≫ _ = (dmap τ₁ τ₂ f ≫ dmap τ₁ τ₂ g) ≫ _
      rw [Category.assoc]
      erw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc]
      simp
    · change dmap τ₁ τ₂ (f ≫ g) ≫ _ = (dmap τ₁ τ₂ f ≫ dmap τ₁ τ₂ g) ≫ _
      rw [Category.assoc]
      erw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]
      simp

/-- The first projection out of a term of the diagram. -/
def pr₁ (p : I₁ × I₂) : (diagram τ₁ τ₂).obj p ⟶ D₁.obj p.1 := pullback.fst _ _

/-- The second projection out of a term of the diagram. -/
def pr₂ (p : I₁ × I₂) : (diagram τ₁ τ₂).obj p ⟶ D₂.obj p.2 := pullback.snd _ _

lemma hom_ext' {Z : C} {p : I₁ × I₂} {a b : Z ⟶ (diagram τ₁ τ₂).obj p}
    (h₁ : a ≫ pr₁ τ₁ τ₂ p = b ≫ pr₁ τ₁ τ₂ p) (h₂ : a ≫ pr₂ τ₁ τ₂ p = b ≫ pr₂ τ₁ τ₂ p) : a = b :=
  pullback.hom_ext h₁ h₂

@[reassoc (attr := simp)]
lemma map_pr₁ {p q : I₁ × I₂} (f : p ⟶ q) :
    (diagram τ₁ τ₂).map f ≫ pr₁ τ₁ τ₂ q = pr₁ τ₁ τ₂ p ≫ D₁.map f.1 := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma map_pr₂ {p q : I₁ × I₂} (f : p ⟶ q) :
    (diagram τ₁ τ₂).map f ≫ pr₂ τ₁ τ₂ q = pr₂ τ₁ τ₂ p ≫ D₂.map f.2 := pullback.lift_snd _ _ _

variable {c₁ : Cone D₁} {c₂ : Cone D₂} {y₁ : c₁.pt ⟶ Y} {y₂ : c₂.pt ⟶ Y}
  (hy₁ : ∀ i, c₁.π.app i ≫ τ₁.app i = y₁) (hy₂ : ∀ j, c₂.π.app j ≫ τ₂.app j = y₂)

include hy₁ hy₂ in
/-- The legs of the fibre-product cone. -/
def leg (p : I₁ × I₂) : pullback y₁ y₂ ⟶ (diagram τ₁ τ₂).obj p :=
  pullback.lift (pullback.fst _ _ ≫ c₁.π.app p.1) (pullback.snd _ _ ≫ c₂.π.app p.2)
    (by rw [Category.assoc, Category.assoc, hy₁, hy₂]; exact pullback.condition)

@[reassoc (attr := simp)]
lemma leg_pr₁ (p : I₁ × I₂) :
    leg τ₁ τ₂ hy₁ hy₂ p ≫ pr₁ τ₁ τ₂ p = pullback.fst _ _ ≫ c₁.π.app p.1 :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma leg_pr₂ (p : I₁ × I₂) :
    leg τ₁ τ₂ hy₁ hy₂ p ≫ pr₂ τ₁ τ₂ p = pullback.snd _ _ ≫ c₂.π.app p.2 :=
  pullback.lift_snd _ _ _

/-- The fibre-product cone. -/
def cone : Cone (diagram τ₁ τ₂) where
  pt := pullback y₁ y₂
  π :=
    { app p := leg τ₁ τ₂ hy₁ hy₂ p
      naturality p q f := by
        refine hom_ext' τ₁ τ₂ ?_ ?_ <;>
          simp only [Functor.const_obj_map, Category.assoc, map_pr₁, map_pr₂,
            leg_pr₁, leg_pr₂, leg_pr₁_assoc, leg_pr₂_assoc, Cone.w] <;>
          exact Category.id_comp _ }

@[simp] lemma cone_π_app (p : I₁ × I₂) : (cone τ₁ τ₂ hy₁ hy₂).π.app p = leg τ₁ τ₂ hy₁ hy₂ p := rfl

lemma pr₁_indep [IsCofiltered I₂] (s : Cone (diagram τ₁ τ₂)) (i : I₁) (j j' : I₂) :
    s.π.app (i, j) ≫ pr₁ τ₁ τ₂ (i, j) = s.π.app (i, j') ≫ pr₁ τ₁ τ₂ (i, j') := by
  obtain ⟨k, g, g', -⟩ := IsCofilteredOrEmpty.cone_objs j j'
  rw [← s.w ((𝟙 i, g) : (i, k) ⟶ (i, j)), ← s.w ((𝟙 i, g') : (i, k) ⟶ (i, j')),
    Category.assoc, Category.assoc, map_pr₁, map_pr₁]

lemma pr₂_indep [IsCofiltered I₁] (s : Cone (diagram τ₁ τ₂)) (i i' : I₁) (j : I₂) :
    s.π.app (i, j) ≫ pr₂ τ₁ τ₂ (i, j) = s.π.app (i', j) ≫ pr₂ τ₁ τ₂ (i', j) := by
  obtain ⟨k, g, g', -⟩ := IsCofilteredOrEmpty.cone_objs i i'
  rw [← s.w ((g, 𝟙 j) : (k, j) ⟶ (i, j)), ← s.w ((g', 𝟙 j) : (k, j) ⟶ (i', j)),
    Category.assoc, Category.assoc, map_pr₂, map_pr₂]

variable [IsCofiltered I₁] [IsCofiltered I₂]

/-- The first projection of a cone over the fibre-product diagram. -/
def cone₁ (s : Cone (diagram τ₁ τ₂)) : Cone D₁ where
  pt := s.pt
  π :=
    { app i := s.π.app (i, IsCofiltered.nonempty.some) ≫ pr₁ τ₁ τ₂ _
      naturality i i' f := by
        rw [← s.w ((f, 𝟙 _) : (i, IsCofiltered.nonempty.some) ⟶ (i', _)), Category.assoc,
          map_pr₁]
        simp }

/-- The second projection of a cone over the fibre-product diagram. -/
def cone₂ (s : Cone (diagram τ₁ τ₂)) : Cone D₂ where
  pt := s.pt
  π :=
    { app j := s.π.app (IsCofiltered.nonempty.some, j) ≫ pr₂ τ₁ τ₂ _
      naturality j j' f := by
        rw [← s.w ((𝟙 _, f) : (IsCofiltered.nonempty.some, j) ⟶ (_, j')), Category.assoc,
          map_pr₂]
        simp }

omit [IsCofiltered I₁] in
lemma cone₁_π_app (s : Cone (diagram τ₁ τ₂)) (i : I₁) :
    (cone₁ τ₁ τ₂ s).π.app i = s.π.app (i, IsCofiltered.nonempty.some) ≫ pr₁ τ₁ τ₂ _ := rfl

omit [IsCofiltered I₂] in
lemma cone₂_π_app (s : Cone (diagram τ₁ τ₂)) (j : I₂) :
    (cone₂ τ₁ τ₂ s).π.app j = s.π.app (IsCofiltered.nonempty.some, j) ≫ pr₂ τ₁ τ₂ _ := rfl

variable {τ₁ τ₂}

variable (hc₁ : IsLimit c₁) (hc₂ : IsLimit c₂)

/-- The induced map to `c₁.pt`. -/
def lift₁ (s : Cone (diagram τ₁ τ₂)) : s.pt ⟶ c₁.pt := hc₁.lift (cone₁ τ₁ τ₂ s)

/-- The induced map to `c₂.pt`. -/
def lift₂ (s : Cone (diagram τ₁ τ₂)) : s.pt ⟶ c₂.pt := hc₂.lift (cone₂ τ₁ τ₂ s)

omit [IsCofiltered I₁] in
lemma lift₁_fac (s : Cone (diagram τ₁ τ₂)) (i : I₁) :
    lift₁ hc₁ s ≫ c₁.π.app i = s.π.app (i, IsCofiltered.nonempty.some) ≫ pr₁ τ₁ τ₂ _ :=
  hc₁.fac (cone₁ τ₁ τ₂ s) i

omit [IsCofiltered I₂] in
lemma lift₂_fac (s : Cone (diagram τ₁ τ₂)) (j : I₂) :
    lift₂ hc₂ s ≫ c₂.π.app j = s.π.app (IsCofiltered.nonempty.some, j) ≫ pr₂ τ₁ τ₂ _ :=
  hc₂.fac (cone₂ τ₁ τ₂ s) j

include hy₁ hy₂ in
lemma lift_cond (s : Cone (diagram τ₁ τ₂)) : lift₁ hc₁ s ≫ y₁ = lift₂ hc₂ s ≫ y₂ := by
  rw [← hy₁ IsCofiltered.nonempty.some, ← hy₂ IsCofiltered.nonempty.some, ← Category.assoc,
    ← Category.assoc, lift₁_fac, lift₂_fac, Category.assoc, Category.assoc]
  exact s.π.app _ ≫= pullback.condition

/-- **The fibre product of limits is the limit of the fibre products.** -/
def isLimit : IsLimit (cone τ₁ τ₂ hy₁ hy₂) where
  lift s := pullback.lift (lift₁ hc₁ s) (lift₂ hc₂ s) (lift_cond hy₁ hy₂ hc₁ hc₂ s)
  fac s p := by
    refine hom_ext' τ₁ τ₂ ?_ ?_
    · refine (Category.assoc _ _ _).trans ?_
      change pullback.lift (lift₁ hc₁ s) (lift₂ hc₂ s) (lift_cond hy₁ hy₂ hc₁ hc₂ s) ≫
        leg τ₁ τ₂ hy₁ hy₂ p ≫ pr₁ τ₁ τ₂ p = _
      rw [leg_pr₁, pullback.lift_fst_assoc, lift₁_fac]
      exact pr₁_indep τ₁ τ₂ s p.1 _ p.2
    · refine (Category.assoc _ _ _).trans ?_
      change pullback.lift (lift₁ hc₁ s) (lift₂ hc₂ s) (lift_cond hy₁ hy₂ hc₁ hc₂ s) ≫
        leg τ₁ τ₂ hy₁ hy₂ p ≫ pr₂ τ₁ τ₂ p = _
      rw [leg_pr₂, pullback.lift_snd_assoc, lift₂_fac]
      exact pr₂_indep τ₁ τ₂ s _ p.1 p.2
  uniq s m hm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      refine hc₁.uniq (cone₁ τ₁ τ₂ s) _ fun i => ?_
      refine (Category.assoc _ _ _).trans ?_
      rw [cone₁_π_app, ← hm (i, IsCofiltered.nonempty.some)]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [cone_π_app]; erw [leg_pr₁]; rfl
    · rw [pullback.lift_snd]
      refine hc₂.uniq (cone₂ τ₁ τ₂ s) _ fun j => ?_
      refine (Category.assoc _ _ _).trans ?_
      rw [cone₂_π_app, ← hm (IsCofiltered.nonempty.some, j)]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      rw [cone_π_app]; erw [leg_pr₂]; rfl

end PbLimit

end StableAdams.EtaleHomotopyType
