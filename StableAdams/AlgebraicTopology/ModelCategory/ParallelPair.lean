module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The model category of parallel pairs

Let `C` be a model category. On parallel pairs `WalkingParallelPair ⥤ C`, written
`X = (E_X ⇉ F_X)`, the weak equivalences and fibrations are objectwise, and a morphism
`f : X ⟶ Y` is a cofibration precisely when `f₀ : E_X ⟶ E_Y` and the relative arrow
`F_X ⊔_{E_X ⊔ E_X} (E_Y ⊔ E_Y) ⟶ F_Y` are cofibrations. These classes form a model category;
the colimit (coequalizer) functor is left Quillen and preserves weak equivalences between
cofibrant pairs, so the coequalizer of a cofibrant pair weakly augmenting a given pair computes
the derived colimit.
-/

universe v u

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra WalkingParallelPair
  WalkingParallelPairHom

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ParallelPairModel

variable {C : Type u} [Category.{v} C]

section Coprod

variable [HasBinaryCoproducts C]

/-- The map `E_X ⊔ E_X ⟶ F_X` given by the two arrows of a parallel pair. -/
abbrev pairArrow (X : WalkingParallelPair ⥤ C) : X.obj zero ⨿ X.obj zero ⟶ X.obj one :=
  coprod.desc (X.map left) (X.map right)

@[reassoc]
lemma pairArrow_nat {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pairArrow X ≫ f.app one = coprod.map (f.app zero) (f.app zero) ≫ pairArrow Y := by
  apply coprod.hom_ext <;> simp [f.naturality]

variable {F G : WalkingParallelPair ⥤ C}

/-- A morphism of parallel pairs from its two components, with the naturality equations for both
arrows packaged as one equation on `E ⊔ E`. -/
def pairHom (a₀ : F.obj zero ⟶ G.obj zero) (a₁ : F.obj one ⟶ G.obj one)
    (w : pairArrow F ≫ a₁ = coprod.map a₀ a₀ ≫ pairArrow G) : F ⟶ G where
  app
    | zero => a₀
    | one => a₁
  naturality := by
    rintro _ _ (_ | _ | _)
    · simpa [coprod.inl_desc] using coprod.inl ≫= w
    · simpa [coprod.inr_desc] using coprod.inr ≫= w
    · simp

@[simp]
lemma pairHom_app_zero (a₀ : F.obj zero ⟶ G.obj zero) (a₁ : F.obj one ⟶ G.obj one)
    (w : pairArrow F ≫ a₁ = coprod.map a₀ a₀ ≫ pairArrow G) : (pairHom a₀ a₁ w).app zero = a₀ :=
  rfl

@[simp]
lemma pairHom_app_one (a₀ : F.obj zero ⟶ G.obj zero) (a₁ : F.obj one ⟶ G.obj one)
    (w : pairArrow F ≫ a₁ = coprod.map a₀ a₀ ≫ pairArrow G) : (pairHom a₀ a₁ w).app one = a₁ :=
  rfl

omit [HasBinaryCoproducts C] in
lemma pairHom_ext {f g : F ⟶ G} (h₀ : f.app zero = g.app zero) (h₁ : f.app one = g.app one) :
    f = g := by
  ext (_ | _)
  · exact h₀
  · exact h₁

end Coprod

/-- Coproducts of maps with the left lifting property against `p` have it. -/
lemma hasLiftingProperty_coprod_map [HasBinaryCoproducts C] {A B A' B' X Y : C} (f : A ⟶ B)
    (g : A' ⟶ B') (p : X ⟶ Y) [HasLiftingProperty f p] [HasLiftingProperty g p] :
    HasLiftingProperty (coprod.map f g) p where
  sq_hasLift {u v} sq := by
    have s₁ : CommSq (coprod.inl ≫ u) f p (coprod.inl ≫ v) :=
      ⟨by rw [Category.assoc, sq.w, coprod.inl_map_assoc]⟩
    have s₂ : CommSq (coprod.inr ≫ u) g p (coprod.inr ≫ v) :=
      ⟨by rw [Category.assoc, sq.w, coprod.inr_map_assoc]⟩
    exact ⟨⟨{
      l := coprod.desc s₁.lift s₂.lift
      fac_left := by apply coprod.hom_ext <;> simp [coprod.inl_desc, coprod.inr_desc]
      fac_right := by apply coprod.hom_ext <;> simp [coprod.inl_desc, coprod.inr_desc] }⟩⟩

section Rel

variable [HasBinaryCoproducts C] [HasPushouts C]

/-- The pushout `F_X ⊔_{E_X ⊔ E_X} (E_Y ⊔ E_Y)` attached to a morphism of parallel pairs. -/
abbrev relObj {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) : C :=
  pushout (pairArrow X) (coprod.map (f.app zero) (f.app zero))

/-- The relative arrow `F_X ⊔_{E_X ⊔ E_X} (E_Y ⊔ E_Y) ⟶ F_Y` of a morphism of parallel pairs. -/
def relArrow {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) : relObj f ⟶ Y.obj one :=
  pushout.desc (f.app one) (pairArrow Y) (pairArrow_nat f)

@[reassoc (attr := simp)]
lemma inl_relArrow {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pushout.inl _ _ ≫ relArrow f = f.app one :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_relArrow {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pushout.inr _ _ ≫ relArrow f = pairArrow Y :=
  pushout.inr_desc _ _ _

/-- The "Reedy" class attached to `W`: `f₀` and the relative arrow are in `W`. -/
def reedy (W : MorphismProperty C) : MorphismProperty (WalkingParallelPair ⥤ C) :=
  fun _ _ f => W (f.app zero) ∧ W (relArrow f)

lemma reedy_iff (W : MorphismProperty C) {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    reedy W f ↔ W (f.app zero) ∧ W (relArrow f) := Iff.rfl

lemma reedy_mono {W W' : MorphismProperty C} (h : W ≤ W') : reedy W ≤ reedy W' :=
  fun _ _ _ hf => ⟨h _ hf.1, h _ hf.2⟩

/-- The map of relative pushouts induced by a map of arrows of parallel pairs. -/
def relMap {X Y X' Y' : WalkingParallelPair ⥤ C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : Arrow.mk f ⟶ Arrow.mk g) : relObj f ⟶ relObj g :=
  pushout.map _ _ _ _ (φ.left.app one)
    (coprod.map (φ.right.app zero) (φ.right.app zero))
    (coprod.map (φ.left.app zero) (φ.left.app zero)) (pairArrow_nat φ.left)
    (by
      have := congr_app φ.w zero
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, NatTrans.comp_app] at this
      rw [coprod.map_map, coprod.map_map, this])

@[reassoc (attr := simp)]
lemma inl_relMap {X Y X' Y' : WalkingParallelPair ⥤ C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : Arrow.mk f ⟶ Arrow.mk g) :
    pushout.inl _ _ ≫ relMap φ = φ.left.app one ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
lemma inr_relMap {X Y X' Y' : WalkingParallelPair ⥤ C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : Arrow.mk f ⟶ Arrow.mk g) :
    pushout.inr _ _ ≫ relMap φ =
      coprod.map (φ.right.app zero) (φ.right.app zero) ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

@[reassoc]
lemma relMap_relArrow {X Y X' Y' : WalkingParallelPair ⥤ C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (φ : Arrow.mk f ⟶ Arrow.mk g) :
    relMap φ ≫ relArrow g = relArrow f ≫ φ.right.app one := by
  apply pushout.hom_ext
  · have := congr_app φ.w one
    simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, NatTrans.comp_app] at this
    simp [this]
  · simp

lemma relMap_comp {X Y X' Y' X'' Y'' : WalkingParallelPair ⥤ C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {h : X'' ⟶ Y''} (φ : Arrow.mk f ⟶ Arrow.mk g) (ψ : Arrow.mk g ⟶ Arrow.mk h) :
    relMap (φ ≫ ψ) = relMap φ ≫ relMap ψ := by
  apply pushout.hom_ext <;> simp

lemma relMap_id {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    relMap (𝟙 (Arrow.mk f)) = 𝟙 _ := by
  apply pushout.hom_ext <;> simp

instance (W : MorphismProperty C) [W.IsStableUnderRetracts] :
    (reedy W).IsStableUnderRetracts where
  of_retract {X Y X' Y' f g} h hg := by
    refine ⟨W.of_retract ?_ hg.1, W.of_retract ?_ hg.2⟩
    · exact
        { i := Arrow.homMk (h.i.left.app _) (h.i.right.app _) (congr_app h.i.w zero)
          r := Arrow.homMk (h.r.left.app _) (h.r.right.app _) (congr_app h.r.w zero)
          retract := by
            ext
            · exact congrArg (fun k => k.left.app zero) h.retract
            · exact congrArg (fun k => k.right.app zero) h.retract }
    · exact
        { i := Arrow.homMk (relMap h.i) (h.i.right.app _) (relMap_relArrow h.i)
          r := Arrow.homMk (relMap h.r) (h.r.right.app _) (relMap_relArrow h.r)
          retract := by
            ext
            · change relMap h.i ≫ relMap h.r = _
              rw [← relMap_comp, h.retract]
              exact relMap_id f
            · exact congrArg (fun k => k.right.app one) h.retract }

section Lifting

variable {W₁ W₂ : MorphismProperty C}

/-- Lifting for parallel pairs: solve degree `E`, then the single relative square
`F_A ⊔_{E_A ⊔ E_A} (E_B ⊔ E_B) ⟶ F_B`, whose solution supplies both naturality equations. -/
lemma hasLiftingProperty_of_reedy
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y), W₁ i → W₂ p → HasLiftingProperty i p)
    {A B X Y : WalkingParallelPair ⥤ C} (i : A ⟶ B) (p : X ⟶ Y) (hi : reedy W₁ i)
    (hp : W₂.functorCategory WalkingParallelPair p) : HasLiftingProperty i p where
  sq_hasLift {u v} sq := by
    have := h _ _ hi.1 (hp zero)
    have sq₀ : CommSq (u.app zero) (i.app zero) (p.app zero) (v.app zero) :=
      ⟨congr_app sq.w zero⟩
    have hd : pairArrow A ≫ u.app one =
        coprod.map (i.app zero) (i.app zero) ≫ coprod.map sq₀.lift sq₀.lift ≫ pairArrow X := by
      rw [pairArrow_nat u, coprod.map_map_assoc, sq₀.fac_left]
    have sq₁ : CommSq (pushout.desc (u.app one) (coprod.map sq₀.lift sq₀.lift ≫ pairArrow X) hd)
        (relArrow i) (p.app one) (v.app one) := ⟨by
      apply pushout.hom_ext
      · rw [pushout.inl_desc_assoc, inl_relArrow_assoc]
        exact congr_app sq.w one
      · rw [pushout.inr_desc_assoc, inr_relArrow_assoc, Category.assoc, pairArrow_nat,
          coprod.map_map_assoc, sq₀.fac_right, pairArrow_nat]⟩
    have := h _ _ hi.2 (hp one)
    have key : pairArrow B ≫ sq₁.lift = coprod.map sq₀.lift sq₀.lift ≫ pairArrow X := by
      rw [← inr_relArrow i, Category.assoc, sq₁.fac_left, pushout.inr_desc]
    exact ⟨⟨{
      l := pairHom sq₀.lift sq₁.lift key
      fac_left := pairHom_ext sq₀.fac_left (by
        simp only [NatTrans.comp_app, pairHom_app_one]
        rw [← inl_relArrow i, Category.assoc, sq₁.fac_left, pushout.inl_desc])
      fac_right := pairHom_ext sq₀.fac_right sq₁.fac_right }⟩⟩

end Lifting

section Factorization

variable {W₁ W₂ : MorphismProperty C} (F : FactorizationData W₁ W₂)

/-- The map `F_X ⊔_{E_X ⊔ E_X} (E_Z ⊔ E_Z) ⟶ F_Y` factored in the second stage. -/
def factorStage {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pushout (pairArrow X) (coprod.map (F (f.app zero)).i (F (f.app zero)).i) ⟶ Y.obj one :=
  pushout.desc (f.app one) (coprod.map (F (f.app zero)).p (F (f.app zero)).p ≫ pairArrow Y)
    (by rw [pairArrow_nat, coprod.map_map_assoc, MapFactorizationData.fac])

@[reassoc]
lemma inl_factorStage {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pushout.inl _ _ ≫ factorStage F f = f.app one :=
  pushout.inl_desc _ _ _

@[reassoc]
lemma inr_factorStage {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pushout.inr _ _ ≫ factorStage F f =
      coprod.map (F (f.app zero)).p (F (f.app zero)).p ≫ pairArrow Y :=
  pushout.inr_desc _ _ _

/-- The middle parallel pair of the factorization; its two arrows are the two coproduct
inclusions followed by `E_Z ⊔ E_Z ⟶ F_X ⊔_{E_X ⊔ E_X} (E_Z ⊔ E_Z) ⟶ F_Z`. -/
def factorZ {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) : WalkingParallelPair ⥤ C :=
  parallelPair (coprod.inl ≫ pushout.inr _ _ ≫ (F (factorStage F f)).i)
    (coprod.inr ≫ pushout.inr _ _ ≫ (F (factorStage F f)).i)

lemma pairArrow_factorZ {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    pairArrow (factorZ F f) =
      (pushout.inr _ _ ≫ (F (factorStage F f)).i : (F (f.app zero)).Z ⨿ (F (f.app zero)).Z ⟶ _) := by
  apply coprod.hom_ext
  · exact coprod.inl_desc _ _
  · exact coprod.inr_desc _ _

/-- The first map of the factorization. -/
def factorI {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) : X ⟶ factorZ F f :=
  pairHom (F (f.app zero)).i (pushout.inl _ _ ≫ (F (factorStage F f)).i) (by
    rw [pairArrow_factorZ]
    exact pushout.condition_assoc _)

/-- The second map of the factorization. -/
def factorP {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) : factorZ F f ⟶ Y :=
  pairHom (F (f.app zero)).p (F (factorStage F f)).p (by
    rw [pairArrow_factorZ]
    exact (Category.assoc _ _ _).trans ((congrArg (pushout.inr _ _ ≫ ·)
      (MapFactorizationData.fac _)).trans (inr_factorStage F f)))

lemma relArrow_factorI {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    relArrow (factorI F f) = (F (factorStage F f)).i := by
  apply pushout.hom_ext
  · exact pushout.inl_desc _ _ _
  · exact (pushout.inr_desc _ _ _).trans (pairArrow_factorZ F f)

/-- Factorization of parallel pairs: factor `E_X ⟶ E_Z ⟶ E_Y`, then
`F_X ⊔_{E_X ⊔ E_X} (E_Z ⊔ E_Z) ⟶ F_Z ⟶ F_Y` with the same classes. -/
@[simps]
def reedyFactorizationData {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    MapFactorizationData (reedy W₁) (W₂.functorCategory WalkingParallelPair) f where
  Z := factorZ F f
  i := factorI F f
  p := factorP F f
  fac := pairHom_ext (F (f.app zero)).fac (by
    change (pushout.inl _ _ ≫ (F (factorStage F f)).i) ≫ (F (factorStage F f)).p = _
    rw [Category.assoc, MapFactorizationData.fac, inl_factorStage])
  hi := ⟨(F (f.app zero)).hi, by rw [relArrow_factorI]; exact (F (factorStage F f)).hi⟩
  hp := by
    rintro (_ | _)
    · exact (F (f.app zero)).hp
    · exact (F (factorStage F f)).hp

instance [HasFactorization W₁ W₂] :
    HasFactorization (reedy W₁) (W₂.functorCategory WalkingParallelPair) where
  nonempty_mapFactorizationData f :=
    ⟨reedyFactorizationData (factorizationData W₁ W₂) f⟩

section Functorial

variable (data : FunctorialFactorizationData W₁ W₂)

/-- The map of `E`-components of a map of arrows of parallel pairs. -/
def stage0Map {f g : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) :
    Arrow.mk (f.hom.app zero) ⟶ Arrow.mk (g.hom.app zero) :=
  Arrow.homMk (φ.left.app _) (φ.right.app _) (congr_app φ.w _)

/-- The map `F_X ⊔_{E_X ⊔ E_X} (E_Z ⊔ E_Z) ⟶ F_X' ⊔_{E_X' ⊔ E_X'} (E_Z' ⊔ E_Z')` induced by a
map of arrows of parallel pairs. -/
abbrev stageLeft {f g : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) :
    pushout (pairArrow f.left)
        (coprod.map (data.factorizationData (f.hom.app zero)).i
          (data.factorizationData (f.hom.app zero)).i) ⟶
      pushout (pairArrow g.left)
        (coprod.map (data.factorizationData (g.hom.app zero)).i
          (data.factorizationData (g.hom.app zero)).i) :=
  pushout.map _ _ _ _ (φ.left.app one)
    (coprod.map (data.mapZ (stage0Map φ)) (data.mapZ (stage0Map φ)))
    (coprod.map (φ.left.app zero) (φ.left.app zero)) (pairArrow_nat φ.left)
    (by rw [coprod.map_map, coprod.map_map, data.i_mapZ (stage0Map φ)]; rfl)

@[reassoc]
lemma inl_stageLeft {f g : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) :
    pushout.inl _ _ ≫ stageLeft data φ = φ.left.app one ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

@[reassoc]
lemma inr_stageLeft {f g : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) :
    pushout.inr _ _ ≫ stageLeft data φ =
      coprod.map (data.mapZ (stage0Map φ)) (data.mapZ (stage0Map φ)) ≫ pushout.inr _ _ :=
  pushout.inr_desc _ _ _

lemma stageLeft_w {f g : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) :
    stageLeft data φ ≫ factorStage data.factorizationData g.hom =
      factorStage data.factorizationData f.hom ≫ φ.right.app one := by
  apply pushout.hom_ext
  · rw [inl_stageLeft_assoc, inl_factorStage, inl_factorStage_assoc]
    exact congr_app (Arrow.w φ) one
  · rw [inr_stageLeft_assoc, inr_factorStage, inr_factorStage_assoc, coprod.map_map_assoc,
      pairArrow_nat φ.right, coprod.map_map_assoc]
    have h : data.mapZ (stage0Map φ) ≫ (data.factorizationData (g.hom.app zero)).p =
        (data.factorizationData (f.hom.app zero)).p ≫ φ.right.app zero :=
      data.mapZ_p (stage0Map φ)
    rw [h]

/-- The map of second-stage arrows induced by a map of arrows of parallel pairs. -/
def stageMap {f g : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) :
    Arrow.mk (factorStage data.factorizationData f.hom) ⟶
      Arrow.mk (factorStage data.factorizationData g.hom) :=
  Arrow.homMk (stageLeft data φ) (φ.right.app one) (stageLeft_w data φ)

omit [HasBinaryCoproducts C] [HasPushouts C] in
lemma stage0Map_id (f : Arrow (WalkingParallelPair ⥤ C)) : stage0Map (𝟙 f) = 𝟙 _ := by
  ext <;> rfl

omit [HasBinaryCoproducts C] [HasPushouts C] in
lemma stage0Map_comp {f g h : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) (ψ : g ⟶ h) :
    stage0Map (φ ≫ ψ) = stage0Map φ ≫ stage0Map ψ := by
  ext <;> rfl

lemma stageMap_id (f : Arrow (WalkingParallelPair ⥤ C)) :
    stageMap data (𝟙 f) = 𝟙 _ := by
  refine Arrow.hom_ext _ _ (pushout.hom_ext ?_ ?_) rfl
  · exact (inl_stageLeft data (𝟙 f)).trans (by simp)
  · refine (inr_stageLeft data (𝟙 f)).trans ?_
    rw [stage0Map_id]
    erw [data.mapZ_id]
    simp

lemma stageMap_comp {f g h : Arrow (WalkingParallelPair ⥤ C)} (φ : f ⟶ g) (ψ : g ⟶ h) :
    stageMap data (φ ≫ ψ) = stageMap data φ ≫ stageMap data ψ := by
  refine Arrow.hom_ext _ _ (pushout.hom_ext ?_ ?_) rfl
  · refine (inl_stageLeft data (φ ≫ ψ)).trans ?_
    change _ = pushout.inl _ _ ≫ stageLeft data φ ≫ stageLeft data ψ
    rw [inl_stageLeft_assoc, inl_stageLeft]
    simp
  · refine (inr_stageLeft data (φ ≫ ψ)).trans ?_
    change _ = pushout.inr _ _ ≫ stageLeft data φ ≫ stageLeft data ψ
    rw [inr_stageLeft_assoc, inr_stageLeft, stage0Map_comp, coprod.map_map_assoc]
    erw [data.mapZ_comp]

/-- The intermediate parallel pair of the functorial factorization, as a functor. -/
@[simps]
def functorialZ : Arrow (WalkingParallelPair ⥤ C) ⥤ WalkingParallelPair ⥤ C where
  obj f := factorZ data.factorizationData f.hom
  map φ := pairHom (data.mapZ (stage0Map φ)) (data.mapZ (stageMap data φ)) (by
    rw [pairArrow_factorZ, pairArrow_factorZ]
    refine (Category.assoc _ _ _).trans ?_
    erw [data.i_mapZ (stageMap data φ)]
    exact inr_stageLeft_assoc data φ _)
  map_id f := by
    apply pairHom_ext
    · change data.mapZ (stage0Map (𝟙 f)) = 𝟙 _
      rw [stage0Map_id]; exact data.mapZ_id _
    · change data.mapZ (stageMap data (𝟙 f)) = 𝟙 _
      rw [stageMap_id]; exact data.mapZ_id _
  map_comp φ ψ := by
    apply pairHom_ext
    · change data.mapZ (stage0Map (φ ≫ ψ)) = data.mapZ _ ≫ data.mapZ _
      rw [stage0Map_comp]; exact data.mapZ_comp _ _
    · change data.mapZ (stageMap data (φ ≫ ψ)) = data.mapZ _ ≫ data.mapZ _
      rw [stageMap_comp]; exact data.mapZ_comp _ _

/-- Functorial factorizations in `C` give functorial factorizations of parallel pairs. -/
def reedyFunctorialFactorizationData :
    FunctorialFactorizationData (reedy W₁) (W₂.functorCategory WalkingParallelPair) where
  Z := functorialZ data
  i :=
    { app f := factorI data.factorizationData f.hom
      naturality f g φ := by
        apply pairHom_ext
        · exact (data.i_mapZ (stage0Map φ)).symm
        · exact ((Category.assoc _ _ _).trans ((congrArg (pushout.inl _ _ ≫ ·)
            (data.i_mapZ (stageMap data φ))).trans (inl_stageLeft_assoc data φ _))).symm }
  p :=
    { app f := factorP data.factorizationData f.hom
      naturality f g φ := by
        apply pairHom_ext
        · exact data.mapZ_p (stage0Map φ)
        · exact data.mapZ_p (stageMap data φ) }
  fac := by
    ext f : 2
    exact (reedyFactorizationData data.factorizationData f.hom).fac
  hi f := (reedyFactorizationData data.factorizationData f.hom).hi
  hp f := (reedyFactorizationData data.factorizationData f.hom).hp

end Functorial

end Factorization

end Rel

section TwoOutOfThree

instance (W : MorphismProperty C) [W.HasTwoOutOfThreeProperty] :
    (W.functorCategory WalkingParallelPair).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg j := by simpa using W.comp_mem _ _ (hf j) (hg j)
  of_postcomp f g hg hfg j := W.of_postcomp _ _ (hg j) (by simpa using hfg j)
  of_precomp f g hf hfg j := W.of_precomp _ _ (hf j) (by simpa using hfg j)

end TwoOutOfThree

section Model

variable (C) [ModelCategory C]

/-- Objectwise weak equivalences of parallel pairs. -/
def pairWeakEquivalences : MorphismProperty (WalkingParallelPair ⥤ C) :=
  (weakEquivalences C).functorCategory WalkingParallelPair

/-- Objectwise fibrations of parallel pairs. -/
def pairFibrations : MorphismProperty (WalkingParallelPair ⥤ C) :=
  (fibrations C).functorCategory WalkingParallelPair

/-- Cofibrations of parallel pairs: `E_X ⟶ E_Y` and `F_X ⊔_{E_X ⊔ E_X} (E_Y ⊔ E_Y) ⟶ F_Y` are
cofibrations. -/
def pairCofibrations : MorphismProperty (WalkingParallelPair ⥤ C) :=
  reedy (cofibrations C)

scoped instance : CategoryWithWeakEquivalences (WalkingParallelPair ⥤ C) :=
  ⟨pairWeakEquivalences C⟩
scoped instance : CategoryWithFibrations (WalkingParallelPair ⥤ C) := ⟨pairFibrations C⟩
scoped instance : CategoryWithCofibrations (WalkingParallelPair ⥤ C) := ⟨pairCofibrations C⟩

variable {C}

lemma pairWeakEquivalence_iff {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    WeakEquivalence f ↔ ∀ k, WeakEquivalence (f.app k) := by
  simp only [weakEquivalence_iff]; rfl

lemma pairFibration_iff {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    Fibration f ↔ ∀ k, Fibration (f.app k) := by
  simp only [fibration_iff]; rfl

/-- The exact cofibration characterization of parallel pairs. -/
theorem pairCofibration_iff {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    Cofibration f ↔ Cofibration (f.app zero) ∧ Cofibration (relArrow f) := by
  simp only [cofibration_iff]
  rfl

lemma weakEquivalences_pair : weakEquivalences (WalkingParallelPair ⥤ C) =
    (weakEquivalences C).functorCategory WalkingParallelPair := rfl

lemma fibrations_pair :
    fibrations (WalkingParallelPair ⥤ C) = (fibrations C).functorCategory WalkingParallelPair :=
  rfl

lemma cofibrations_pair : cofibrations (WalkingParallelPair ⥤ C) = reedy (cofibrations C) := rfl

lemma trivialFibrations_pair :
    trivialFibrations (WalkingParallelPair ⥤ C) =
      (trivialFibrations C).functorCategory WalkingParallelPair := by
  ext X Y f
  exact ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

/-- The coproduct `f ⊔ f` of a trivial cofibration is a trivial cofibration. -/
lemma coprod_map_mem_trivialCofibrations {A B : C} (f : A ⟶ B) (hf : trivialCofibrations C f) :
    trivialCofibrations C (coprod.map f f) := by
  rw [← llp_eq_of_wfs (trivialCofibrations C) (fibrations C)] at hf ⊢
  intro E B' p hp
  have := hf _ hp
  exact hasLiftingProperty_coprod_map f f p

/-- The inclusion `F_X ⟶ F_X ⊔_{E_X ⊔ E_X} (E_Y ⊔ E_Y)` is a trivial cofibration when `f₀` is,
being the cobase change of `f₀ ⊔ f₀` along `(left, right)`. -/
lemma inl_relObj_mem_trivialCofibrations {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y)
    (h₀ : trivialCofibrations C (f.app zero)) :
    trivialCofibrations C
      (pushout.inl (pairArrow X) (coprod.map (f.app zero) (f.app zero))) :=
  (trivialCofibrations C).of_isPushout (IsPushout.of_hasPushout _ _)
    (coprod_map_mem_trivialCofibrations _ h₀)

lemma trivialCofibrations_pair :
    trivialCofibrations (WalkingParallelPair ⥤ C) = reedy (trivialCofibrations C) := by
  ext X Y f
  constructor
  · rintro ⟨⟨h₀, h₁⟩, hw⟩
    have h₀' : trivialCofibrations C (f.app zero) := ⟨h₀, hw _⟩
    refine ⟨h₀', h₁, ?_⟩
    refine (weakEquivalences C).of_precomp _ _ (inl_relObj_mem_trivialCofibrations f h₀').2 ?_
    rw [inl_relArrow]
    exact hw _
  · intro h
    refine ⟨reedy_mono (trivialCofibrations_sub_cofibrations C) _ h, ?_⟩
    rintro (_ | _)
    · exact h.1.2
    · have := (weakEquivalences C).comp_mem _ _ (inl_relObj_mem_trivialCofibrations f h.1).2 h.2.2
      rwa [inl_relArrow] at this

scoped instance : (weakEquivalences (WalkingParallelPair ⥤ C)).HasTwoOutOfThreeProperty := by
  rw [weakEquivalences_pair]; infer_instance

scoped instance : IsWeakFactorizationSystem (cofibrations (WalkingParallelPair ⥤ C))
    (trivialFibrations (WalkingParallelPair ⥤ C)) := by
  rw [cofibrations_pair, trivialFibrations_pair]
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp =>
    hasLiftingProperty_of_reedy (fun i p hi hp => hasLiftingProperty_of_wfs i p hi hp) i p hi hp)

scoped instance : IsWeakFactorizationSystem (trivialCofibrations (WalkingParallelPair ⥤ C))
    (fibrations (WalkingParallelPair ⥤ C)) := by
  rw [trivialCofibrations_pair, fibrations_pair]
  exact IsWeakFactorizationSystem.mk' _ _ (fun i p hi hp =>
    hasLiftingProperty_of_reedy (fun i p hi hp => hasLiftingProperty_of_wfs i p hi hp) i p hi hp)

instance : HasFiniteLimits (WalkingParallelPair ⥤ C) := ⟨fun _ _ _ => inferInstance⟩
instance : HasFiniteColimits (WalkingParallelPair ⥤ C) := ⟨fun _ _ _ => inferInstance⟩

/-- The model category of parallel pairs `WalkingParallelPair ⥤ C`. -/
scoped instance modelCategory : ModelCategory (WalkingParallelPair ⥤ C) := ModelCategory.mk' _

/-- A functorial (cofibration, trivial fibration) factorization in `C` gives one for pairs. -/
def functorialFactorizationDataCofibrations
    (data : FunctorialFactorizationData (cofibrations C) (trivialFibrations C)) :
    FunctorialFactorizationData (cofibrations (WalkingParallelPair ⥤ C))
      (trivialFibrations (WalkingParallelPair ⥤ C)) :=
  (reedyFunctorialFactorizationData data).ofLE le_rfl (trivialFibrations_pair (C := C)).ge

scoped instance const_map_fibration {E B : C} (p : E ⟶ B) [Fibration p] :
    Fibration ((Functor.const WalkingParallelPair).map p) := by
  rw [pairFibration_iff]; intro; assumption

scoped instance const_map_weakEquivalence {E B : C} (p : E ⟶ B) [WeakEquivalence p] :
    WeakEquivalence ((Functor.const WalkingParallelPair).map p) := by
  rw [pairWeakEquivalence_iff]; intro; assumption

/-- `colim` (the coequalizer) sends cofibrations of parallel pairs to cofibrations. -/
scoped instance colim_map_cofibration {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y)
    [Cofibration f] : Cofibration (colim.map f) := by
  rw [cofibration_iff, ← llp_eq_of_wfs (cofibrations C) (trivialFibrations C)]
  intro E B p hp
  obtain ⟨_, _⟩ := (mem_trivialFibrations_iff p).1 hp
  rw [colimConstAdj.hasLiftingProperty_iff]
  infer_instance

/-- `colim` (the coequalizer) sends trivial cofibrations of parallel pairs to trivial
cofibrations. -/
lemma colim_map_mem_trivialCofibrations {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y)
    [Cofibration f] [WeakEquivalence f] : trivialCofibrations C (colim.map f) := by
  rw [← llp_eq_of_wfs (trivialCofibrations C) (fibrations C)]
  intro E B p hp
  have : Fibration p := ⟨hp⟩
  rw [colimConstAdj.hasLiftingProperty_iff]
  infer_instance

scoped instance colim_map_weakEquivalence_of_cofibration {X Y : WalkingParallelPair ⥤ C}
    (f : X ⟶ Y) [Cofibration f] [WeakEquivalence f] : WeakEquivalence (colim.map f) :=
  ((mem_trivialCofibrations_iff _).1 (colim_map_mem_trivialCofibrations f)).2

/-- Ken Brown: `colim` preserves weak equivalences between cofibrant parallel pairs. -/
theorem colim_map_weakEquivalence {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) [IsCofibrant X]
    [IsCofibrant Y] [WeakEquivalence f] : WeakEquivalence (colim.map f) := by
  obtain ⟨h⟩ : Nonempty (CofibrantBrownFactorization f) := inferInstance
  have : Cofibration h.i := ⟨h.hi⟩
  have : WeakEquivalence (colim.map h.p) :=
    weakEquivalence_of_precomp_of_fac (f := colim.map h.s)
      (by rw [← colim.map_comp, h.s_p, colim.map_id])
  rw [← h.fac, colim.map_comp]
  infer_instance

section Coequalizer

/-- The colimit of a parallel pair is the coequalizer of its two arrows. -/
def colimitIsoCoequalizer (X : WalkingParallelPair ⥤ C) :
    colimit X ≅ coequalizer (X.map left) (X.map right) :=
  HasColimit.isoOfNatIso (diagramIsoParallelPair X)

/-- The map of coequalizers induced by a map of parallel pairs. -/
def coequalizerMap {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    coequalizer (X.map left) (X.map right) ⟶ coequalizer (Y.map left) (Y.map right) :=
  coequalizer.desc (f.app one ≫ coequalizer.π _ _) (by
    rw [f.naturality_assoc, f.naturality_assoc, coequalizer.condition])

@[reassoc (attr := simp)]
lemma π_coequalizerMap {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    coequalizer.π _ _ ≫ coequalizerMap f = f.app one ≫ coequalizer.π _ _ :=
  coequalizer.π_desc _ _

lemma colim_map_colimitIsoCoequalizer_hom {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    colim.map f ≫ (colimitIsoCoequalizer Y).hom =
      (colimitIsoCoequalizer X).hom ≫ coequalizerMap f := by
  apply colimit.hom_ext
  rintro (_ | _)
  · rw [← colimit.w X left, Category.assoc, Category.assoc]
    simp [colimitIsoCoequalizer, coequalizerMap]
  · simp [colimitIsoCoequalizer]

/-- `colim.map f` and the coequalizer map of `f` are isomorphic arrows. -/
def colimMapArrowIso {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    Arrow.mk (colim.map f) ≅ Arrow.mk (coequalizerMap f) :=
  Arrow.isoMk (colimitIsoCoequalizer X) (colimitIsoCoequalizer Y)
    (colim_map_colimitIsoCoequalizer_hom f).symm

scoped instance coequalizerMap_cofibration {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y)
    [Cofibration f] : Cofibration (coequalizerMap f) := by
  rw [cofibration_iff, ← (cofibrations C).arrow_mk_iso_iff (colimMapArrowIso f)]
  exact mem_cofibrations _

lemma coequalizerMap_weakEquivalence_iff {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y) :
    WeakEquivalence (coequalizerMap f) ↔ WeakEquivalence (colim.map f) := by
  simp only [weakEquivalence_iff]
  exact ((weakEquivalences C).arrow_mk_iso_iff (colimMapArrowIso f)).symm

/-- The coequalizer preserves weak equivalences between cofibrant parallel pairs. -/
theorem coequalizerMap_weakEquivalence {X Y : WalkingParallelPair ⥤ C} (f : X ⟶ Y)
    [IsCofibrant X] [IsCofibrant Y] [WeakEquivalence f] : WeakEquivalence (coequalizerMap f) :=
  (coequalizerMap_weakEquivalence_iff f).2 (colim_map_weakEquivalence f)

end Coequalizer

end Model

end StableAdams.ArithmeticFractureSquare.ParallelPairModel
