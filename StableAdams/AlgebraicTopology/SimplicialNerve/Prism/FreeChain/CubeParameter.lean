module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.LastSourceCut
public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.HomCube
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open CategoryTheory.SimplicialThickening
open StableAdams.SectionedFibrationClassification.CubeNerve SSet

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {P : Type u} [LinearOrder P] [Fintype P]

/-- The interior vertices selected by the cube at each parameter vertex. -/
def mayCotensorCubeSelections {a b : P} {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int a b)).obj U) : Fin (U.unop.len+1) →o Finset P := by
  classical
  let val : Int a b ↪ P := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨fun i => (Finset.univ.filter fun w : Int a b =>
    (stdSimplex.objEquiv (cv x w)).toOrderHom i = 1).map val, ?_⟩
  intro i j hij z hz
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
  have value := (Finset.mem_filter.mp hw).2
  have order := (stdSimplex.objEquiv (cv x w)).toOrderHom.monotone hij
  rw [value] at order
  exact Finset.mem_map.mpr ⟨w, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_antisymm (Fin.le_last _) order⟩, rfl⟩

theorem mem_mayCotensorCubeSelections {a b z : P} {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int a b)).obj U) (i : Fin (U.unop.len+1)) :
    z ∈ mayCotensorCubeSelections x i ↔
      ∃ (ha : a < z) (hb : z < b), (stdSimplex.objEquiv (cv x ⟨z, ha, hb⟩)).toOrderHom i = 1 := by
  classical
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp h
    exact ⟨w.property.1, w.property.2, (Finset.mem_filter.mp hw).2⟩
  · rintro ⟨ha, hb, h⟩
    exact Finset.mem_map.mpr ⟨⟨z, ha, hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩

theorem mayCotensorCubeSelections_map {a b : P} {U V : SimplexCategoryᵒᵖ}
    (θ : U ⟶ V) (x : (Cube (Int a b)).obj U) :
    mayCotensorCubeSelections ((Cube (Int a b)).map θ x) =
      (mayCotensorCubeSelections x).comp θ.unop.toOrderHom := by
  ext i z
  change z ∈ mayCotensorCubeSelections ((Cube (Int a b)).map θ x) i ↔
    z ∈ mayCotensorCubeSelections x (θ.unop.toOrderHom i)
  simp only [mem_mayCotensorCubeSelections, cube_map_apply]
  rfl

/-- The actual positive face forces the common vertex and keeps both
interior selections. -/
theorem mayCotensorCubeSelections_glue {a c b : P} (hac : a < c) (hcb : c < b)
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a c)).obj U) (y : (Cube (Int c b)).obj U) :
    mayCotensorCubeSelections ((glue a c b).app U
      ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U)) =
      mayCotensorGlueSelections c (mayCotensorCubeSelections x) (mayCotensorCubeSelections y) := by
  ext i z
  change z ∈ mayCotensorCubeSelections ((glue a c b).app U
      ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U)) i ↔
      z ∈ insert c (mayCotensorCubeSelections x i ∪ mayCotensorCubeSelections y i)
  simp only [mem_mayCotensorCubeSelections, Finset.mem_insert, Finset.mem_union]
  constructor
  · rintro ⟨ha, hb, value⟩
    rw [glue_val] at value
    rcases lt_trichotomy z c with hl | rfl | hr
    · exact Or.inr (Or.inl ⟨ha, hl, by simpa only [dite_eq_left hl] using value⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨hr, hb, by
        simpa only [dite_eq_right (not_lt_of_gt hr), dite_eq_left hr] using value⟩)
  · rintro (rfl | ⟨ha, hl, value⟩ | ⟨hr, hb, value⟩)
    · exact ⟨hac, hcb, by rw [glue_val]; simp⟩
    · exact ⟨ha, hl.trans hcb, by rw [glue_val]; simpa only [dite_eq_left hl] using value⟩
    · exact ⟨hac.trans hr, hb, by
        rw [glue_val]
        simpa only [dite_eq_right (not_lt_of_gt hr), dite_eq_left hr] using value⟩

variable (F : Pᵒᵖ ⥤ SimplexCategory) (colour : P →o Fin 2)

/-- The evaluation parameter as a simplicial map of the actual hom cube. -/
def mayCotensorCubeParameter (a b : P) :
    Cube (Int a b) ⟶ SSet.stdSimplex.obj (F.obj (op a)) where
  app U := TypeCat.ofHom fun x =>
    stdSimplex.objEquiv.symm (mayCotensorMixedParameter colour F a (mayCotensorCubeSelections x))
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => by
    apply stdSimplex.objEquiv.injective
    change mayCotensorMixedParameter colour F a (mayCotensorCubeSelections ((Cube (Int a b)).map θ x)) =
      θ.unop ≫ mayCotensorMixedParameter colour F a (mayCotensorCubeSelections x)
    rw [mayCotensorCubeSelections_map]
    exact (mayCotensorMixedParameter_precomp colour F a θ.unop (mayCotensorCubeSelections x)).symm

/-- The cubical form of the actual hom map of a simplicial thickening. -/
def mayCotensorThickeningCubeMap {Q : Type u} [LinearOrder Q] (α : Q →o P)
    {a b : Q} (hab : a ≤ b) : Cube (Int a b) ⟶ Cube (Int (α a) (α b)) :=
  ofCube hab ≫ (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫ toCube (α a) (α b)

private theorem mem_thickeningCubeSelections {Q : Type u} [LinearOrder Q] [Fintype Q]
    (α : Q →o P) {a b : Q} (hab : a ≤ b) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int a b)).obj U) (i : Fin (U.unop.len+1)) (z : P) :
    z ∈ mayCotensorCubeSelections ((mayCotensorThickeningCubeMap α hab).app U x) i ↔
      α a < z ∧ z < α b ∧ z ∈ (mayCotensorCubeSelections x i).image α := by
  classical
  let chain : (nerve (SimplicialThickening.Path (α a) (α b))).obj U :=
    ((ofCube hab).app U x) ⋙ functorMap α ⟨a⟩ ⟨b⟩
  rw [mem_mayCotensorCubeSelections]
  constructor
  · rintro ⟨ha, hb, hz⟩
    refine ⟨ha, hb, ?_⟩
    change (stdSimplex.objEquiv (cv ((toCube (α a) (α b)).app U chain)
      ⟨z, ha, hb⟩)).toOrderHom i = 1 at hz
    rw [toCube_app] at hz
    split_ifs at hz with h
    · change z ∈ α '' (cubePath hab _).I at h
      obtain ⟨w, ((rfl | rfl) | ⟨v, hv, rfl⟩), rfl⟩ := h
      · exact (lt_irrefl _ ha).elim
      · exact (lt_irrefl _ hb).elim
      · exact Finset.mem_image.mpr ⟨v.val, (mem_mayCotensorCubeSelections x i).mpr
          ⟨v.property.1, v.property.2, hv⟩, rfl⟩
    · contradiction
  · rintro ⟨ha, hb, h⟩
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨haw, hwb, hx⟩ := (mem_mayCotensorCubeSelections x i).mp hw
    refine ⟨ha, hb, ?_⟩
    change (stdSimplex.objEquiv (cv ((toCube (α a) (α b)).app U chain)
      ⟨α w, ha, hb⟩)).toOrderHom i = 1
    rw [toCube_app, ite_eq_left]
    exact ⟨w, Or.inr ⟨⟨w, haw, hwb⟩, hx, rfl⟩, rfl⟩

/-- Outer faces and degeneracies preserve the mixed evaluation parameter
under the actual thickening hom map. An interior vertex can map to an
endpoint, and multiple interior vertices can have the same image. -/
theorem mayCotensorCubeParameter_thickening {Q : Type u} [LinearOrder Q] [Fintype Q]
    (α : Q →o P) {a b : Q} (hab : a ≤ b) (hb : colour (α b) ≠ 0) :
    mayCotensorThickeningCubeMap α hab ≫ mayCotensorCubeParameter F colour (α a) (α b) =
      mayCotensorCubeParameter (α.monotone.functor.op ⋙ F) (colour.comp α) a b := by
  classical
  ext U x
  apply stdSimplex.objEquiv.injective
  change mayCotensorMixedParameter colour F (α a)
      (mayCotensorCubeSelections ((mayCotensorThickeningCubeMap α hab).app U x)) =
    mayCotensorMixedParameter (colour.comp α) (α.monotone.functor.op ⋙ F) a
      (mayCotensorCubeSelections x)
  rw [mayCotensorMixedParameter_reindex]
  unfold mayCotensorMixedParameter
  apply congrArg (mayCotensorCutParameter F (α a))
  ext i
  let start := α a
  let finish := α b
  let selected := mayCotensorCubeSelections ((mayCotensorThickeningCubeMap α hab).app U x) i
  let image := (mayCotensorCubeSelections x i).image α
  change mayCotensorLastSourceCut colour start selected =
    mayCotensorLastSourceCut colour start image
  have hpad : insert start (insert finish selected) = insert start (insert finish image) := by
    ext z
    simp only [Finset.mem_insert, selected, mem_thickeningCubeSelections]
    constructor
    · rintro (rfl | rfl | ⟨_, _, hz⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hz)
    · rintro (rfl | rfl | hz)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨haw, hwb, _⟩ := (mem_mayCotensorCubeSelections x i).mp hw
        rcases (α.monotone haw.le).eq_or_lt with h | h
        · exact Or.inl h.symm
        rcases (α.monotone hwb.le).eq_or_lt with h' | h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr ⟨h, h', hz⟩)
  have hcut := congrArg (mayCotensorLastSourceCut colour start) hpad
  simpa only [mayCotensorLastSourceCut_insert_start,
    mayCotensorLastSourceCut_insert_target colour start finish hb] using hcut

theorem mayCotensorCubeParameter_glue_zero {a c b : P} (hac : a < c) (hcb : c < b)
    (hc : colour c = 0) :
    glue a c b ≫ mayCotensorCubeParameter F colour a b =
      snd _ _ ≫ mayCotensorCubeParameter F colour c b ≫
        SSet.stdSimplex.map (F.map (homOfLE hac.le).op) := by
  ext U xy
  obtain ⟨x, y⟩ := xy
  apply stdSimplex.objEquiv.injective
  change mayCotensorMixedParameter colour F a (mayCotensorCubeSelections
    ((glue a c b).app U
      ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U))) =
    mayCotensorMixedParameter colour F c (mayCotensorCubeSelections y) ≫
      F.map (homOfLE hac.le).op
  rw [mayCotensorCubeSelections_glue hac hcb]
  apply mayCotensorMixedParameter_glue_zero colour F hac.le hc
  intro i z hz
  obtain ⟨_, h, _⟩ := (mem_mayCotensorCubeSelections x i).mp hz
  exact h.le

theorem mayCotensorCubeParameter_glue_one {a c b : P} (hac : a < c) (hcb : c < b)
    (hc : colour c ≠ 0) :
    glue a c b ≫ mayCotensorCubeParameter F colour a b =
      fst _ _ ≫ mayCotensorCubeParameter F colour a c := by
  ext U xy
  obtain ⟨x, y⟩ := xy
  apply stdSimplex.objEquiv.injective
  change mayCotensorMixedParameter colour F a (mayCotensorCubeSelections
    ((glue a c b).app U
      ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{u}).obj U))) =
    mayCotensorMixedParameter colour F a (mayCotensorCubeSelections x)
  rw [mayCotensorCubeSelections_glue hac hcb]
  apply mayCotensorMixedParameter_glue_one colour F a hc
  intro i z hz
  obtain ⟨h, _, _⟩ := (mem_mayCotensorCubeSelections y i).mp hz
  exact h.le

/-- The mixed parameter on the hom simplicial set of the thickening. -/
def mayCotensorPathParameter (a b : P) :
    nerve (SimplicialThickening.Path a b) ⟶ SSet.stdSimplex.obj (F.obj (op a)) :=
  toCube a b ≫ mayCotensorCubeParameter F colour a b

theorem mayCotensorPathParameter_thickening {Q : Type u} [LinearOrder Q] [Fintype Q]
    (α : Q →o P) {a b : Q} (hab : a ≤ b) (hb : colour (α b) ≠ 0) :
    (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
      mayCotensorPathParameter F colour (α a) (α b) =
        mayCotensorPathParameter (α.monotone.functor.op ⋙ F) (colour.comp α) a b := by
  have isoId : toCube a b ≫ ofCube hab = 𝟙 _ := (cubeIso hab).hom_inv_id
  calc
    _ = toCube a b ≫ (mayCotensorThickeningCubeMap α hab ≫
        mayCotensorCubeParameter F colour (α a) (α b)) := by
          simp only [mayCotensorPathParameter, mayCotensorThickeningCubeMap,
            ← Category.assoc, isoId, Category.id_comp]
          exact (Category.assoc
            (show nerve (SimplicialThickening.Path a b) ⟶
              nerve (SimplicialThickening.Path (α a) (α b)) from
                (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩)
            (toCube (α a) (α b)) _).symm
    _ = _ := by rw [mayCotensorCubeParameter_thickening F colour α hab hb]; rfl

omit [Fintype P] in
private theorem glue_start (a b : P) : glue a a b = snd _ _ := by
  classical
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => ?_)
  obtain ⟨x, y⟩ := xy
  funext w
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change (stdSimplex.objEquiv (cv ((glue a a b).app U
    ((x, y) : (Cube (Int a a) ⊗ Cube (Int a b) : SSet.{u}).obj U)) w)).toOrderHom i =
      (stdSimplex.objEquiv (cv y w)).toOrderHom i
  rw [glue_val, dite_eq_right (not_lt_of_gt w.property.1), dite_eq_left w.property.1]

omit [Fintype P] in
private theorem glue_end (a b : P) : glue a b b = fst _ _ := by
  classical
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => ?_)
  obtain ⟨x, y⟩ := xy
  funext w
  apply stdSimplex.objEquiv.injective
  ext i : 3
  change (stdSimplex.objEquiv (cv ((glue a b b).app U
    ((x, y) : (Cube (Int a b) ⊗ Cube (Int b b) : SSet.{u}).obj U)) w)).toOrderHom i =
      (stdSimplex.objEquiv (cv x w)).toOrderHom i
  rw [glue_val, dite_eq_left w.property.2]

/-- Composition through a source vertex restricts the evaluation on the
second hom, including when the first hom is an endomorphism. -/
theorem mayCotensorPathParameter_comp_zero {a c b : P} (hac : a ≤ c) (hcb : c < b)
    (hc : colour c = 0) :
    EnrichedCategory.comp (V := SSet.{u}) (C := SimplicialThickening P) ⟨a⟩ ⟨c⟩ ⟨b⟩ ≫
      mayCotensorPathParameter F colour a b =
        snd _ _ ≫ mayCotensorPathParameter F colour c b ≫
          SSet.stdSimplex.map (F.map (homOfLE hac).op) := by
  unfold mayCotensorPathParameter
  rw [← Category.assoc, toCube_comp ⟨a⟩ ⟨c⟩ ⟨b⟩, Category.assoc]
  rcases hac.eq_or_lt with rfl | hac
  · rw [glue_start]
    simp
    rfl
  · rw [mayCotensorCubeParameter_glue_zero F colour hac hcb hc]
    simp [Category.assoc]
    rfl

/-- Composition through a target vertex keeps the evaluation on the first
hom, including when the second hom is an endomorphism. -/
theorem mayCotensorPathParameter_comp_one {a c b : P} (hac : a < c) (hcb : c ≤ b)
    (hc : colour c ≠ 0) :
    EnrichedCategory.comp (V := SSet.{u}) (C := SimplicialThickening P) ⟨a⟩ ⟨c⟩ ⟨b⟩ ≫
      mayCotensorPathParameter F colour a b =
        fst _ _ ≫ mayCotensorPathParameter F colour a c := by
  unfold mayCotensorPathParameter
  rw [← Category.assoc, toCube_comp ⟨a⟩ ⟨c⟩ ⟨b⟩, Category.assoc]
  rcases hcb.eq_or_lt with rfl | hcb
  · rw [glue_end]
    simp
    rfl
  · rw [mayCotensorCubeParameter_glue_one F colour hac hcb hc]
    simp
    rfl

end StableAdams.EvenPicardSpectrum.MayRectification
