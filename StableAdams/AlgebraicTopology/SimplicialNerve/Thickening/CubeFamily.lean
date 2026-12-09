module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.HomCube
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Coherent simplices as compatible cube families

An enriched functor from the thickening of a linear order `J` to a simplicial category `C` is
precisely: objects `x_a`, and for `a ≤ b` maps `f_{ab} : (Δ[1])^{(a, b)} → C(x_a, x_b)`, the
collapsed ones identities, such that the restriction of `f_{ab}` to the positive face `t_c = 1`
(`a < c < b`) is the composite of `f_{ac}` and `f_{cb}`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CubeNerve

universe v u

open SSet

variable {J : Type v} [LinearOrder J]

/-! ### Degenerate and empty hom simplicial sets -/

lemma nerve_path_self_subsingleton (a : J) (U : SimplexCategoryᵒᵖ) : Subsingleton ((nerve (Path a a)).obj U) := by
  constructor
  intro F G
  refine CategoryTheory.Functor.ext (fun t => ?_) (fun _ _ _ => path_hom_ext _ _)
  apply Path.ext
  ext k
  have hF : ∀ k ∈ ((F : ComposableArrows (Path a a) _).obj t).I, k = a := fun k hk =>
    le_antisymm ((F.obj t).le_right k hk) ((F.obj t).left_le k hk)
  have hG : ∀ k ∈ ((G : ComposableArrows (Path a a) _).obj t).I, k = a := fun k hk =>
    le_antisymm ((G.obj t).le_right k hk) ((G.obj t).left_le k hk)
  constructor
  · intro hk; rw [hF k hk]; exact (G.obj t).left
  · intro hk; rw [hG k hk]; exact (F.obj t).left

lemma hom_ext_path_self {X : SSet.{v}} (a : J) (f g : X ⟶ nerve (Path a a)) : f = g :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun _ =>
    (nerve_path_self_subsingleton a U).elim _ _)

lemma nerve_path_empty {a b : J} (h : ¬ a ≤ b) (U : SimplexCategoryᵒᵖ) : IsEmpty ((nerve (Path a b)).obj U) :=
  ⟨fun F => h ((F : ComposableArrows (Path a b) _).obj 0).le⟩

lemma hom_ext_of_empty {X Y : SSet.{v}} (hX : ∀ U, IsEmpty (X.obj U)) (f g : X ⟶ Y) : f = g :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => (hX U).elim x)

/-- The empty map out of an empty hom. -/
def fromEmpty {a b : J} (h : ¬ a ≤ b) (Y : SSet.{v}) : nerve (Path a b) ⟶ Y where
  app U := ↾fun F => ((nerve_path_empty h U).false F).elim
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun F => ((nerve_path_empty h U).false F).elim

/-! ### Cube data -/

variable (J) (O : Type u) [EnrichedCategory SSet.{v} O]

/-- **Compatible cube families**: objects `x_a`, maps `f_{ab} : (Δ[1])^{(a, b)} → C(x_a, x_b)` for
`a ≤ b`, the collapsed ones identities, whose restriction to each positive face `t_c = 1`,
`a < c < b`, is the composite of `f_{ac}` and `f_{cb}`. -/
structure CubeData where
  /-- the objects -/
  x : SimplicialThickening J → O
  /-- the cube maps -/
  f : ∀ a b : SimplicialThickening J, a.as ≤ b.as →
    (Cube (Int a.as b.as) ⟶ (EnrichedCategory.Hom (V := SSet.{v}) (x a) (x b)))
  f_id : ∀ a, f a a le_rfl = toUnit _ ≫ eId SSet.{v} (x a)
  comp : ∀ a c b (h₁ : a.as < c.as) (h₂ : c.as < b.as),
    glue a.as c.as b.as ≫ f a b (h₁.le.trans h₂.le) = (f a c h₁.le ⊗ₘ f c b h₂.le) ≫ eComp SSet.{v} (x a) (x c) (x b)

variable {J O}

/-- `glue` with an empty first cube is the second projection. -/
lemma glue_self_left (a b : J) (hab : a ≤ b) : glue a a b = snd _ _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => funext fun w => ?_)
  change (if h : w.1 < a then _ else if h' : a < w.1 then _ else cst 1 U) = cv xy.2 w
  rw [dite_eq_right (not_lt.2 w.2.1.le), dite_eq_left w.2.1]

/-- `glue` with an empty second cube is the first projection. -/
lemma glue_self_right (a b : J) (hab : a ≤ b) : glue a b b = fst _ _ := by
  refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun xy => funext fun w => ?_)
  change (if h : w.1 < b then _ else if h' : b < w.1 then _ else cst 1 U) = cv xy.1 w
  rw [dite_eq_left w.2.2]

lemma toUnit_tensor {X Y Y' : SSet.{v}} (g : Y ⟶ Y') :
    (toUnit X ⊗ₘ g) = snd X Y ≫ g ≫ (λ_ Y').inv := by
  apply CartesianMonoidalCategory.hom_ext
  · exact toUnit_unique _ _
  · simp

lemma tensor_toUnit {X X' Y : SSet.{v}} (g : X ⟶ X') :
    (g ⊗ₘ toUnit Y) = fst X Y ≫ g ≫ (ρ_ X').inv := by
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · exact toUnit_unique _ _

/-- **The composition law for all `a ≤ c ≤ b`.** -/
lemma CubeData.comp_le (D : CubeData J O) (a c b : SimplicialThickening J) (h₁ : a.as ≤ c.as) (h₂ : c.as ≤ b.as) :
    glue a.as c.as b.as ≫ D.f a b (h₁.trans h₂) = (D.f a c h₁ ⊗ₘ D.f c b h₂) ≫ eComp SSet.{v} (D.x a) (D.x c) (D.x b) := by
  rcases h₁.lt_or_eq with h₁ | h₁
  · rcases h₂.lt_or_eq with h₂ | h₂
    · exact D.comp a c b h₁ h₂
    · obtain rfl : c = b := by cases c; cases b; cases h₂; rfl
      have e : (D.f a c h₁.le ⊗ₘ D.f c c le_rfl) =
          fst _ _ ≫ D.f a c h₁.le ≫ (ρ_ _).inv ≫ (_ ◁ eId SSet.{v} (D.x c)) := by
        rw [D.f_id, show (D.f a c h₁.le ⊗ₘ (toUnit _ ≫ eId SSet.{v} (D.x c))) =
            (D.f a c h₁.le ⊗ₘ toUnit _) ≫ (𝟙 _ ⊗ₘ eId SSet.{v} (D.x c)) by
          rw [tensorHom_comp_tensorHom, Category.comp_id], tensor_toUnit, id_tensorHom]
        simp only [Category.assoc]
      rw [glue_self_right _ _ h₁.le, e]
      simp only [Category.assoc, e_comp_id, Category.comp_id]
  · obtain rfl : a = c := by cases a; cases c; cases h₁; rfl
    have e : (D.f a a le_rfl ⊗ₘ D.f a b h₂) =
        snd _ _ ≫ D.f a b h₂ ≫ (λ_ _).inv ≫ (eId SSet.{v} (D.x a) ▷ _) := by
      rw [D.f_id, show ((toUnit _ ≫ eId SSet.{v} (D.x a)) ⊗ₘ D.f a b h₂) =
          (toUnit _ ⊗ₘ D.f a b h₂) ≫ (eId SSet.{v} (D.x a) ⊗ₘ 𝟙 _) by
        rw [tensorHom_comp_tensorHom, Category.comp_id], toUnit_tensor, tensorHom_id]
      simp only [Category.assoc]
    rw [glue_self_left _ _ h₂, e]
    simp only [Category.assoc, e_id_comp, Category.comp_id]

/-! ### The correspondence -/

lemma cubeIso_hom {a b : J} (h : a ≤ b) : (cubeIso h).hom = toCube a b := rfl

lemma glue_cubeIso_inv (a c b : SimplicialThickening J) (h₁ : a.as ≤ c.as) (h₂ : c.as ≤ b.as) :
    glue a.as c.as b.as ≫ (cubeIso (h₁.trans h₂)).inv =
      ((cubeIso h₁).inv ⊗ₘ (cubeIso h₂).inv) ≫ EnrichedCategory.comp (V := SSet.{v}) a c b := by
  rw [Iso.comp_inv_eq, Category.assoc, cubeIso_hom, toCube_comp, ← Category.assoc, tensorHom_comp_tensorHom,
    ← cubeIso_hom h₁, ← cubeIso_hom h₂, Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]

variable (J O) in
/-- The cube families of an enriched functor. -/
noncomputable def toData (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) O) : CubeData J O where
  x := F.obj
  f a b h := (cubeIso h).inv ≫ F.map a b
  f_id a := by
    have : (cubeIso (le_rfl : a.as ≤ a.as)).inv = toUnit _ ≫ eId SSet.{v} a := hom_ext_path_self a.as _ _
    rw [this, Category.assoc, F.map_id]
  comp a c b h₁ h₂ := by
    rw [← Category.assoc, glue_cubeIso_inv a c b h₁.le h₂.le, Category.assoc,
      show EnrichedCategory.comp (V := SSet.{v}) a c b = eComp SSet.{v} a c b from rfl, F.map_comp, ← Category.assoc,
      tensorHom_comp_tensorHom]

open scoped Classical in
variable (J O) in
/-- The enriched functor of compatible cube families. -/
noncomputable def ofData (D : CubeData J O) : EnrichedFunctor SSet.{v} (SimplicialThickening J) O where
  obj := D.x
  map a b := if h : a.as ≤ b.as then (cubeIso h).hom ≫ D.f a b h else fromEmpty h _
  map_id a := by
    rw [dite_eq_left le_rfl, D.f_id, ← Category.assoc, ← Category.assoc,
      show (eId SSet.{v} a ≫ (cubeIso (le_rfl : a.as ≤ a.as)).hom) ≫ toUnit _ = 𝟙 _ from toUnit_unique _ _,
      Category.id_comp]
  map_comp a c b := by
    by_cases h₁ : a.as ≤ c.as
    · by_cases h₂ : c.as ≤ b.as
      · rw [dite_eq_left (h₁.trans h₂), dite_eq_left h₁, dite_eq_left h₂, ← Category.assoc]
        change (EnrichedCategory.comp (V := SSet.{v}) a c b ≫ toCube a.as b.as) ≫ _ = _
        rw [toCube_comp, Category.assoc, D.comp_le a c b h₁ h₂, ← Category.assoc, tensorHom_comp_tensorHom]
        rfl
      · exact hom_ext_of_empty (X := ((EnrichedCategory.Hom (V := SSet.{v}) a c : SSet.{v}) ⊗
          EnrichedCategory.Hom (V := SSet.{v}) c b)) (fun U => ⟨fun z => (nerve_path_empty h₂ U).false z.2⟩) _ _
    · exact hom_ext_of_empty (X := ((EnrichedCategory.Hom (V := SSet.{v}) a c : SSet.{v}) ⊗
          EnrichedCategory.Hom (V := SSet.{v}) c b)) (fun U => ⟨fun z => (nerve_path_empty h₁ U).false z.1⟩) _ _

lemma toData_f (F : EnrichedFunctor SSet.{v} (SimplicialThickening J) O) (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    (toData J O F).f a b h = (cubeIso h).inv ≫ F.map a b := rfl

/-! ### Operators: direct images -/

section Dir

variable {K : Type v} [LinearOrder K] (φ : J →o K)

/-- **The direct-image map on cubes** induced by a monotone map, `(Δ[1])^{(a, b)} → (Δ[1])^{(φa, φb)}`. -/
noncomputable def dir (a b : SimplicialThickening J) (h : a.as ≤ b.as) :
    Cube (Int a.as b.as) ⟶ Cube (Int (φ a.as) (φ b.as)) :=
  (cubeIso h).inv ≫ nerveMap (SimplicialThickening.functorMap φ a b) ≫ (cubeIso (φ.monotone h)).hom

open scoped Classical in
/-- **Direct images**: the coordinate `w'` of the image is `1` exactly when some coordinate `s` with
`φ s = w'` is `1`. -/
lemma dir_val (a b : SimplicialThickening J) (h : a.as ≤ b.as) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a.as b.as)).obj U)
    (w' : Int (φ a.as) (φ b.as)) (t : Fin (U.unop.len + 1)) :
    (stdSimplex.objEquiv (cv ((dir φ a b h).app U x) w')).toOrderHom t =
      if ∃ s : Int a.as b.as, φ s.1 = w'.1 ∧ (stdSimplex.objEquiv (cv x s)).toOrderHom t = 1 then 1 else 0 := by
  change (if w'.1 ∈ (φ '' (cubePath h {s | (stdSimplex.objEquiv (cv x s)).toOrderHom t = 1}).I) then (1 : Fin 2) else 0) = _
  congr 1
  apply propext
  constructor
  · rintro ⟨k, ((rfl | rfl) | ⟨s, hs, rfl⟩), hk⟩
    · exact absurd hk (ne_of_lt w'.2.1)
    · exact absurd hk (ne_of_gt w'.2.2)
    · exact ⟨s, hk, hs⟩
  · rintro ⟨s, hs, ht⟩
    exact ⟨s.1, Or.inr ⟨s, ht, rfl⟩, hs⟩

/-- **The data of an operator**: the cube maps of `F ∘ T(φ)` are the direct images followed by those of
`F`. -/
lemma toData_comp (F : EnrichedFunctor SSet.{v} (SimplicialThickening K) O) (a b : SimplicialThickening J)
    (h : a.as ≤ b.as) :
    (toData J O ((SimplicialThickening.functor φ).comp SSet.{v} F)).f a b h =
      dir φ a b h ≫ (toData K O F).f ⟨φ a.as⟩ ⟨φ b.as⟩ (φ.monotone h) := by
  change (cubeIso h).inv ≫ nerveMap (SimplicialThickening.functorMap φ a b) ≫ F.map _ _ =
    ((cubeIso h).inv ≫ nerveMap (SimplicialThickening.functorMap φ a b) ≫ (cubeIso (φ.monotone h)).hom) ≫
      (cubeIso (φ.monotone h)).inv ≫ F.map _ _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- **Cofaces at an interior vertex restrict to the negative face**: a coordinate outside the image is
`0`. -/
lemma dir_val_notMem (a b : SimplicialThickening J) (h : a.as ≤ b.as) {U : SimplexCategoryᵒᵖ}
    (x : (Cube (Int a.as b.as)).obj U) (w' : Int (φ a.as) (φ b.as)) (hw : ∀ s : J, φ s ≠ w'.1) :
    cv ((dir φ a b h).app U x) w' = cst 0 U := by
  apply stdSimplex.objEquiv.injective
  ext t : 3
  rw [dir_val, ite_eq_right (fun ⟨s, hs, _⟩ => hw s.1 hs)]
  rfl

/-- On coordinates in the image of an injective map, the direct image is the reindexing. -/
lemma dir_val_of_injective (hφ : Function.Injective φ) (a b : SimplicialThickening J) (h : a.as ≤ b.as)
    {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a.as b.as)).obj U) (s : Int a.as b.as) (w' : Int (φ a.as) (φ b.as))
    (hs : φ s.1 = w'.1) :
    cv ((dir φ a b h).app U x) w' = cv x s := by
  apply stdSimplex.objEquiv.injective
  ext t : 3
  rw [dir_val]
  by_cases h1 : (stdSimplex.objEquiv (cv x s)).toOrderHom t = 1
  · rw [ite_eq_left ⟨s, hs, h1⟩, h1]
  · rw [ite_eq_right]
    · exact (not_not.1 (mt (fin2_eq_one_iff _).1 h1)).symm
    · rintro ⟨s', hs', h2⟩
      have : s' = s := Subtype.ext (hφ (hs'.trans hs.symm))
      subst this
      exact h1 h2

/-- **Collapsed intervals give identities.** -/
lemma toData_collapsed (D : CubeData K O) (a b : SimplicialThickening K) (hab : a = b) (h : a.as ≤ b.as)
    {X : SSet.{v}} (g : X ⟶ Cube (Int a.as b.as)) :
    g ≫ D.f a b h = toUnit X ≫ eId SSet.{v} (D.x a) ≫ eqToHom (by rw [hab]) := by
  subst hab
  rw [D.f_id, ← Category.assoc, toUnit_unique (g ≫ toUnit _) (toUnit X), eqToHom_refl, Category.comp_id]

end Dir

end CubeNerve

end StableAdams.SectionedFibrationClassification
