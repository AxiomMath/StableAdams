module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.IntervalMaps

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

universe u v

variable {J : Type v} [LinearOrder J] {C : Type u} [EnrichedCategory SSet.{v} C]

/-- The two possible endpoint objects at each vertex of the mixed simplex. -/
def mayMixedVertex (colour : J →o Fin 2)
    (source target : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (a : J) : C :=
  if colour a = 0 then source.obj ⟨a⟩ else target.obj ⟨a⟩

theorem mayMixedVertex_source (colour : J →o Fin 2)
    (source target : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    {a : J} (h : colour a = 0) :
    mayMixedVertex colour source target a = source.obj ⟨a⟩ :=
  ite_eq_left h

theorem mayMixedVertex_target (colour : J →o Fin 2)
    (source target : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    {a : J} (h : colour a ≠ 0) :
    mayMixedVertex colour source target a = target.obj ⟨a⟩ :=
  ite_eq_right h

private theorem colour_target_of_le (colour : J →o Fin 2) {a b : J} (h : a ≤ b)
    (ha : colour a ≠ 0) : colour b ≠ 0 := by
  intro hb
  have hle := colour.monotone h
  rw [hb] at hle
  exact ha (le_antisymm hle (Fin.zero_le _))

/-- Only the crossing homs and their two composition laws need to be
supplied in addition to the two exact pure endpoint functors. -/
structure MayMixedPrismMaps (colour : J →o Fin 2)
    (source target : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) where
  crossing (a b : J) (ha : colour a = 0) (hb : colour b ≠ 0) :
    nerve (SimplicialThickening.Path a b) ⟶ (source.obj ⟨a⟩ ⟶[SSet.{v}] target.obj ⟨b⟩)
  comp_source (a b c : J) (hab : a ≤ b) (hbc : b ≤ c)
      (ha : colour a = 0) (hb : colour b = 0) (hc : colour c ≠ 0) :
    eComp SSet.{v} (SimplicialThickening.mk a) ⟨b⟩ ⟨c⟩ ≫ crossing a c ha hc =
      (source.map ⟨a⟩ ⟨b⟩ ⊗ₘ crossing b c hb hc) ≫
        eComp SSet.{v} (source.obj ⟨a⟩) (source.obj ⟨b⟩) (target.obj ⟨c⟩)
  comp_target (a b c : J) (hab : a ≤ b) (hbc : b ≤ c)
      (ha : colour a = 0) (hb : colour b ≠ 0) (hc : colour c ≠ 0) :
    eComp SSet.{v} (SimplicialThickening.mk a) ⟨b⟩ ⟨c⟩ ≫ crossing a c ha hc =
      (crossing a b ha hb ⊗ₘ target.map ⟨b⟩ ⟨c⟩) ≫
        eComp SSet.{v} (source.obj ⟨a⟩) (target.obj ⟨b⟩) (target.obj ⟨c⟩)

namespace MayMixedPrismMaps

variable {colour : J →o Fin 2}
variable {source target : EnrichedFunctor SSet.{v} (SimplicialThickening J) C}

private def castMap {K : SSet.{v}} {A B A' B' : C} (ha : A' = A) (hb : B' = B)
    (f : K ⟶ (A ⟶[SSet.{v}] B)) : K ⟶ (A' ⟶[SSet.{v}] B') :=
  f ≫ eqToHom (congrArg₂ (fun a b : C => a ⟶[SSet.{v}] b) ha.symm hb.symm)

private theorem castMap_heq {K : SSet.{v}} {A B A' B' : C} (ha : A' = A) (hb : B' = B)
    (f : K ⟶ (A ⟶[SSet.{v}] B)) : HEq (castMap ha hb f) f := by
  subst A' B'
  apply heq_of_eq
  simp only [castMap, eqToHom_refl, Category.comp_id]

variable (D : MayMixedPrismMaps colour source target)

/-- The prescribed pure map or crossing map at a comparable interval. -/
def intervalMap (a b : J) (h : a ≤ b) :
    nerve (SimplicialThickening.Path a b) ⟶
      (mayMixedVertex colour source target a ⟶[SSet.{v}] mayMixedVertex colour source target b) :=
  if ha : colour a = 0 then
    if hb : colour b = 0 then
      castMap (mayMixedVertex_source colour source target ha)
        (mayMixedVertex_source colour source target hb) (source.map ⟨a⟩ ⟨b⟩)
    else
      castMap (mayMixedVertex_source colour source target ha)
        (mayMixedVertex_target colour source target hb) (D.crossing a b ha hb)
  else
    castMap (mayMixedVertex_target colour source target ha)
      (mayMixedVertex_target colour source target (colour_target_of_le colour h ha))
      (target.map ⟨a⟩ ⟨b⟩)

theorem intervalMap_source {a b : J} (h : a ≤ b) (ha : colour a = 0) (hb : colour b = 0) :
    HEq (D.intervalMap a b h) (source.map ⟨a⟩ ⟨b⟩) := by
  unfold intervalMap
  rw [dite_eq_left ha, dite_eq_left hb]
  exact castMap_heq _ _ _

theorem intervalMap_target {a b : J} (h : a ≤ b) (ha : colour a ≠ 0) :
    HEq (D.intervalMap a b h) (target.map ⟨a⟩ ⟨b⟩) := by
  unfold intervalMap
  rw [dite_eq_right ha]
  exact castMap_heq _ _ _

theorem intervalMap_crossing {a b : J} (h : a ≤ b) (ha : colour a = 0) (hb : colour b ≠ 0) :
    HEq (D.intervalMap a b h) (D.crossing a b ha hb) := by
  unfold intervalMap
  rw [dite_eq_left ha, dite_eq_right hb]
  exact castMap_heq _ _ _

private theorem transport_id {K : SSet.{v}} (unit : 𝟙_ SSet.{v} ⟶ K) {A A' : C}
    (e : A = A') {f : K ⟶ (A ⟶[SSet.{v}] A)} {g : K ⟶ (A' ⟶[SSet.{v}] A')}
    (h : HEq f g) (law : unit ≫ g = eId SSet.{v} A') :
    unit ≫ f = eId SSet.{v} A := by
  subst A'
  exact (congrArg (unit ≫ ·) (eq_of_heq h)).trans law

private theorem transport_comp {K L M : SSet.{v}} (comp : K ⊗ L ⟶ M)
    {A B E A' B' E' : C} (ha : A = A') (hb : B = B') (he : E = E')
    {f : K ⟶ (A ⟶[SSet.{v}] B)} {g : L ⟶ (B ⟶[SSet.{v}] E)}
    {k : M ⟶ (A ⟶[SSet.{v}] E)}
    {f' : K ⟶ (A' ⟶[SSet.{v}] B')} {g' : L ⟶ (B' ⟶[SSet.{v}] E')}
    {k' : M ⟶ (A' ⟶[SSet.{v}] E')}
    (hf : HEq f f') (hg : HEq g g') (hk : HEq k k')
    (law : comp ≫ k' = (f' ⊗ₘ g') ≫ eComp SSet.{v} A' B' E') :
    comp ≫ k = (f ⊗ₘ g) ≫ eComp SSet.{v} A B E := by
  subst A' B' E'
  rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hk]
  exact law

/-- The pure homogeneous cases inherit the endpoint functor laws. The
other two cases are the supplied mixed compositions. -/
def toIntervalMaps : MayThickeningIntervalMaps (mayMixedVertex colour source target) where
  map := D.intervalMap
  map_id a := by
    by_cases ha : colour a = 0
    · exact transport_id _ (mayMixedVertex_source colour source target ha)
        (D.intervalMap_source le_rfl ha ha) (source.map_id ⟨a⟩)
    · exact transport_id _ (mayMixedVertex_target colour source target ha)
        (D.intervalMap_target le_rfl ha) (target.map_id ⟨a⟩)
  map_comp a b c hab hbc := by
    by_cases ha : colour a = 0
    · by_cases hb : colour b = 0
      · by_cases hc : colour c = 0
        · exact transport_comp _ (mayMixedVertex_source colour source target ha)
            (mayMixedVertex_source colour source target hb)
            (mayMixedVertex_source colour source target hc)
            (D.intervalMap_source hab ha hb) (D.intervalMap_source hbc hb hc)
            (D.intervalMap_source (hab.trans hbc) ha hc) (source.map_comp ⟨a⟩ ⟨b⟩ ⟨c⟩)
        · exact transport_comp _ (mayMixedVertex_source colour source target ha)
            (mayMixedVertex_source colour source target hb)
            (mayMixedVertex_target colour source target hc)
            (D.intervalMap_source hab ha hb) (D.intervalMap_crossing hbc hb hc)
            (D.intervalMap_crossing (hab.trans hbc) ha hc) (D.comp_source a b c hab hbc ha hb hc)
      · have hc := colour_target_of_le colour hbc hb
        exact transport_comp _ (mayMixedVertex_source colour source target ha)
          (mayMixedVertex_target colour source target hb)
          (mayMixedVertex_target colour source target hc)
          (D.intervalMap_crossing hab ha hb) (D.intervalMap_target hbc hb)
          (D.intervalMap_crossing (hab.trans hbc) ha hc) (D.comp_target a b c hab hbc ha hb hc)
    · have hb := colour_target_of_le colour hab ha
      have hc := colour_target_of_le colour hbc hb
      exact transport_comp _ (mayMixedVertex_target colour source target ha)
        (mayMixedVertex_target colour source target hb)
        (mayMixedVertex_target colour source target hc)
        (D.intervalMap_target hab ha) (D.intervalMap_target hbc hb)
        (D.intervalMap_target (hab.trans hbc) ha) (target.map_comp ⟨a⟩ ⟨b⟩ ⟨c⟩)

/-- The mixed enriched simplex has the prescribed ordinary and pure
action endpoints. -/
def toEnrichedFunctor : EnrichedFunctor SSet.{v} (SimplicialThickening J) C :=
  D.toIntervalMaps.toEnrichedFunctor

theorem toEnrichedFunctor_source (h : ∀ a, colour a = 0) :
    D.toEnrichedFunctor = source :=
  D.toIntervalMaps.toEnrichedFunctor_eq source
    (fun a => mayMixedVertex_source colour source target (h a))
    (fun a b hab => D.intervalMap_source hab (h a) (h b))

theorem toEnrichedFunctor_target (h : ∀ a, colour a ≠ 0) :
    D.toEnrichedFunctor = target :=
  D.toIntervalMaps.toEnrichedFunctor_eq target
    (fun a => mayMixedVertex_target colour source target (h a))
    (fun a _ hab => D.intervalMap_target hab (h a))

private theorem precomp_heq {X Y A B : SSet.{v}} (p : X ⟶ Y) (e : A = B)
    {f : Y ⟶ A} {g : Y ⟶ B} (h : HEq f g) : HEq (p ≫ f) (p ≫ g) := by
  subst B
  exact heq_of_eq (congrArg (p ≫ ·) (eq_of_heq h))

/-- Outer restriction reduces to restriction of the pure functors and
their genuinely mixed homs. -/
theorem toEnrichedFunctor_reindex {I : Type v} [LinearOrder I] (α : I →o J)
    {colour' : I →o Fin 2} {source' target' : EnrichedFunctor SSet.{v} (SimplicialThickening I) C}
    (E : MayMixedPrismMaps colour' source' target')
    (colour_eq : ∀ a, colour' a = colour (α a))
    (source_eq : source' = (SimplicialThickening.functor α).comp SSet.{v} source)
    (target_eq : target' = (SimplicialThickening.functor α).comp SSet.{v} target)
    (crossing_eq : ∀ (a b : I) (ha : colour' a = 0) (hb : colour' b ≠ 0),
      HEq (E.crossing a b ha hb) ((SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩ ≫
        D.crossing (α a) (α b) ((colour_eq a).symm.trans ha) (fun h => hb ((colour_eq b).trans h)))) :
    E.toEnrichedFunctor = (SimplicialThickening.functor α).comp SSet.{v} D.toEnrichedFunctor := by
  have colour_fun : colour' = colour.comp α := DFunLike.ext _ _ colour_eq
  subst colour' source' target'
  refine D.toIntervalMaps.toEnrichedFunctor_reindex_of_heq α E.toIntervalMaps (fun _ => rfl)
    fun a b hab => ?_
  let p := (SimplicialThickening.functor α).map ⟨a⟩ ⟨b⟩
  let vert := mayMixedVertex colour source target
  let pull := α.monotone hab
  by_cases ha : colour (α a) = 0
  · by_cases hb : colour (α b) = 0
    · have e : (source.obj ⟨α a⟩ ⟶[SSet.{v}] source.obj ⟨α b⟩) =
          (vert (α a) ⟶[SSet.{v}] vert (α b)) :=
        congrArg₂ (fun x y : C => x ⟶[SSet.{v}] y)
          (mayMixedVertex_source colour source target ha).symm
          (mayMixedVertex_source colour source target hb).symm
      exact (E.intervalMap_source hab ha hb).trans
        (precomp_heq p e (D.intervalMap_source pull ha hb).symm)
    · have e : (source.obj ⟨α a⟩ ⟶[SSet.{v}] target.obj ⟨α b⟩) =
          (vert (α a) ⟶[SSet.{v}] vert (α b)) :=
        congrArg₂ (fun x y : C => x ⟶[SSet.{v}] y)
          (mayMixedVertex_source colour source target ha).symm
          (mayMixedVertex_target colour source target hb).symm
      exact (E.intervalMap_crossing hab ha hb).trans ((crossing_eq a b ha hb).trans
        (precomp_heq p e (D.intervalMap_crossing pull ha hb).symm))
  · have hb := colour_target_of_le colour pull ha
    have e : (target.obj ⟨α a⟩ ⟶[SSet.{v}] target.obj ⟨α b⟩) =
        (vert (α a) ⟶[SSet.{v}] vert (α b)) :=
      congrArg₂ (fun x y : C => x ⟶[SSet.{v}] y)
        (mayMixedVertex_target colour source target ha).symm
        (mayMixedVertex_target colour source target hb).symm
    exact (E.intervalMap_target hab ha).trans
      (precomp_heq p e (D.intervalMap_target pull ha).symm)

end MayMixedPrismMaps

end StableAdams.EvenPicardSpectrum.MayRectification
