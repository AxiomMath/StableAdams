module

public import StableAdams.AlgebraicTopology.SimplicialNerve.OrdinaryNerveMap
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
import StableAdams.AlgebraicTopology.SimplicialCategory.PathObjectCategory
import StableAdams.AlgebraicTopology.SimplicialCategory.MappingComplexEdge
import StableAdams.AlgebraicTopology.SimplicialNerve.TrivialFibration
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits MonoidalCategory Simplicial Opposite MorphismProperty
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.EnrichedUnitSquares

universe u v w

variable {C : Type u} [Category.{w} C] [EnrichedOrdinaryCategory SSet.{v} C]

/-- The object of an enriched map square is a chosen comparison arrow. -/
structure Ob (L : C → C) (η : ∀ x, x ⟶ L x) where
  base : C

variable {L : C → C} {η : ∀ x, x ⟶ L x}

private abbrev raw (x y : Ob L η) := x.base ⟶[SSet.{v}] y.base
private abbrev reflected (x y : Ob L η) := L x.base ⟶[SSet.{v}] L y.base
private abbrev post (x y : Ob L η) := eHomWhiskerLeft SSet.{v} x.base (η y.base)
private abbrev pre (x y : Ob L η) := eHomWhiskerRight SSet.{v} (η x.base) (L y.base)

/-- A simplex of the hom is a raw family and a reflected family compatible
with the two comparison arrows. -/
def Hom (x y : Ob L η) : SSet.{v} := pullback (post x y) (pre x y)

private abbrev rawMap (x y : Ob L η) : Hom x y ⟶ raw x y := pullback.fst _ _
private abbrev reflectedMap (x y : Ob L η) : Hom x y ⟶ reflected x y := pullback.snd _ _

private theorem square_app {x y : Ob L η} (U : SimplexCategoryᵒᵖ) (z : (Hom x y).obj U) :
    (post x y).app U ((rawMap x y).app U z) =
      (pre x y).app U ((reflectedMap x y).app U z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := post x y) (g := pre x y)) U) z

private theorem comp_across_square {x y z : Ob L η} (U : SimplexCategoryᵒᵖ)
    (a : (Hom x y).obj U) (b : (Hom y z).obj U) :
    (post x z).app U ((eComp SSet.{v} x.base y.base z.base).app U
      ((rawMap x y).app U a, (rawMap y z).app U b)) =
    (pre x z).app U ((eComp SSet.{v} (L x.base) (L y.base) (L z.base)).app U
      ((reflectedMap x y).app U a, (reflectedMap y z).app U b)) := by
  let f := (rawMap x y).app U a
  let g := (rawMap y z).app U b
  let f' := (reflectedMap x y).app U a
  let g' := (reflectedMap y z).app U b
  change (post x z).app U ((eComp SSet.{v} x.base y.base z.base).app U (f, g)) =
    (pre x z).app U ((eComp SSet.{v} (L x.base) (L y.base) (L z.base)).app U (f', g'))
  have h₁ := congrArg (fun m => m.app U (show (raw x y ⊗ raw y z).obj U from (f, g)))
    (eComp_eHomWhiskerLeft SSet.{v} x.base y.base (η z.base))
  have h₂ := congrArg (fun m => m.app U (show (reflected x y ⊗ reflected y z).obj U from (f', g')))
    (eComp_eHomWhiskerRight SSet.{v} (η x.base) (L y.base) (L z.base))
  have middle :
      (eComp SSet.{v} x.base y.base (L z.base)).app U (f, (pre y z).app U g') =
        (eComp SSet.{v} x.base (L y.base) (L z.base)).app U ((post x y).app U f, g') :=
    (comp_assoc_app f ((eHomEquiv SSet.{v} (η y.base)).app U PUnit.unit) g').symm
  calc
    _ = (eComp SSet.{v} x.base y.base (L z.base)).app U (f, (post y z).app U g) := h₁
    _ = (eComp SSet.{v} x.base y.base (L z.base)).app U (f, (pre y z).app U g') :=
      congrArg (fun q => (eComp SSet.{v} x.base y.base (L z.base)).app U (f, q)) (square_app U b)
    _ = (eComp SSet.{v} x.base (L y.base) (L z.base)).app U ((post x y).app U f, g') := middle
    _ = (eComp SSet.{v} x.base (L y.base) (L z.base)).app U ((pre x y).app U f', g') :=
      congrArg (fun q => (eComp SSet.{v} x.base (L y.base) (L z.base)).app U (q, g')) (square_app U a)
    _ = _ := h₂.symm

private def squareId (x : Ob L η) : 𝟙_ SSet.{v} ⟶ Hom x x :=
  pullback.lift (eId SSet.{v} x.base) (eId SSet.{v} (L x.base)) (by
    apply NatTrans.ext
    funext U
    exact ConcreteCategory.hom_ext _ _ fun t => by
      let z := (eHomEquiv SSet.{v} (η x.base)).app U PUnit.unit
      exact (id_comp_app z t).trans (comp_id_app z t).symm)

private def squareComp (x y z : Ob L η) : Hom x y ⊗ Hom y z ⟶ Hom x z :=
  pullback.lift
    ((rawMap x y ⊗ₘ rawMap y z) ≫ eComp SSet.{v} x.base y.base z.base)
    ((reflectedMap x y ⊗ₘ reflectedMap y z) ≫ eComp SSet.{v} (L x.base) (L y.base) (L z.base))
    (by
      apply NatTrans.ext
      funext U
      exact ConcreteCategory.hom_ext _ _ fun ⟨a, b⟩ => comp_across_square U a b)

private theorem squareComp_raw (x y z : Ob L η) :
    squareComp x y z ≫ rawMap x z =
      (rawMap x y ⊗ₘ rawMap y z) ≫ eComp SSet.{v} x.base y.base z.base :=
  pullback.lift_fst _ _ _

private theorem squareComp_reflected (x y z : Ob L η) :
    squareComp x y z ≫ reflectedMap x z =
      (reflectedMap x y ⊗ₘ reflectedMap y z) ≫ eComp SSet.{v} (L x.base) (L y.base) (L z.base) :=
  pullback.lift_snd _ _ _

private theorem squareId_raw (x : Ob L η) :
    squareId x ≫ rawMap x x = eId SSet.{v} x.base := pullback.lift_fst _ _ _

private theorem squareId_reflected (x : Ob L η) :
    squareId x ≫ reflectedMap x x = eId SSet.{v} (L x.base) := pullback.lift_snd _ _ _

private theorem squareComp_raw_app (x y z : Ob L η) (U : SimplexCategoryᵒᵖ)
    (a : (Hom x y).obj U) (b : (Hom y z).obj U) :
    (rawMap x z).app U ((squareComp x y z).app U (a, b)) =
      (eComp SSet.{v} x.base y.base z.base).app U ((rawMap x y).app U a, (rawMap y z).app U b) :=
  congrArg (fun m => m.app U (show (Hom x y ⊗ Hom y z).obj U from (a, b))) (squareComp_raw x y z)

private theorem squareComp_reflected_app (x y z : Ob L η) (U : SimplexCategoryᵒᵖ)
    (a : (Hom x y).obj U) (b : (Hom y z).obj U) :
    (reflectedMap x z).app U ((squareComp x y z).app U (a, b)) =
      (eComp SSet.{v} (L x.base) (L y.base) (L z.base)).app U
        ((reflectedMap x y).app U a, (reflectedMap y z).app U b) :=
  congrArg (fun m => m.app U (show (Hom x y ⊗ Hom y z).obj U from (a, b))) (squareComp_reflected x y z)

private theorem squareId_raw_app (x : Ob L η) (U : SimplexCategoryᵒᵖ)
    (t : (𝟙_ SSet.{v}).obj U) :
    (rawMap x x).app U ((squareId x).app U t) = (eId SSet.{v} x.base).app U t :=
  congrArg (fun m => m.app U t) (squareId_raw x)

private theorem squareId_reflected_app (x : Ob L η) (U : SimplexCategoryᵒᵖ)
    (t : (𝟙_ SSet.{v}).obj U) :
    (reflectedMap x x).app U ((squareId x).app U t) = (eId SSet.{v} (L x.base)).app U t :=
  congrArg (fun m => m.app U t) (squareId_reflected x)

instance : EnrichedCategory SSet.{v} (Ob L η) where
  Hom := Hom
  id := squareId
  comp := squareComp
  id_comp x y := by
    apply pullback.hom_ext
    · apply NatTrans.ext
      funext U
      refine ConcreteCategory.hom_ext _ _ fun a => ?_
      change (rawMap x y).app U ((squareComp x x y).app U ((squareId x).app U PUnit.unit, a)) =
        (rawMap x y).app U a
      rw [squareComp_raw_app, squareId_raw_app]
      exact id_comp_app _ _
    · apply NatTrans.ext
      funext U
      refine ConcreteCategory.hom_ext _ _ fun a => ?_
      change (reflectedMap x y).app U ((squareComp x x y).app U ((squareId x).app U PUnit.unit, a)) =
        (reflectedMap x y).app U a
      rw [squareComp_reflected_app, squareId_reflected_app]
      exact id_comp_app _ _
  comp_id x y := by
    apply pullback.hom_ext
    · apply NatTrans.ext
      funext U
      refine ConcreteCategory.hom_ext _ _ fun a => ?_
      change (rawMap x y).app U ((squareComp x y y).app U (a, (squareId y).app U PUnit.unit)) =
        (rawMap x y).app U a
      rw [squareComp_raw_app, squareId_raw_app]
      exact comp_id_app _ _
    · apply NatTrans.ext
      funext U
      refine ConcreteCategory.hom_ext _ _ fun a => ?_
      change (reflectedMap x y).app U ((squareComp x y y).app U (a, (squareId y).app U PUnit.unit)) =
        (reflectedMap x y).app U a
      rw [squareComp_reflected_app, squareId_reflected_app]
      exact comp_id_app _ _
  assoc x y z w := by
    apply pullback.hom_ext
    · apply NatTrans.ext
      funext U
      refine ConcreteCategory.hom_ext _ _ fun ⟨a, b, c⟩ => ?_
      change (rawMap x w).app U ((squareComp x z w).app U ((squareComp x y z).app U (a, b), c)) =
        (rawMap x w).app U ((squareComp x y w).app U (a, (squareComp y z w).app U (b, c)))
      rw [squareComp_raw_app, squareComp_raw_app, squareComp_raw_app, squareComp_raw_app]
      exact comp_assoc_app _ _ _
    · apply NatTrans.ext
      funext U
      refine ConcreteCategory.hom_ext _ _ fun ⟨a, b, c⟩ => ?_
      change (reflectedMap x w).app U ((squareComp x z w).app U ((squareComp x y z).app U (a, b), c)) =
        (reflectedMap x w).app U ((squareComp x y w).app U (a, (squareComp y z w).app U (b, c)))
      rw [squareComp_reflected_app, squareComp_reflected_app, squareComp_reflected_app, squareComp_reflected_app]
      exact comp_assoc_app _ _ _

/-- Forget the reflected side of a compatible family. -/
def projectRaw : EnrichedFunctor SSet.{v} (Ob L η) C where
  obj := Ob.base
  map := rawMap
  map_id := squareId_raw
  map_comp := squareComp_raw

/-- Forget the raw side of a compatible family. -/
def projectReflected : EnrichedFunctor SSet.{v} (Ob L η) C where
  obj x := L x.base
  map := reflectedMap
  map_id := squareId_reflected
  map_comp := squareComp_reflected

/-- A hom of the raw projection inherits the lifting property by base change. -/
theorem projectRaw_map_rlp
    (h : ∀ x y : C, (monomorphisms SSet.{v}).rlp (eHomWhiskerRight SSet.{v} (η x) (L y)))
    (x y : Ob L η) : (monomorphisms SSet.{v}).rlp (projectRaw.map x y) := by
  change (monomorphisms SSet.{v}).rlp (rawMap x y)
  exact MorphismProperty.pullback_fst (post x y) (pre x y) (h x.base y.base)

/-- Since raw object labels are retained, homwise lifts give lifts of
coherent diagrams with prescribed boundary. -/
theorem projectRaw_coherentNerve_rlp
    (h : ∀ x y : C, (monomorphisms SSet.{v}).rlp (eHomWhiskerRight SSet.{v} (η x) (L y))) :
    (monomorphisms SSet.{max u v}).rlp
      (DiscreteHc.hcMap (projectRaw (L := L) (η := η))) :=
  CoherentNerveTrivialFibration.CohBd.hcMap_rlp_mono _ (fun x => ⟨⟨x⟩, by change x = x; rfl⟩) (projectRaw_map_rlp h)

section Ordinary

variable {C : Type u} [Category.{v} C] [EnrichedOrdinaryCategory SSet.{v} C]
variable {F : C ⥤ C} (τ : 𝟭 C ⟶ F)

private abbrev ordinaryObj (x : C) : Ob F.obj τ.app := ⟨x⟩

private def ordinaryArrow {x y : C} (f : x ⟶ y) :
    𝟙_ SSet.{v} ⟶ Hom (ordinaryObj τ x) (ordinaryObj τ y) :=
  pullback.lift (eHomEquiv SSet.{v} f) (eHomEquiv SSet.{v} (F.map f)) (by
    change eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} x (τ.app y) =
      eHomEquiv SSet.{v} (F.map f) ≫ eHomWhiskerRight SSet.{v} (τ.app x) (F.obj y)
    rw [MappingComplexComponents.eHomEquiv_comp_whiskerLeft, MappingComplexComponents.eHomEquiv_comp_whiskerRight]
    exact congrArg (eHomEquiv SSet.{v}) (τ.naturality f))

/-- The ordinary naturality squares give a strict lift of an ordinary chain. -/
def ordinaryLift : C ⥤ ForgetEnrichment SSet.{v} (Ob F.obj τ.app) where
  obj x := ForgetEnrichment.of _ (ordinaryObj τ x)
  map f := ForgetEnrichment.homOf _ (ordinaryArrow τ f)
  map_id x := by
    change ordinaryArrow τ (𝟙 x) = ForgetEnrichment.homTo SSet.{v} (𝟙 (ForgetEnrichment.of _
      (ordinaryObj τ x)))
    rw [ForgetEnrichment.homTo_id]
    change ordinaryArrow τ (𝟙 x) = squareId (ordinaryObj τ x)
    apply pullback.hom_ext
    · change ordinaryArrow τ (𝟙 x) ≫ rawMap _ _ = squareId (ordinaryObj τ x) ≫ rawMap _ _
      rw [show ordinaryArrow τ (𝟙 x) ≫ rawMap (ordinaryObj τ x) (ordinaryObj τ x) =
          eHomEquiv SSet.{v} (𝟙 x) from pullback.lift_fst _ _ _,
        eHomEquiv_id]
      exact (squareId_raw (ordinaryObj τ x)).symm
    · change ordinaryArrow τ (𝟙 x) ≫ reflectedMap _ _ =
        squareId (ordinaryObj τ x) ≫ reflectedMap _ _
      rw [show ordinaryArrow τ (𝟙 x) ≫ reflectedMap (ordinaryObj τ x) (ordinaryObj τ x) =
          eHomEquiv SSet.{v} (F.map (𝟙 x)) from pullback.lift_snd _ _ _,
        F.map_id, eHomEquiv_id]
      exact (squareId_reflected (ordinaryObj τ x)).symm
  map_comp {x y z} f g := by
    apply pullback.hom_ext
    · change ordinaryArrow τ (f ≫ g) ≫ rawMap _ _ =
        ((λ_ (𝟙_ SSet.{v})).inv ≫ (ordinaryArrow τ f ⊗ₘ ordinaryArrow τ g) ≫
          squareComp _ _ _) ≫ rawMap _ _
      rw [show ordinaryArrow τ (f ≫ g) ≫ rawMap _ _ = eHomEquiv SSet.{v} (f ≫ g) from
          pullback.lift_fst _ _ _, Category.assoc, Category.assoc, squareComp_raw,
          ← Category.assoc (ordinaryArrow τ f ⊗ₘ ordinaryArrow τ g), tensorHom_comp_tensorHom]
      rw [show ordinaryArrow τ f ≫ rawMap _ _ = eHomEquiv SSet.{v} f from
          pullback.lift_fst _ _ _,
        show ordinaryArrow τ g ≫ rawMap _ _ = eHomEquiv SSet.{v} g from pullback.lift_fst _ _ _]
      exact eHomEquiv_comp SSet.{v} f g
    · change ordinaryArrow τ (f ≫ g) ≫ reflectedMap _ _ =
        ((λ_ (𝟙_ SSet.{v})).inv ≫ (ordinaryArrow τ f ⊗ₘ ordinaryArrow τ g) ≫
          squareComp _ _ _) ≫ reflectedMap _ _
      rw [show ordinaryArrow τ (f ≫ g) ≫ reflectedMap _ _ = eHomEquiv SSet.{v} (F.map (f ≫ g)) from
          pullback.lift_snd _ _ _, Category.assoc, Category.assoc, squareComp_reflected,
          ← Category.assoc (ordinaryArrow τ f ⊗ₘ ordinaryArrow τ g), tensorHom_comp_tensorHom]
      rw [show ordinaryArrow τ f ≫ reflectedMap _ _ = eHomEquiv SSet.{v} (F.map f) from
          pullback.lift_snd _ _ _,
        show ordinaryArrow τ g ≫ reflectedMap _ _ = eHomEquiv SSet.{v} (F.map g) from
          pullback.lift_snd _ _ _, F.map_comp]
      exact eHomEquiv_comp SSet.{v} (F.map f) (F.map g)

theorem ordinaryLift_raw {x y : C} (f : x ⟶ y) :
    ForgetEnrichment.homTo SSet.{v} ((ordinaryLift τ).map f) ≫
      projectRaw.map (ordinaryObj τ x) (ordinaryObj τ y) = eHomEquiv SSet.{v} f :=
  pullback.lift_fst _ _ _

theorem ordinaryLift_reflected {x y : C} (f : x ⟶ y) :
    ForgetEnrichment.homTo SSet.{v} ((ordinaryLift τ).map f) ≫
      projectReflected.map (ordinaryObj τ x) (ordinaryObj τ y) = eHomEquiv SSet.{v} (F.map f) :=
  pullback.lift_snd _ _ _

end Ordinary

section Nerve

open CartesianMonoidalCategory

variable {A B D : Type u} [Category.{v} A]
  [Category.{v} B] [SimplicialCategory B] [Category.{v} D] [SimplicialCategory D]

/-- A strict comparison of vertices extends to the ordinary-to-coherent nerve
comparison when the two ordinary functors have the same projected objects. -/
theorem nerve_projection (H : A ⥤ B) (E : EnrichedFunctor SSet.{v} B D) (G : A ⥤ D)
    (obj_eq : ∀ x, E.obj (H.obj x) = G.obj x)
    (map_eq : ∀ {x y} (f : x ⟶ y),
      eHomEquiv SSet.{v} (H.map f) ≫ E.map (H.obj x) (H.obj y) ≫
        eqToHom (congrArg₂ (SimplicialCategory.sHom (C := D)) (obj_eq x) (obj_eq y)) =
      eHomEquiv SSet.{v} (G.map f)) :
    nerveMap H ≫ MappingComplexComponents.nerveToCoherent B ≫ DiscreteHc.hcMap E =
      nerveMap G ≫ MappingComplexComponents.nerveToCoherent D := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change (MappingComplexComponents.chainFunctor (MappingComplexComponents.uliftChain (x ⋙ H))).comp SSet.{v} E =
    MappingComplexComponents.chainFunctor (MappingComplexComponents.uliftChain (x ⋙ G))
  refine EnrichedFunctor.ext _ (fun i => obj_eq ((MappingComplexComponents.uliftChain x).obj i.as)) fun i j => ?_
  change (MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain (x ⋙ H)) i j ≫ E.map _ _) ≫
    eqToHom (congrArg₂ (SimplicialCategory.sHom (C := D))
      (obj_eq ((MappingComplexComponents.uliftChain x).obj i.as)) (obj_eq ((MappingComplexComponents.uliftChain x).obj j.as))) =
      MappingComplexComponents.chainMap (MappingComplexComponents.uliftChain (x ⋙ G)) i j
  by_cases h : i.as ≤ j.as
  · rw [MappingComplexComponents.chainMap_of_le _ h, MappingComplexComponents.chainMap_of_le _ h, Category.assoc,
      Category.assoc]
    exact congrArg (toUnit _ ≫ ·) (map_eq ((MappingComplexComponents.uliftChain x).map (homOfLE h)))
  · exact MappingComplexComponents.hom_ext_of_not_le h _ _

end Nerve

section Ordinary

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {F : C ⥤ C} (τ : 𝟭 C ⟶ F)

/-- Projecting the lifted coherent chain reads its original ordinary arrows. -/
theorem ordinaryLift_nerve_raw :
    nerveMap (ordinaryLift τ) ≫ MappingComplexComponents.nerveToCoherent _ ≫ DiscreteHc.hcMap (projectRaw (η := τ.app)) =
      MappingComplexComponents.nerveToCoherent C := by
  have h := nerve_projection (ordinaryLift τ) (projectRaw (η := τ.app)) (𝟭 C) (fun _ => rfl) (by
    intro x y f
    exact (Category.assoc _ _ _).symm.trans ((Category.comp_id _).trans (ordinaryLift_raw τ f)))
  refine h.trans ?_
  exact (congrArg (· ≫ MappingComplexComponents.nerveToCoherent C) (nerveFunctor.map_id (Cat.of C))).trans
    (Category.id_comp _)

end Ordinary

end StableAdams.SectionedFibrationClassification.EnrichedUnitSquares
