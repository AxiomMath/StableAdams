module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.TrivialFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.SimplicialSet.MappingComplex.MappingPathFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The path-object simplicial category of an enriched functor

For an `SSet.{w}`-enriched functor `E : A ⥤ B`, `PC E` has the objects of `A` and hom objects the
mapping path objects `P(x, y) = E_{E(x,y)} = A(x, y) ×_{B, e₁} B(Ex, Ey)^{Δ[1]}`
(`StableAdams.SectionedFibrationClassification.FunComplex.mapPath`), with composition `(a, h) ∘ (a', h') = (a ∘ a', h ∘ h')`
(pointwise composition of paths) and identities `(1, const 1)`. There are enriched functors

* `pA E : PC E ⥤ A`, `(a, h) ↦ a` (identity on objects);
* `pQ E : PC E ⥤ B`, `(a, h) ↦ h(0)` (`E` on objects);
* `pS E : A ⥤ PC E`, `a ↦ (a, const (E a))`, with `pS ⋙ pA = 1`, `pS ⋙ pQ = E` (strictly).

If every `A(x, y)`, `B(Ex, Ey)` is Kan and every `E_{x,y}` is a weak equivalence, every hom map of
`pQ E` lifts against all monomorphisms (`pQ_map_rlp`); if moreover `E` is bijective on objects,
`N_hc(pQ E)` lifts against all monomorphisms (`hc_pQ_rlp`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe w u₁

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.FunComplex

/-! ### Paths: constants and pointwise composition -/

section Paths

variable {X Y Z : SSet.{w}}

/-- The constant-path map `X ⟶ X^{Δ[1]}`. -/
def cpM (X : SSet.{w}) : X ⟶ pathObj X where
  app U := ↾fun x => constPath x
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun x => (constPath_natural θ x).symm

lemma cpM_eval (X : SSet.{w}) (i : Fin 2) : cpM X ≫ eval X i = 𝟙 X := by
  ext U x
  exact eval_constPath i x

/-- The value of pointwise path composition on a pair of simplices. -/
def pCompApp (c : X ⊗ Y ⟶ Z) (U : SimplexCategoryᵒᵖ) (h : (pathObj X).obj U)
    (h' : (pathObj Y).obj U) : (pathObj Z).obj U :=
  (lift (show Δ[1] ⊗ stdSimplex.obj U.unop ⟶ X from h)
    (show Δ[1] ⊗ stdSimplex.obj U.unop ⟶ Y from h') ≫ c : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ Z)

lemma pCompApp_nat (c : X ⊗ Y ⟶ Z) {U V : SimplexCategoryᵒᵖ} (θ : U ⟶ V) (h : (pathObj X).obj U)
    (h' : (pathObj Y).obj U) :
    pCompApp c V ((pathObj X).map θ h) ((pathObj Y).map θ h') =
      (pathObj Z).map θ (pCompApp c U h h') := by
  rw [mapObj_map, mapObj_map, mapObj_map]
  unfold pCompApp
  rw [← Category.assoc, comp_lift]

/-- Pointwise composition of paths along `c : X ⊗ Y ⟶ Z`. -/
def pComp (c : X ⊗ Y ⟶ Z) : pathObj X ⊗ pathObj Y ⟶ pathObj Z where
  app U := ↾fun hh => pCompApp c U hh.1 hh.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun hh => pCompApp_nat c θ hh.1 hh.2

lemma pComp_app (c : X ⊗ Y ⟶ Z) {U : SimplexCategoryᵒᵖ} (h : (pathObj X).obj U)
    (h' : (pathObj Y).obj U) :
    (pComp c).app U (h, h') = pCompApp c U h h' := rfl

lemma pComp_eval (c : X ⊗ Y ⟶ Z) (i : Fin 2) :
    pComp c ≫ eval Z i = (eval X i ⊗ₘ eval Y i) ≫ c := by
  ext U ⟨h, h'⟩
  rfl

end Paths

/-! ### The path category -/

variable {A : Type u₁} {B : Type u₁} [EnrichedCategory SSet.{w} A] [EnrichedCategory SSet.{w} B]
  (E : EnrichedFunctor SSet.{w} A B)

/-- **The objects of the path category** (those of `A`). -/
def PC (_E : EnrichedFunctor SSet.{w} A B) : Type u₁ := A

/-- The object of `PC E` given by an object of `A`. -/
def PC.of (a : A) : PC E := a

/-- The object of `A` underlying an object of `PC E`. -/
def PC.as (x : PC E) : A := x

variable {E}

/-- The hom object `P(x, y) = A(x, y) ×_{B, e₁} B(Ex, Ey)^{Δ[1]}`. -/
abbrev pHom (x y : PC E) : SSet.{w} := mapPath (E.map (PC.as E x) (PC.as E y))

/-- The composition of the path category. -/
def pCompP (x y z : PC E) : pHom x y ⊗ pHom y z ⟶ pHom x z :=
  mapPathLift _ ((mapPathH _ ⊗ₘ mapPathH _) ≫ pComp (eComp SSet.{w} _ _ _))
    ((mapPathP _ ⊗ₘ mapPathP _) ≫ eComp SSet.{w} (PC.as E x) (PC.as E y) (PC.as E z)) (by
      rw [Category.assoc, pComp_eval, ← Category.assoc, tensorHom_comp_tensorHom, mapPath_w, mapPath_w,
        ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc, E.map_comp])

/-- The identity of the path category. -/
def pIdP (x : PC E) : 𝟙_ SSet.{w} ⟶ pHom x x :=
  mapPathLift _ (eId SSet.{w} (E.obj (PC.as E x)) ≫ cpM _) (eId SSet.{w} (PC.as E x)) (by
    rw [Category.assoc, cpM_eval, Category.comp_id, E.map_id])

lemma pCompP_app {x y z : PC E} {U : SimplexCategoryᵒᵖ} (p : (pHom x y).obj U)
    (p' : (pHom y z).obj U) :
    ((pCompP x y z).app U (p, p')).1 =
      ((eComp SSet.{w} (PC.as E x) (PC.as E y) (PC.as E z)).app U (p.1.1, p'.1.1),
        lift (p.1.2 : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ _) p'.1.2 ≫ eComp SSet.{w} _ _ _) := rfl

/-! #### Elementwise forms of the axioms -/

section Elt

variable {C : Type*} [EnrichedCategory SSet.{w} C]

lemma comp_assoc_app {a b c d : C} {U : SimplexCategoryᵒᵖ} (f : (a ⟶[SSet.{w}] b).obj U)
    (g : (b ⟶[SSet.{w}] c).obj U) (h : (c ⟶[SSet.{w}] d).obj U) :
    (eComp SSet.{w} a c d).app U ((eComp SSet.{w} a b c).app U (f, g), h) =
      (eComp SSet.{w} a b d).app U (f, (eComp SSet.{w} b c d).app U (g, h)) :=
  congrArg (fun F => F.app U (show ((a ⟶[SSet.{w}] b) ⊗ ((b ⟶[SSet.{w}] c) ⊗
    (c ⟶[SSet.{w}] d))).obj U from (f, (g, h)))) (e_assoc SSet.{w} a b c d)

lemma id_comp_app {a b : C} {U : SimplexCategoryᵒᵖ} (f : (a ⟶[SSet.{w}] b).obj U)
    (t : (𝟙_ SSet.{w}).obj U) :
    (eComp SSet.{w} a a b).app U ((eId SSet.{w} a).app U t, f) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_id_comp SSet.{w} a b) U) f

lemma comp_id_app {a b : C} {U : SimplexCategoryᵒᵖ} (f : (a ⟶[SSet.{w}] b).obj U)
    (t : (𝟙_ SSet.{w}).obj U) :
    (eComp SSet.{w} a b b).app U (f, (eId SSet.{w} b).app U t) = f :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (e_comp_id SSet.{w} a b) U) f

/-- Pointwise associativity of path composition. -/
lemma pcomp_assoc {a b c d : C} {L : SSet.{w}} (f : L ⟶ (a ⟶[SSet.{w}] b))
    (g : L ⟶ (b ⟶[SSet.{w}] c)) (h : L ⟶ (c ⟶[SSet.{w}] d)) :
    lift (lift f g ≫ eComp SSet.{w} a b c) h ≫ eComp SSet.{w} a c d =
      lift f (lift g h ≫ eComp SSet.{w} b c d) ≫ eComp SSet.{w} a b d := by
  ext U t
  exact comp_assoc_app _ _ _

lemma pcomp_id_left {a b : C} {L : SSet.{w}} (f : L ⟶ (a ⟶[SSet.{w}] b)) :
    lift (toUnit L ≫ eId SSet.{w} a) f ≫ eComp SSet.{w} a a b = f := by
  ext U t
  exact id_comp_app _ _

lemma pcomp_id_right {a b : C} {L : SSet.{w}} (f : L ⟶ (a ⟶[SSet.{w}] b)) :
    lift f (toUnit L ≫ eId SSet.{w} b) ≫ eComp SSet.{w} a b b = f := by
  ext U t
  exact comp_id_app _ _

end Elt

lemma yE_lift {n : SimplexCategory} {X Y : SSet.{w}} (f : stdSimplex.obj n ⟶ X)
    (g : stdSimplex.obj n ⟶ Y) :
    SSet.yonedaEquiv (lift f g) = (SSet.yonedaEquiv f, SSet.yonedaEquiv g) := rfl

lemma constPath_eq {Z : SSet.{w}} {U : SimplexCategoryᵒᵖ} (z : Z.obj U) :
    (constPath z : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ Z) = snd _ _ ≫ SSet.yonedaEquiv.symm z := rfl

lemma yoneda_id_unit {a : B} {U : SimplexCategoryᵒᵖ} (t : (𝟙_ SSet.{w}).obj U) :
    SSet.yonedaEquiv.symm ((eId SSet.{w} a).app U t) =
      toUnit (stdSimplex.obj U.unop) ≫ eId SSet.{w} a := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
  congr 1

lemma pmk_ext {x y : PC E} {U : SimplexCategoryᵒᵖ} {p p' : (pHom x y).obj U}
    (h1 : p.1.1 = p'.1.1) (h2 : (p.1.2 : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ _) = p'.1.2) : p = p' :=
  Subtype.ext (Prod.ext h1 h2)

/-- **The path-object simplicial category.** -/
instance pathEnriched : EnrichedCategory SSet.{w} (PC E) where
  Hom := pHom
  id := pIdP
  comp := pCompP
  id_comp x y := by
    ext U ⟨⟨a, h⟩, ha⟩
    refine pmk_ext ?_ ?_
    · exact id_comp_app a _
    · change lift (constPath ((eId SSet.{w} (E.obj (PC.as E x))).app U _)) h ≫ eComp SSet.{w} _ _ _ = h
      rw [constPath_eq, yoneda_id_unit, ← Category.assoc,
        show snd _ _ ≫ toUnit (stdSimplex.obj U.unop) = toUnit _ from toUnit_unique _ _]
      exact pcomp_id_left (L := Δ[1] ⊗ stdSimplex.obj U.unop) h
  comp_id x y := by
    ext U ⟨⟨a, h⟩, ha⟩
    refine pmk_ext ?_ ?_
    · exact comp_id_app a _
    · change lift h (constPath ((eId SSet.{w} (E.obj (PC.as E y))).app U _)) ≫ eComp SSet.{w} _ _ _ = h
      rw [constPath_eq, yoneda_id_unit, ← Category.assoc,
        show snd _ _ ≫ toUnit (stdSimplex.obj U.unop) = toUnit _ from toUnit_unique _ _]
      exact pcomp_id_right (L := Δ[1] ⊗ stdSimplex.obj U.unop) h
  assoc w x y z := by
    ext U ⟨⟨p, p'⟩, p''⟩
    refine pmk_ext ?_ ?_
    · exact comp_assoc_app _ _ _
    · exact pcomp_assoc _ _ _

lemma pHom_eq (x y : PC E) : (x ⟶[SSet.{w}] y) = pHom x y := rfl

/-! ### The three enriched functors -/

variable (E)

/-- **`pA : PC E ⥤ A`**, `(a, h) ↦ a`. -/
def pA : EnrichedFunctor SSet.{w} (PC E) A where
  obj x := PC.as E x
  map x y := mapPathP (E.map (PC.as E x) (PC.as E y))
  map_id x := rfl
  map_comp x y z := rfl

/-- **`pQ : PC E ⥤ B`**, `(a, h) ↦ h(0)`. -/
def pQ : EnrichedFunctor SSet.{w} (PC E) B where
  obj x := E.obj (PC.as E x)
  map x y := mapPathQ (E.map (PC.as E x) (PC.as E y))
  map_id x := by
    change (pIdP x ≫ mapPathH _) ≫ eval _ 0 = _
    change (eId SSet.{w} (E.obj (PC.as E x)) ≫ cpM _) ≫ eval _ 0 = _
    rw [Category.assoc, cpM_eval, Category.comp_id]
  map_comp x y z := by
    change (pCompP x y z ≫ mapPathH _) ≫ eval _ 0 = _
    change (((mapPathH _ ⊗ₘ mapPathH _) ≫ pComp (eComp SSet.{w} _ _ _)) ≫ eval _ 0) = _
    rw [Category.assoc, pComp_eval, ← Category.assoc, tensorHom_comp_tensorHom]
    rfl

/-- **`pS : A ⥤ PC E`**, `a ↦ (a, const (E a))`. -/
def pS : EnrichedFunctor SSet.{w} A (PC E) where
  obj a := PC.of E a
  map x y := mapPathS (E.map x y)
  map_id x := by
    ext U t
    refine pmk_ext (E := E) (x := PC.of E x) (y := PC.of E x) rfl ?_
    change constPath ((E.map x x).app U ((eId SSet.{w} x).app U t)) =
      constPath ((eId SSet.{w} (E.obj x)).app U t)
    congr 1
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (E.map_id x) U) t
  map_comp x y z := by
    ext U ⟨a, b⟩
    refine pmk_ext (E := E) (x := PC.of E x) (y := PC.of E z) rfl ?_
    change constPath ((E.map x z).app U ((eComp SSet.{w} x y z).app U (a, b))) =
      lift (constPath ((E.map x y).app U a) : Δ[1] ⊗ stdSimplex.obj U.unop ⟶ _)
        (constPath ((E.map y z).app U b)) ≫ eComp SSet.{w} _ _ _
    have hc : (E.map x z).app U ((eComp SSet.{w} x y z).app U (a, b)) =
        (eComp SSet.{w} (E.obj x) (E.obj y) (E.obj z)).app U ((E.map x y).app U a, (E.map y z).app U b) :=
      congrArg (fun F => F.app U (show ((x ⟶[SSet.{w}] y) ⊗ (y ⟶[SSet.{w}] z)).obj U from (a, b)))
        (E.map_comp x y z)
    rw [hc, constPath_eq, constPath_eq, constPath_eq, ← comp_lift, Category.assoc]
    refine congrArg (snd _ _ ≫ ·) ?_
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, yE_lift, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]

lemma pS_pA : (pS E).comp SSet.{w} (pA E) = EnrichedFunctor.id SSet.{w} A := rfl

lemma pS_pQ_obj (a : A) : (pQ E).obj ((pS E).obj a) = E.obj a := rfl

lemma pS_pQ_map (x y : A) : (pS E).map x y ≫ (pQ E).map _ _ = E.map x y :=
  mapPathS_Q (E.map x y)

/-! ### Homwise trivial fibration -/

open HomotopicalAlgebra SSet.modelCategoryQuillen

/-- **Every hom map of `pQ E` lifts against all monomorphisms** (for Kan homs and weak `E`). -/
theorem pQ_map_rlp (hA : ∀ x y : A, KanComplex (x ⟶[SSet.{w}] y))
    (hB : ∀ x y : B, KanComplex (x ⟶[SSet.{w}] y))
    (hE : ∀ x y : A, SSetW.IsWeakEquivalence (E.map x y)) (x y : PC E) :
    (monomorphisms SSet.{w}).rlp ((pQ E).map x y) := by
  have := hA (PC.as E x) (PC.as E y)
  have := hB (E.obj (PC.as E x)) (E.obj (PC.as E y))
  exact MapPathT.mapPathQ_rlp_mono _ (hE _ _)

/-- **`N_hc(pQ E)` lifts against all monomorphisms** (bijective `E` on objects). -/
theorem hc_pQ_rlp (hA : ∀ x y : A, KanComplex (x ⟶[SSet.{w}] y))
    (hB : ∀ x y : B, KanComplex (x ⟶[SSet.{w}] y))
    (hE : ∀ x y : A, SSetW.IsWeakEquivalence (E.map x y)) (hobj : Function.Bijective E.obj) :
    (monomorphisms SSet.{max u₁ w}).rlp (DiscreteHc.hcMap (pQ E)) :=
  (CoherentNerveTrivialFibration.CohBd.coherent_nerve_object_bijective_trivial_fibrations (pQ E) hobj
    (pQ_map_rlp E hA hB hE)).1

/-- The hom objects of `PC E` are Kan. -/
theorem pHom_kan (hA : ∀ x y : A, KanComplex (x ⟶[SSet.{w}] y))
    (hB : ∀ x y : B, KanComplex (x ⟶[SSet.{w}] y)) (x y : PC E) :
    KanComplex (x ⟶[SSet.{w}] y) := by
  have := hA (PC.as E x) (PC.as E y)
  have := hB (E.obj (PC.as E x)) (E.obj (PC.as E y))
  have h := MapPathT.mapPathP_rlp_mono (E.map (PC.as E x) (PC.as E y))
  have : Fibration (mapPathP (E.map (PC.as E x) (PC.as E y))) :=
    ((KQ.fibration_weakEquivalence_iff _).2 h).1
  exact isFibrant_of_fibration (mapPathP (E.map (PC.as E x) (PC.as E y)))

end StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
