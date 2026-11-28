module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.FiniteBaseComparison
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DirectCategory
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.DegreeExtension
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Detection
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanGluing
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SequentialUnion
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp homotopy-cartesian finite direct diagrams

Let `J` be a finite category with degrees
`deg : J → ℕ` strictly raised by all nonidentity arrows (parallel arrows permitted). A map
`p : X ⟶ Y` of `J`-diagrams of simplicial sets with monomorphic latching maps
(`SimplicialModelFunctionComplex.directReedy`), sharp object maps `p_j` and homotopy-cartesian arrow squares induces a
sharp colimit map `colimMap p`, and every actual object-to-colimit square is homotopy cartesian
(`simplicial_sharp_finite_direct_gluing`).

Proof: double induction on a degree bound and on the number of objects.
For an object `r` of maximal degree,
* `colim_J F` is the actual pushout `colim_{J∖r} F ⊔_{L_r F} F_r` (`isPushout_remove`);
* the latching categories of the incoming category `∂(J↓r)` at `α : s → r` and of `J ∖ r` at `s`
  are identified with that of `J` at `s` (`mono_latchMap_incoming`, `mono_latchMap_remove`), so the
  restricted diagrams keep monomorphic latching maps; the incoming category has smaller degrees;
* fixed-base comparison (`baseComparison`) makes `L_r X → L_r Y` over `p_r` and over `colim_{J∖r} p` homotopy cartesian;
* sharp mono-span gluing (`HammockTwoSidedGrothendieck.simplicial_sharp_mono_span_gluing`) and horizontal pasting.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

universe u

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore
  StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy

attribute [local instance] KanQuillen.modelCategory

/-! ### Fixed-base comparison without the finiteness instance -/

section Base

variable {J : Type u} [SmallCategory J] {B : J ⥤ SSet.{u}} {H T : SSet.{u}} (q : H ⟶ T)
  (β : B ⟶ (Functor.const J).obj T) {A : J ⥤ SSet.{u}} (f : A ⟶ B)
  (α : A ⟶ (Functor.const J).obj H) (hw : ∀ j, f.app j ≫ β.app j = α.app j ≫ q)

/-- The base comparison `simplicial_finite_cofibrant_base_comparison` for any direct category with `ℕ`-degrees (the
proof never uses finiteness). -/
theorem baseComparison (deg : J → ℕ)
    (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)
    (hA : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) A x))
    (hB : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) B x)) (hq : IsSharp q)
    (hsq : ∀ j, IsHomotopyCartesian sSetFact (β.app j) q (f.app j) (α.app j) (hw j)) :
    IsHomotopyCartesian sSetFact (colimit.desc B (Cocone.mk T β)) q (colimMap f)
      (colimit.desc A (Cocone.mk H α)) (colim_w q β f α hw) := by
  rw [isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ hq]
  have hc : SSetW.IsWeakEquivalence (colimMap (cmpNat q β f α hw)) :=
    SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_of_direct deg hdeg _ (cmpNat_weak q β f α hw hq hsq)
      hA (fun x => mono_latchMap_pbDiag q β _ x (hB x))
  change weakEquivalences SSet.{u} (pullback.lift (f := q) (g := (overCocone β).pt.hom)
    (colimit.desc A (Cocone.mk H α)) (colimMap f) (colim_w q β f α hw).symm)
  have e : pullback.lift (f := q) (g := (overCocone β).pt.hom)
      (colimit.desc A (Cocone.mk H α)) (colimMap f) (colim_w q β f α hw).symm =
      colimMap (cmpNat q β f α hw) ≫ (pbColimIso q β).hom ≫
        (pullbackSymmetry (overCocone β).pt.hom q).hom := by
    apply colimit.hom_ext
    intro j
    apply pullback.hom_ext
    · simp only [Category.assoc]
      erw [pullback.lift_fst, colimit.ι_desc, ι_colimMap_assoc, pullbackSymmetry_hom_comp_fst,
        reassoc_of% (ι_pbColimIso q β j), PB_map_snd]
      exact (cmpNat_snd q β f α hw j).symm
    · simp only [Category.assoc]
      erw [pullback.lift_snd, ι_colimMap, ι_colimMap_assoc, pullbackSymmetry_hom_comp_snd,
        reassoc_of% (ι_pbColimIso q β j), PB_map_fst, ← Category.assoc, cmpNat_fst q β f α hw j]
      rfl
  rw [e]
  exact (weakEquivalences SSet.{u}).comp_mem _ _ hc
    ((weakEquivalences SSet.{u}).of_isIso _)

end Base

/-! ### The incoming category and the removal of a maximal object -/

section Index

variable {J : Type u} [SmallCategory J] (deg : J → ℕ)
  (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)

/-- The direct structure on `J`. -/
abbrev rJ : ReedyStructure (identities J) ⊤ ℕ := SimplicialModelFunctionComplex.directReedy deg hdeg

/-- The incoming category `∂(J↓r)`: nonidentity arrows `α : s → r`. -/
abbrev Inc (r : J) := LatchObj (⊤ : MorphismProperty J) r

/-- The source functor `∂(J↓r) ⥤ J`. -/
abbrev srcF (r : J) : Inc r ⥤ J :=
  latchDiag (rJ deg hdeg) (le_refl ((rJ deg hdeg).deg r)) ⋙ ObjectProperty.ι _

include hdeg in
lemma inc_deg_lt {r : J} (a : Inc r) : deg a.src < deg r :=
  LatchObj.deg_lt (r := rJ deg hdeg) a

/-- Degrees on the incoming category. -/
abbrev incDeg (r : J) : Inc r → ℕ := fun a => deg a.src

include hdeg in
lemma incDeg_lt (r : J) ⦃a b : Inc r⦄ (g : a ⟶ b) (hg : ¬ identities (Inc r) g) :
    incDeg deg r a < incDeg deg r b :=
  hdeg g.hom fun h => hg (LatchObj.identities_of_hom h)

/-- The remaining category `J ∖ r`. -/
abbrev Rem (r : J) := ObjectProperty.FullSubcategory (fun j : J => j ≠ r)

/-- Degrees on `J ∖ r`. -/
abbrev remDeg (r : J) : Rem r → ℕ := fun a => deg a.obj

include hdeg in
lemma remDeg_lt (r : J) ⦃a b : Rem r⦄ (g : a ⟶ b) (hg : ¬ identities (Rem r) g) :
    remDeg deg r a < remDeg deg r b := by
  refine hdeg g.hom fun h => hg ?_
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases g with ⟨g⟩
  dsimp only at h
  cases h
  exact MorphismProperty.ofHoms.mk _

lemma not_identities_of_ne {x y : J} (g : x ⟶ y) (h : x ≠ y) : ¬ identities J g :=
  fun hi => h (obj_eq_of_identities hi)

lemma rem_hom_identities {r : J} {a b : Rem r} {g : a ⟶ b} (h : identities (Rem r) g) :
    identities J g.hom := by
  cases h; exact MorphismProperty.ofHoms.mk _


/-- Descending a cocone from a colimit is mono as soon as it is after restriction along a final
functor. -/
lemma mono_desc_of_final {K K' C : Type*} [Category K] [Category K'] [Category C]
    (Ψ : K' ⥤ K) [Ψ.Final] {G : K ⥤ C} {c₀ : Cocone G} (hc₀ : IsColimit c₀) (c : Cocone G)
    {c₀' : Cocone (Ψ ⋙ G)} (hc₀' : IsColimit c₀') (h : Mono (hc₀'.desc (c.whisker Ψ))) :
    Mono (hc₀.desc c) := by
  have hW : IsColimit (c₀.whisker Ψ) := (Functor.Final.isColimitWhiskerEquiv Ψ c₀).symm hc₀
  have e : hc₀'.desc (c.whisker Ψ) = (hc₀'.coconePointUniqueUpToIso hW).hom ≫ hc₀.desc c := by
    apply hc₀'.hom_ext
    intro j
    rw [IsColimit.comp_coconePointUniqueUpToIso_hom_assoc, IsColimit.fac]
    exact (hc₀.fac c (Ψ.obj j)).symm
  rw [e] at h
  have e' : hc₀.desc c = inv (hc₀'.coconePointUniqueUpToIso hW).hom ≫
      ((hc₀'.coconePointUniqueUpToIso hW).hom ≫ hc₀.desc c) := by simp
  rw [e']
  exact mono_comp _ _

lemma rem_identities_of_hom {r : J} {a b : Rem r} {g : a ⟶ b} (h : identities J g.hom) :
    identities (Rem r) g := by
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  rcases g with ⟨g⟩
  dsimp only at h
  cases h
  exact MorphismProperty.ofHoms.mk _

/-! #### Latching categories of the incoming category -/

section Incoming

variable {deg} {r : J} (a : Inc r)

/-- The direct structure on the incoming category. -/
abbrev rK (r : J) : ReedyStructure (identities (Inc r)) ⊤ ℕ :=
  SimplicialModelFunctionComplex.directReedy (incDeg deg r) (incDeg_lt deg hdeg r)

include hdeg in
lemma latch_src_ne (t : LatchObj (⊤ : MorphismProperty J) a.src) : t.src ≠ r := by
  have h1 : deg t.src < deg a.src := LatchObj.deg_lt (r := rJ deg hdeg) t
  have h2 := inc_deg_lt deg hdeg a
  intro h; rw [h] at h1; omega

/-- `γ : t → s` gives the incoming object `α γ : t → r`. -/
def incLift (t : LatchObj (⊤ : MorphismProperty J) a.src) : Inc r :=
  ⟨t.src, t.hom ≫ a.hom, trivial, not_identities_of_ne _ (latch_src_ne hdeg a t)⟩

/-- The identification of the latching category of `s` in `J` with that of `α : s → r` in the
incoming category (on objects `γ ↦ (α γ → α)`). -/
def incPsi : LatchObj (⊤ : MorphismProperty J) a.src ⥤ LatchObj (⊤ : MorphismProperty (Inc r)) a where
  obj t := ⟨incLift hdeg a t, ⟨t.hom, trivial, rfl⟩, trivial, fun h => t.ne (LatchObj.hom_identities h)⟩
  map {t t'} g := ⟨⟨g.hom, trivial, by
    change g.hom ≫ t'.hom ≫ a.hom = t.hom ≫ a.hom
    rw [← Category.assoc, g.w]⟩, trivial, LatchObj.hom_ext g.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (incPsi hdeg a).IsEquivalence where
  faithful := ⟨fun {t t'} g g' h => LatchObj.hom_ext (congrArg (fun φ => φ.hom.hom) h)⟩
  full := ⟨fun {t t'} φ => ⟨⟨φ.hom.hom, trivial, by
    have := congrArg LatchHom.hom φ.w
    exact this⟩, rfl⟩⟩
  essSurj := ⟨fun c => by
    refine ⟨⟨c.src.src, c.hom.hom, trivial, fun h => c.ne (LatchObj.identities_of_hom h)⟩, ⟨?_⟩⟩
    have hw : c.hom.hom ≫ a.hom = c.src.hom := c.hom.w
    exact
      { hom := ⟨⟨𝟙 _, trivial, by
            change 𝟙 _ ≫ c.src.hom = c.hom.hom ≫ a.hom
            rw [Category.id_comp, hw]⟩, trivial, LatchObj.hom_ext (by
            change 𝟙 _ ≫ c.hom.hom = c.hom.hom
            rw [Category.id_comp])⟩
        inv := ⟨⟨𝟙 _, trivial, by
            change 𝟙 _ ≫ c.hom.hom ≫ a.hom = c.src.hom
            rw [Category.id_comp, hw]⟩, trivial, LatchObj.hom_ext (by
            change 𝟙 _ ≫ c.hom.hom = c.hom.hom
            rw [Category.id_comp])⟩
        hom_inv_id := LatchObj.hom_ext (LatchObj.hom_ext (Category.id_comp _))
        inv_hom_id := LatchObj.hom_ext (LatchObj.hom_ext (Category.id_comp _)) }⟩

/-- **The restriction of a diagram to the incoming category keeps monomorphic latching maps.** -/
theorem mono_latchMap_incoming (X : J ⥤ SSet.{u}) (h : Mono (latchMap (rJ deg hdeg) X a.src)) :
    Mono (latchMap (rK hdeg r) (srcF deg hdeg r ⋙ X) a) :=
  mono_desc_of_final (incPsi hdeg a) (colimit.isColimit _) _ (colimit.isColimit _) h

end Incoming

/-! #### Latching categories of `J ∖ r` for `r` of maximal degree -/

section Remove

variable {deg} {r : J} (hr : ∀ j, deg j ≤ deg r) (a : Rem r)

/-- The direct structure on `J ∖ r`. -/
abbrev rR (r : J) : ReedyStructure (identities (Rem r)) ⊤ ℕ :=
  SimplicialModelFunctionComplex.directReedy (remDeg deg r) (remDeg_lt deg hdeg r)

include hdeg hr in
lemma latch_src_ne' (t : LatchObj (⊤ : MorphismProperty J) a.obj) : t.src ≠ r := by
  have h1 : deg t.src < deg a.obj := LatchObj.deg_lt (r := rJ deg hdeg) t
  have h2 := hr a.obj
  intro h; rw [h] at h1; omega

/-- The identification of the latching category of `s` in `J` with that of `s` in `J ∖ r`. -/
def remPsi : LatchObj (⊤ : MorphismProperty J) a.obj ⥤ LatchObj (⊤ : MorphismProperty (Rem r)) a where
  obj t := ⟨⟨t.src, latch_src_ne' hdeg hr a t⟩, ObjectProperty.homMk t.hom, trivial,
    fun h => t.ne (rem_hom_identities h)⟩
  map {t t'} g := ⟨ObjectProperty.homMk g.hom, trivial, InducedCategory.hom_ext g.w⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (remPsi hdeg hr a).IsEquivalence where
  faithful := ⟨fun {t t'} g g' h => LatchObj.hom_ext (congrArg (fun φ => φ.hom.hom) h)⟩
  full := ⟨fun {t t'} φ => ⟨⟨φ.hom.hom, trivial, congrArg (fun φ => φ.hom) φ.w⟩, rfl⟩⟩
  essSurj := ⟨fun c => ⟨⟨c.src.obj, c.hom.hom, trivial, fun h => c.ne (rem_identities_of_hom h)⟩, ⟨Iso.refl _⟩⟩⟩

include hr in
/-- **The restriction of a diagram to `J ∖ r` keeps monomorphic latching maps.** -/
theorem mono_latchMap_remove (X : J ⥤ SSet.{u}) (h : Mono (latchMap (rJ deg hdeg) X a.obj)) :
    Mono (latchMap (rR hdeg r) (ObjectProperty.ι _ ⋙ X) a) :=
  mono_desc_of_final (remPsi hdeg hr a) (colimit.isColimit _) _ (colimit.isColimit _) h

end Remove

end Index

/-! ### The colimit as the pushout attaching a maximal object -/

section Pushout

variable {J : Type u} [SmallCategory J] {deg : J → ℕ}
  (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y) {r : J}

include hdeg in
lemma inc_src_ne (a : Inc r) : a.src ≠ r := fun h => by
  have := inc_deg_lt deg hdeg a
  rw [h] at this
  exact lt_irrefl _ this

variable (F : J ⥤ SSet.{u})

attribute [local instance] Classical.propDecidable

/-- The cocone from the latching diagram of `r` to `colim_{J ∖ r} F`. -/
noncomputable def remCocone :
    Cocone (latchDiag (rJ deg hdeg) (le_refl ((rJ deg hdeg).deg r)) ⋙
      restr (rJ deg hdeg) F ((rJ deg hdeg).deg r)) where
  pt := colimit (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F)
  ι :=
    { app a := colimit.ι (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F) ⟨a.src, inc_src_ne hdeg a⟩
      naturality a b g := by
        exact (colimit.w (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F)
          (ObjectProperty.homMk g.hom : (⟨a.src, inc_src_ne hdeg a⟩ : Rem r) ⟶
            ⟨b.src, inc_src_ne hdeg b⟩)).trans (Category.comp_id _).symm }

/-- `L_r F ⟶ colim_{J ∖ r} F`. -/
noncomputable def toD : latchF (rJ deg hdeg) F r ⟶ colimit (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F) :=
  colimit.desc _ (remCocone hdeg F)

@[reassoc (attr := simp)]
lemma latchι_toD (a : Inc r) :
    latchι (rJ deg hdeg) (restr (rJ deg hdeg) F ((rJ deg hdeg).deg r)) le_rfl a ≫ toD hdeg F =
      colimit.ι (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F) ⟨a.src, inc_src_ne hdeg a⟩ :=
  colimit.ι_desc _ _

/-- `toD` is natural. -/
lemma toD_naturality {F G : J ⥤ SSet.{u}} (p : F ⟶ G) :
    latchFMap (rJ deg hdeg) p r ≫ toD hdeg G =
      toD hdeg F ≫ colimMap (Functor.whiskerLeft (ObjectProperty.ι (fun j : J => j ≠ r)) p) := by
  refine latching_hom_ext _ _ _ fun a => ?_
  rw [latchι_latchingMap_assoc, latchι_toD, latchι_toD_assoc, ι_colimMap]
  rfl

variable {F}

lemma toD_pre : toD hdeg F ≫ colimit.pre F (ObjectProperty.ι (fun j : J => j ≠ r)) =
    latchMap (rJ deg hdeg) F r ≫ colimit.ι F r := by
  refine latching_hom_ext _ _ _ fun a => ?_
  rw [latchι_toD_assoc, colimit.ι_pre, latchι_latchMapAt_assoc]
  exact (colimit.w F a.hom).symm

variable (hr : ∀ j, deg j ≤ deg r)

include hr in
/-- The cocone on `F` assembled from a pushout cocone. -/
noncomputable abbrev extCocone (s : PushoutCocone (toD hdeg F) (latchMap (rJ deg hdeg) F r)) :
    Cocone F where
  pt := s.pt
  ι :=
    { app j := if h : j = r then F.map (eqToHom h) ≫ s.inr
        else colimit.ι (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F) ⟨j, h⟩ ≫ s.inl
      naturality j j' g := by
        dsimp only [Functor.const_obj_map]
        erw [Category.comp_id]
        by_cases hj : j = r <;> by_cases hj' : j' = r
        · rw [dite_eq_left hj, dite_eq_left hj']
          subst hj hj'
          have : identities J g := by
            by_contra hg
            exact lt_irrefl _ (hdeg g hg)
          cases this
          simp
        · exfalso
          have h1 := hdeg g (not_identities_of_ne g (fun e => hj' (e ▸ hj)))
          have h2 := hr j'
          rw [hj] at h1
          omega
        · rw [dite_eq_right hj, dite_eq_left hj']
          subst hj'
          have hc := congrArg (fun φ => latchι (rJ deg hdeg) (restr (rJ deg hdeg) F ((rJ deg hdeg).deg j')) le_rfl
            ⟨j, g, trivial, not_identities_of_ne g hj⟩ ≫ φ) s.condition
          simp only [latchι_toD_assoc, latchι_latchMapAt_assoc] at hc
          simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
          exact hc.symm
        · rw [dite_eq_right hj, dite_eq_right hj']
          have := colimit.w (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ F)
            (ObjectProperty.homMk g : (⟨j, hj⟩ : Rem r) ⟶ ⟨j', hj'⟩)
          rw [← this, Category.assoc]
          rfl }

include hr in
/-- **Attaching a maximal object.** For `r` of maximal degree, `colim_J F` is the actual pushout
`colim_{J ∖ r} F ⊔_{L_r F} F_r`. -/
theorem isPushout_remove :
    IsPushout (toD hdeg F) (latchMap (rJ deg hdeg) F r)
      (colimit.pre F (ObjectProperty.ι (fun j : J => j ≠ r))) (colimit.ι F r) := by
  refine ⟨⟨toD_pre hdeg⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s => colimit.desc F (extCocone hdeg hr s)) (fun s => ?_) (fun s => ?_) (fun s m h1 h2 => ?_)⟩⟩
  · refine colimit.hom_ext fun j => ?_
    rw [colimit.ι_pre_assoc, colimit.ι_desc]
    change dite _ _ _ = _
    exact dite_eq_right j.property
  · rw [colimit.ι_desc]
    change dite _ _ _ = _
    rw [dite_eq_left rfl]
    simp
  · refine colimit.hom_ext fun j => ?_
    rw [colimit.ι_desc]
    change _ = dite _ _ _
    by_cases hj : j = r
    · rw [dite_eq_left hj]
      subst hj
      simpa using h2
    · rw [dite_eq_right hj, ← h1, colimit.ι_pre_assoc]
      rfl

end Pushout

/-! ### The gluing statement and its induction -/

/-- The statement of `simplicial_sharp_finite_direct_gluing` for one direct category. -/
def GluingStmt (J : Type u) [SmallCategory J] (deg : J → ℕ)
    (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y) : Prop :=
  ∀ (X Y : J ⥤ SSet.{u}) (p : X ⟶ Y),
    (∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) X x)) →
    (∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) Y x)) →
    (∀ j, IsSharp (p.app j)) →
    (∀ ⦃j j' : J⦄ (g : j ⟶ j'),
      IsHomotopyCartesian sSetFact (Y.map g) (p.app j') (p.app j) (X.map g) (p.naturality g).symm) →
    IsSharp (colimMap p) ∧
      ∀ j, IsHomotopyCartesian sSetFact (colimit.ι Y j) (colimMap p) (p.app j) (colimit.ι X j)
        (ι_colimMap p j).symm

section Step

variable {J : Type u} [SmallCategory J] {deg : J → ℕ}
  (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)

/-- **Empty category.** -/
theorem gluing_of_isEmpty [IsEmpty J] : GluingStmt J deg hdeg := by
  intro X Y p _ _ _ _
  refine ⟨MappingComplexComponents.isSharp_of_simplex_lifts _ fun n b => ?_, fun j => isEmptyElim j⟩
  exfalso
  have hI : IsInitial (colimit Y) :=
    Diagonal.isInitialColimitOfIsInitial' _ fun a => isEmptyElim a
  have h : IsInitial ((colimit Y).obj (Opposite.op n)) :=
    IsInitial.isInitialObj ((evaluation _ _).obj (Opposite.op n)) _ hI
  exact ((Types.initial_iff_empty _).1 ⟨h⟩).false (SSet.yonedaEquiv b)

variable {r : J} (hr : ∀ j, deg j ≤ deg r)

include hr in
/-- **The inductive step**: attaching an object `r` of maximal degree. -/
theorem gluing_step (hK : GluingStmt (Inc r) (incDeg deg r) (incDeg_lt deg hdeg r))
    (hR : GluingStmt (Rem r) (remDeg deg r) (remDeg_lt deg hdeg r)) : GluingStmt J deg hdeg := by
  intro X Y p hX hY hp hsq
  obtain ⟨hKs, -⟩ := hK (srcF deg hdeg r ⋙ X) (srcF deg hdeg r ⋙ Y)
    (Functor.whiskerLeft _ p) (fun a => mono_latchMap_incoming hdeg a X (hX a.src))
    (fun a => mono_latchMap_incoming hdeg a Y (hY a.src)) (fun a => hp a.src)
    (fun _ _ g => hsq g.hom)
  obtain ⟨hRs, hRc⟩ := hR (ObjectProperty.ι _ ⋙ X) (ObjectProperty.ι _ ⋙ Y)
    (Functor.whiskerLeft _ p) (fun a => mono_latchMap_remove hdeg hr a X (hX a.obj))
    (fun a => mono_latchMap_remove hdeg hr a Y (hY a.obj)) (fun a => hp a.obj)
    (fun _ _ g => hsq g.hom)
  -- fixed-base comparison over `p_r`
  have hc₂ := baseComparison (p.app r) (latchCoconeAt (rJ deg hdeg) Y le_rfl).ι
    (Functor.whiskerLeft (srcF deg hdeg r) p) (latchCoconeAt (rJ deg hdeg) X le_rfl).ι
    (fun a => (p.naturality a.hom).symm) (incDeg deg r) (incDeg_lt deg hdeg r)
    (fun a => mono_latchMap_incoming hdeg a X (hX a.src))
    (fun a => mono_latchMap_incoming hdeg a Y (hY a.src)) (hp r) (fun a => hsq a.hom)
  -- fixed-base comparison over `colim_{J ∖ r} p`
  have hc₁ := baseComparison (colimMap (Functor.whiskerLeft (ObjectProperty.ι _) p))
    (remCocone hdeg Y).ι (Functor.whiskerLeft (srcF deg hdeg r) p) (remCocone hdeg X).ι
    (fun a => (ι_colimMap (Functor.whiskerLeft (ObjectProperty.ι (fun j : J => j ≠ r)) p)
      ⟨a.src, inc_src_ne hdeg a⟩).symm) (incDeg deg r) (incDeg_lt deg hdeg r)
    (fun a => mono_latchMap_incoming hdeg a X (hX a.src))
    (fun a => mono_latchMap_incoming hdeg a Y (hY a.src)) hRs
    (fun a => hRc ⟨a.src, inc_src_ne hdeg a⟩)
  have := hX r
  have := hY r
  have hq₁ : colimit.pre X (ObjectProperty.ι (fun j : J => j ≠ r)) ≫ colimMap p =
      colimMap (Functor.whiskerLeft (ObjectProperty.ι _) p) ≫
        colimit.pre Y (ObjectProperty.ι (fun j : J => j ≠ r)) := by
    refine colimit.hom_ext fun j => ?_
    rw [colimit.ι_pre_assoc, ι_colimMap, ι_colimMap_assoc, colimit.ι_pre]
    rfl
  obtain ⟨hq, hV₁, hV₂, -⟩ := HammockTwoSidedGrothendieck.simplicial_sharp_mono_span_gluing
    (isPushout_remove hdeg hr) (isPushout_remove hdeg hr) hq₁ (ι_colimMap p r)
    (toD_naturality hdeg p) (latchMap_comm _ p r).symm hc₁ hc₂ hKs hRs (hp r)
  refine ⟨hq, fun j => ?_⟩
  by_cases hj : j = r
  · subst hj
    exact hV₂
  · have h := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste
      (colimit.ι (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ X) ⟨j, hj⟩)
      (colimit.pre X (ObjectProperty.ι (fun j : J => j ≠ r)))
      (colimit.ι (ObjectProperty.ι (fun j : J => j ≠ r) ⋙ Y) ⟨j, hj⟩)
      (colimit.pre Y (ObjectProperty.ι (fun j : J => j ≠ r))) (p.app j)
      (colimMap (Functor.whiskerLeft (ObjectProperty.ι _) p)) (colimMap p) _ _
      (hRc ⟨j, hj⟩) hV₁
    exact HammockTwoSidedGrothendieck.Seq.hc_congr (colimit.ι_pre _ _ _) (colimit.ι_pre _ _ _) h

end Step

section Induction

/-- Equivalence of `J ∖ r` with the subtype. -/
def remEquiv {J : Type u} [SmallCategory J] (r : J) : Rem r ≃ {j : J // j ≠ r} where
  toFun a := ⟨a.obj, a.property⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Double induction** on a degree bound and on the number of objects. -/
theorem gluing_of_bound : ∀ (N n : ℕ) (J : Type u) [SmallCategory J] [Finite J]
    (_ : ∀ a b : J, Finite (a ⟶ b)) (deg : J → ℕ)
    (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)
    (_ : ∀ j, deg j < N) (_ : Nat.card J = n), GluingStmt J deg hdeg := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ihN =>
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro J _ _ hfin deg hdeg hN hn
  rcases isEmpty_or_nonempty J with hJ | hJ
  · exact gluing_of_isEmpty hdeg
  · obtain ⟨r, hr⟩ := Finite.exists_max deg
    refine gluing_step hdeg hr ?_ ?_
    · have : ∀ s, Finite (s ⟶ r) := fun s => hfin s r
      have : Finite (Inc r) := Finite.of_injective
        (fun a : Inc r => (⟨a.src, a.hom⟩ : Σ s : J, s ⟶ r)) (by
          rintro ⟨s, a, _, _⟩ ⟨t, b, _, _⟩ h
          simp only [Sigma.mk.injEq] at h
          obtain ⟨rfl, h⟩ := h
          cases eq_of_heq h
          rfl)
      exact ihN (deg r) (hN r) _ (Inc r)
        (fun a b => Finite.of_injective (fun g : a ⟶ b => g.hom) fun g g' h => LatchObj.hom_ext h)
        (incDeg deg r) (incDeg_lt deg hdeg r) (fun a => inc_deg_lt deg hdeg a) rfl
    · have : Finite (Rem r) := Finite.of_equiv _ (remEquiv r).symm
      have hcard : Nat.card (Rem r) < n := by
        rw [Nat.card_congr (remEquiv r), ← hn]
        exact Finite.card_subtype_lt (x := r) (by simp)
      exact ihn _ hcard (Rem r)
        (fun a b => Finite.of_injective (fun g : a ⟶ b => g.hom) fun g g' h =>
          InducedCategory.hom_ext h)
        (remDeg deg r) (remDeg_lt deg hdeg r) (fun a => hN a.obj) rfl

end Induction

/-- **Sharp finite direct gluing.** Let `J` be a finite category with natural
degrees `deg` strictly raised by all nonidentity arrows (parallel arrows permitted). Let
`p : X ⟶ Y` be a map of `J`-diagrams of simplicial sets whose latching maps are monomorphisms,
with every object map `p_j` sharp and every arrow square homotopy cartesian. Then the colimit
map `colimMap p : colim X ⟶ colim Y` is sharp, and every actual object-to-colimit square
`X_j → colim X`, `Y_j → colim Y` is homotopy cartesian. -/
theorem simplicial_sharp_finite_direct_gluing {J : Type u} [SmallCategory J] [FinCategory J]
    (deg : J → ℕ) (hdeg : ∀ ⦃X Y : J⦄ (g : X ⟶ Y), ¬ identities J g → deg X < deg Y)
    {X Y : J ⥤ SSet.{u}} (p : X ⟶ Y)
    (hX : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) X x))
    (hY : ∀ x, Mono (latchMap (SimplicialModelFunctionComplex.directReedy deg hdeg) Y x))
    (hp : ∀ j, IsSharp (p.app j))
    (hsq : ∀ ⦃j j' : J⦄ (g : j ⟶ j'),
      IsHomotopyCartesian sSetFact (Y.map g) (p.app j') (p.app j) (X.map g) (p.naturality g).symm) :
    IsSharp (colimMap p) ∧
      ∀ j, IsHomotopyCartesian sSetFact (colimit.ι Y j) (colimMap p) (p.app j) (colimit.ι X j)
        (ι_colimMap p j).symm := by
  obtain ⟨M, hM⟩ := (Set.finite_range deg).bddAbove
  exact gluing_of_bound (M + 1) _ J (fun _ _ => inferInstance) deg hdeg
    (fun j => Nat.lt_succ_of_le (hM ⟨j, rfl⟩)) rfl X Y p hX hY hp hsq

end StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockInvariance
