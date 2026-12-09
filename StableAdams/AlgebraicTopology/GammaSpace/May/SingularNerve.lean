module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Functoriality
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.GammaObject
public import StableAdams.AlgebraicTopology.GammaSpace.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.SingularNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular-nerve Γ-space of the forward May construction and its specialness

For a continuous internal permutative category `𝒜 : ContPermCat.{u}` (no identity or basepoint cofibration
assumption) the forward May construction `mayGammaOnGammaSkeleton 𝒜 : FinPt ⥤ ContPermCat`
(`𝒜(𝟎)` trivial) gives:

* `ptSing C c₀`: the singular nerve `B_sing C` pointed at the constant simplices of `c₀`, a pointed simplicial set;
  `ptSingMap Φ h`: the pointed map induced by a continuous internal functor preserving the chosen objects;
  **`ptSingFunctor : PtContArrowCat ⥤ PtSSet`**: the two together, a functor on continuous internal
  categories
  with a chosen object, and `unitPtSingFunctor : ContPermCat ⥤ PtSSet`, pointed at the unit object;
* **`maySingGamma 𝒜 : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{u}`**: `𝐧 ↦ B_sing 𝒜(𝐧)`
  pointed at the unit object,
  the maps `B_sing(d^𝒜)` of the reindexing functors; its functor is the composite
  `maySingFunctor 𝒜 = mayGammaOnGammaSkeleton 𝒜 ⋙ unitPtSingFunctor` of the Γ-category and the
  pointed singular
  nerve (`maySingFunctor_eq`, by definition); reduced since `𝒜(𝟎)` is trivial
  (`maySingGamma_reduced`);
* `mayGammaMap F : mayGammaOnGammaSkeleton 𝒜 ⟶ mayGammaOnGammaSkeleton 𝒜'`: functoriality of the
  Γ-category in
  strict continuous permutative functors `F : 𝒜 → 𝒜'` (componentwise May functoriality `mayMap`),
  and
  `maySingGammaMap F`, its whiskering by the pointed singular nerve; `mayGammaMap_id`,
  `mayGammaMap_comp`,
  `maySingGammaMap_id`, `maySingGammaMap_comp`, and the functors `mayGammaCat`,
  `maySingGammaFunctor`;
* zero and one: `𝒜(𝟎)` is trivial (`mayContPermCat_zero_trivial`); `oneSingIso : B_sing 𝒜(𝟏) ≅ B_sing 𝒜`
  (from the strict isomorphism `𝒜(𝟏) ≅ 𝒜`);
* the Segal map: `reindex_proj_eps` — the composite of `d^𝒜` for `d = pᵢ` with `ε : 𝒜(𝟏) → 𝒜` is the singleton
  restriction followed by the `i`-th projection; hence **`segalMap_eq`**: `segalMap n = B_sing(P) ≫ piSingMap ≫ Ψ`,
  where `P` is the continuous singleton restriction and `Ψ` the isomorphism
  `(B_sing 𝒜)^{𝐧∖0} ≅ (B_sing 𝒜(𝟏))ⁿ` (reindexing `i ↦ i + 1` and `B_sing σ`);
* `isWeak_restriction`: `B_sing(P)` is a Kan–Quillen weak equivalence: `mayProduct_singular` gives the
  continuous section `J` with `B_sing(J) ≫ B_sing(P) = 1` and the based forward contraction `γ : 1 ⇒ JP`;
* **`maySingGamma_isSpecial`**: the Γ-space is special in the sense of `GammaSpace.IsSpecial`.

No continuous inverse family, identity cofibration or proper realization is used; every step uses only continuity
of the internal category, tensor and symmetry.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.GammaSpaceHomotopyTheory

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-! ### Pointed singular nerves -/

section Pointed

variable {A B C : ContArrowCat.{u}}

theorem singBase_map (C : ContArrowCat.{u}) (c₀ : C.Ob) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) :
    C.singNerve.map θ (C.singBase c₀ K) = C.singBase c₀ L := by
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj L) L).injective
  ext w
  rfl

/-- **The pointed singular nerve** of `C` at the object `c₀`. -/
def ptSing (C : ContArrowCat.{u}) (c₀ : C.Ob) : PtSSet.{u} where
  obj K := ⟨C.singNerve.obj K, C.singBase c₀ K⟩
  map θ := ⟨C.singNerve.map θ, singBase_map C c₀ θ⟩
  map_id K := Pointed.Hom.ext (by
    funext σ
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (C.singNerve.map_id K)) σ)
  map_comp f g := Pointed.Hom.ext (by
    funext σ
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (C.singNerve.map_comp f g)) σ)

theorem toSSet_ptSing (C : ContArrowCat.{u}) (c₀ : C.Ob) : PtSSet.toSSet.obj (ptSing C c₀) = C.singNerve :=
  rfl

/-- The pointed map of a continuous internal functor preserving the chosen objects. -/
def ptSingMap (Φ : ContArrowFunctor A B) {a₀ : A.Ob} {b₀ : B.Ob} (h : Φ.obMap a₀ = b₀) :
    ptSing A a₀ ⟶ ptSing B b₀ where
  app K := ⟨Φ.singNerveMap.app K, (Φ.singNerveMap_base a₀ K).trans (by rw [h]; rfl)⟩
  naturality K L θ := Pointed.Hom.ext (by
    funext σ
    exact congrFun (congrArg (fun f => (ConcreteCategory.hom f : _ → _)) (Φ.singNerveMap.naturality θ)) σ)

theorem ptSingMap_app (Φ : ContArrowFunctor A B) {a₀ : A.Ob} {b₀ : B.Ob} (h : Φ.obMap a₀ = b₀)
    (K : SimplexCategoryᵒᵖ) (σ : A.singNerve.obj K) :
    ((ptSingMap Φ h).app K).toFun σ = Φ.singNerveMap.app K σ := rfl

theorem ptSingMap_congr {Φ Ψ : ContArrowFunctor A B} (e : Φ = Ψ) {a₀ : A.Ob} {b₀ : B.Ob}
    (h : Φ.obMap a₀ = b₀) (h' : Ψ.obMap a₀ = b₀) : ptSingMap Φ h = ptSingMap Ψ h' := by
  subst e; rfl

theorem ptSingMap_id {a₀ : A.Ob} : ptSingMap (ContArrowFunctor.id A) (rfl : _ = a₀) = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_))
  change (ContArrowFunctor.id A).singNerveMap.app K σ = σ
  rw [ContArrowFunctor.singNerveMap_id]; rfl

theorem ptSingMap_comp (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B C) {a₀ : A.Ob} {b₀ : B.Ob} {c₀ : C.Ob}
    (h : Φ.obMap a₀ = b₀) (h' : Ψ.obMap b₀ = c₀) :
    ptSingMap (Φ.comp Ψ) (by change Ψ.obMap (Φ.obMap a₀) = c₀; rw [h, h']) = ptSingMap Φ h ≫ ptSingMap Ψ h' := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_))
  change (Φ.comp Ψ).singNerveMap.app K σ = Ψ.singNerveMap.app K (Φ.singNerveMap.app K σ)
  rw [ContArrowFunctor.singNerveMap_comp]; rfl

theorem singNerveMap_comp_apply (Φ : ContArrowFunctor A B) (Ψ : ContArrowFunctor B C) (K : SimplexCategoryᵒᵖ)
    (σ : A.singNerve.obj K) : (Φ.comp Ψ).singNerveMap.app K σ = Ψ.singNerveMap.app K (Φ.singNerveMap.app K σ) := by
  rw [ContArrowFunctor.singNerveMap_comp]; rfl

/-- Simplices of a category with subsingleton object and arrow spaces are unique. -/
theorem subsingleton_singNerve (C : ContArrowCat.{u}) [Subsingleton C.Ob] [Subsingleton C.Mor]
    (K : SimplexCategoryᵒᵖ) : Subsingleton (C.singNerve.obj K) := by
  constructor
  intro σ σ'
  apply (TopCat.toSSetObjEquiv (C.internalNerve.obj K) K).injective
  ext w
  apply ContArrowCat.coords_injective
  exact Prod.ext (funext fun _ => Subsingleton.elim _ _) (funext fun _ => Subsingleton.elim _ _)

end Pointed

/-! ### Continuous internal categories with a chosen object -/

/-- A continuous internal category with a chosen object. -/
structure PtContArrowCat where
  /-- the internal category -/
  cat : ContArrowCat.{u}
  /-- the chosen object -/
  pt : cat.Ob

namespace PtContArrowCat

/-- Continuous internal functors preserving the chosen objects. -/
@[ext]
structure Hom (A B : PtContArrowCat.{u}) where
  /-- the underlying continuous internal functor -/
  functor : ContArrowFunctor A.cat B.cat
  map_pt : functor.obMap A.pt = B.pt

instance : Category PtContArrowCat.{u} where
  Hom := Hom
  id A := ⟨ContArrowFunctor.id A.cat, rfl⟩
  comp F G := ⟨F.functor.comp G.functor, by
    change G.functor.obMap (F.functor.obMap _) = _
    rw [F.map_pt, G.map_pt]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp] theorem id_functor (A : PtContArrowCat.{u}) :
    (𝟙 A : Hom A A).functor = ContArrowFunctor.id A.cat :=
  rfl

@[simp] theorem comp_functor {A B C : PtContArrowCat.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    (F ≫ G : Hom A C).functor = F.functor.comp G.functor := rfl

end PtContArrowCat

/-- **The pointed singular nerve as a functor** on continuous internal categories with a chosen
object:
`(C, c₀) ↦ (B_sing C, c₀)` and `Φ ↦ B_sing Φ`. -/
def ptSingFunctor : PtContArrowCat.{u} ⥤ PtSSet.{u} where
  obj A := ptSing A.cat A.pt
  map F := ptSingMap F.functor F.map_pt
  map_id _ := ptSingMap_id
  map_comp F G := ptSingMap_comp F.functor G.functor F.map_pt G.map_pt

@[simp] theorem ptSingFunctor_obj (A : PtContArrowCat.{u}) :
    ptSingFunctor.obj A = ptSing A.cat A.pt := rfl

@[simp] theorem ptSingFunctor_map {A B : PtContArrowCat.{u}} (F : A ⟶ B) :
    ptSingFunctor.map F = ptSingMap F.functor F.map_pt := rfl

theorem ptSingFunctor_map_comp {A B C : PtContArrowCat.{u}} (F : A ⟶ B) (G : B ⟶ C) :
    ptSingFunctor.map (F ≫ G) = ptSingFunctor.map F ≫ ptSingFunctor.map G :=
  ptSingFunctor.map_comp F G

/-! ### Permutative functors as internal functors -/

/-- The continuous internal functor underlying a strict continuous permutative functor. -/
def arrowOf {P Q : ContPermCat.{u}} (F : ContPermFunctor P Q) : ContArrowFunctor P.toContArrowCat Q.toContArrowCat where
  obMap := F.obMap
  morMap := F.morMap
  continuous_obMap := F.continuous_obMap
  continuous_morMap := F.continuous_morMap
  src_morMap := F.src_morMap
  tgt_morMap := F.tgt_morMap
  morMap_ident := F.morMap_ident
  morMap_comp := F.morMap_comp

theorem arrowOf_id (P : ContPermCat.{u}) : arrowOf (ContPermFunctor.id P) = ContArrowFunctor.id _ := rfl

theorem arrowOf_comp {P Q R : ContPermCat.{u}} (F : ContPermFunctor P Q) (G : ContPermFunctor Q R) :
    arrowOf (F.comp G) = (arrowOf F).comp (arrowOf G) := rfl

/-- A continuous permutative category as a continuous internal category pointed at its unit object;
a strict continuous permutative functor preserves the unit. -/
def ContPermCat.toPtContArrowCat : ContPermCat.{u} ⥤ PtContArrowCat.{u} where
  obj P := ⟨P.toContArrowCat, P.unit⟩
  map F := ⟨arrowOf F, F.obMap_unit⟩

/-- **The nerve step**: the singular nerve of a continuous permutative category, pointed at its
unit object. -/
abbrev unitPtSingFunctor : ContPermCat.{u} ⥤ PtSSet.{u} :=
  ContPermCat.toPtContArrowCat ⋙ ptSingFunctor

theorem unitPtSingFunctor_map_comp {P Q R : ContPermCat.{u}} (F : P ⟶ Q) (G : Q ⟶ R) :
    unitPtSingFunctor.map (F ≫ G) = unitPtSingFunctor.map F ≫ unitPtSingFunctor.map G :=
  unitPtSingFunctor.map_comp F G

/-! ### The Γ-space -/

variable (P : ContPermCat.{u})

/-- `𝒜(𝐧)` on the skeleton `FinPt`. -/
abbrev mayAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : ContPermCat.{u} := (mayGammaOnGammaSkeleton P).obj n

/-- The unit object of `𝒜(𝐧)`. -/
abbrev unitAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : (mayAt P n).Ob := MayObj.unitObj P.toPermCat (Fin (n.n + 1)) 0

theorem reindex_unit {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (arrowOf ((mayGammaOnGammaSkeleton P).map f)).obMap (unitAt P m) = unitAt P n :=
  MayObj.reindexObj_unit _ _

/-- **The singular-nerve Γ-object** `𝐧 ↦ B_sing 𝒜(𝐧)`, pointed at the unit object: the Γ-category
`mayGammaOnGammaSkeleton P` followed by the pointed singular nerve `unitPtSingFunctor`. -/
def maySingFunctor : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} :=
  mayGammaOnGammaSkeleton P ⋙ unitPtSingFunctor

/-- The singular-nerve Γ-object is the composite of the two steps. -/
theorem maySingFunctor_eq :
    maySingFunctor P =
      mayGammaOnGammaSkeleton P ⋙ ContPermCat.toPtContArrowCat ⋙ ptSingFunctor := rfl

theorem maySingFunctor_obj (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (maySingFunctor P).obj n = ptSing (mayAt P n).toContArrowCat (unitAt P n) := rfl

theorem maySingFunctor_map {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (maySingFunctor P).map f =
      ptSingMap (arrowOf ((mayGammaOnGammaSkeleton P).map f)) (reindex_unit P f) := rfl

theorem maySingFunctor_map_comp {m n k : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n)
    (g : n ⟶ k) :
    (maySingFunctor P).map (f ≫ g) = (maySingFunctor P).map f ≫ (maySingFunctor P).map g :=
  (maySingFunctor P).map_comp f g

/-- `B_sing 𝒜(𝟎)` is the point. -/
theorem maySingGamma_reduced : IsReduced (maySingFunctor P) := fun K => by
  have h := mayGammaOnGammaSkeleton_zero_trivial P
  exact @subsingleton_singNerve
    (mayAt P (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).toContArrowCat
    h.1 h.2 K

/-- **The singular-nerve Γ-space of the forward May construction.** -/
def maySingGamma : GammaSpace.{u} := ⟨maySingFunctor P, maySingGamma_reduced P⟩

theorem maySingGamma_act {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) (K : SimplexCategoryᵒᵖ)
    (σ : (mayAt P m).toContArrowCat.singNerve.obj K) :
    (maySingGamma P).act f K σ = (arrowOf ((mayGammaOnGammaSkeleton P).map f)).singNerveMap.app K σ := rfl

theorem maySing_map_eq {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (maySingGamma P).obj.map f = ptSingMap (arrowOf ((mayGammaOnGammaSkeleton P).map f)) (reindex_unit P f) := rfl

/-! ### Functoriality in continuous permutative functors -/

variable {P} {Q R : ContPermCat.{u}}

/-- May functoriality at `𝐧`: the componentwise pushforward `F.mayMap`. -/
abbrev mayMapAt (F : ContPermFunctor P Q) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : ContPermFunctor (mayAt P n) (mayAt Q n) :=
  F.mayMap (Fin (n.n + 1)) 0

theorem mayMapAt_unit (F : ContPermFunctor P Q) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (arrowOf (mayMapAt F n)).obMap (unitAt P n) = unitAt Q n :=
  F.pushObj_unit (A := Fin (n.n + 1)) (a₀ := 0)

/-- **May functoriality of the Γ-category**: the componentwise pushforwards `F.mayMap` form a
natural
transformation `𝒜(-) ⟶ 𝒜'(-)` of Γ-objects of continuous permutative categories. -/
def mayGammaMap (F : ContPermFunctor P Q) :
    mayGammaOnGammaSkeleton P ⟶ mayGammaOnGammaSkeleton Q where
  app n := mayMapAt F n
  naturality _ _ f := (F.mayMap_reindex _ 0 f.toFun 0).symm

@[simp] theorem mayGammaMap_app (F : ContPermFunctor P Q)
    (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (mayGammaMap F).app n = mayMapAt F n := rfl

theorem mayGammaMap_id : mayGammaMap (ContPermFunctor.id P) = 𝟙 (mayGammaOnGammaSkeleton P) :=
  NatTrans.ext (funext fun n => ContPermFunctor.mayMap_id (P := P) (A := Fin (n.n + 1)) (a₀ := 0))

theorem mayGammaMap_comp (F : ContPermFunctor P Q) (G : ContPermFunctor Q R) :
    mayGammaMap (F.comp G) = mayGammaMap F ≫ mayGammaMap G :=
  NatTrans.ext (funext fun n => ContPermFunctor.mayMap_comp F G (A := Fin (n.n + 1)) (a₀ := 0))

/-- **May functoriality of the singular-nerve Γ-space**: `B_sing 𝒜(𝐧) → B_sing 𝒜'(𝐧)` induced by
`F`,
natural in `𝐧`; the Γ-category map `mayGammaMap F` whiskered by the pointed singular nerve. -/
def maySingGammaMap (F : ContPermFunctor P Q) : maySingGamma P ⟶ maySingGamma Q where
  hom := Functor.whiskerRight (mayGammaMap F) unitPtSingFunctor

theorem maySingGammaMap_hom (F : ContPermFunctor P Q) :
    (maySingGammaMap F).hom = Functor.whiskerRight (mayGammaMap F) unitPtSingFunctor := rfl

theorem maySingGammaMap_hom_app (F : ContPermFunctor P Q)
    (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    (maySingGammaMap F).hom.app n = ptSingMap (arrowOf (mayMapAt F n)) (mayMapAt_unit F n) := rfl

theorem maySingGammaMap_app (F : ContPermFunctor P Q) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ)
    (σ : (mayAt P n).toContArrowCat.singNerve.obj K) :
    (((maySingGammaMap F).hom.app n).app K).toFun σ = (arrowOf (mayMapAt F n)).singNerveMap.app K σ := rfl

theorem maySingGammaMap_id : maySingGammaMap (ContPermFunctor.id P) = 𝟙 (maySingGamma P) := by
  apply ObjectProperty.hom_ext
  rw [maySingGammaMap_hom, mayGammaMap_id, Functor.whiskerRight_id']
  rfl

theorem maySingGammaMap_comp (F : ContPermFunctor P Q) (G : ContPermFunctor Q R) :
    maySingGammaMap (F.comp G) = maySingGammaMap F ≫ maySingGammaMap G := by
  apply ObjectProperty.hom_ext
  rw [maySingGammaMap_hom, mayGammaMap_comp, Functor.whiskerRight_comp]
  rfl

/-- **Step 1 as a functor of `P`**: `P ↦ 𝒜(-)`, the Γ-category of May's construction, with
`F ↦ mayGammaMap F`. -/
def mayGammaCat :
    ContPermCat.{u} ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ ContPermCat.{u}) where
  obj := mayGammaOnGammaSkeleton
  map F := mayGammaMap F
  map_id P := mayGammaMap_id (P := P)
  map_comp F G := mayGammaMap_comp F G

/-- **The composite as a functor of `P`**: the singular-nerve Γ-space of May's construction. -/
def maySingGammaFunctor : ContPermCat.{u} ⥤ GammaSpace.{u} where
  obj := maySingGamma
  map F := maySingGammaMap F
  map_id P := maySingGammaMap_id (P := P)
  map_comp F G := maySingGammaMap_comp F G

/-- The functor `P ↦ maySingGamma P` is `P ↦ mayGammaCat P ⋙ unitPtSingFunctor`, on objects and
on morphisms. -/
theorem maySingGammaFunctor_comp_ι :
    maySingGammaFunctor ⋙ IsReduced.ι =
      mayGammaCat ⋙ (Functor.whiskeringRight _ _ _).obj unitPtSingFunctor := rfl

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
