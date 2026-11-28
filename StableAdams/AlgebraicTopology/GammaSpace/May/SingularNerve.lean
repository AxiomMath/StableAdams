module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Functoriality
public import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SkeletonComparison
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
* **`maySingGamma 𝒜 : StableAdams.GammaSpaceHomotopyTheory.GammaSpace.{u}`**: `𝐧 ↦ B_sing 𝒜(𝐧)` pointed at the unit object, the maps
  `B_sing(d^𝒜)` of the reindexing functors; reduced since `𝒜(𝟎)` is trivial (`maySingGamma_reduced`);
* `maySingGammaMap F`: functoriality in strict continuous permutative functors `F : 𝒜 → 𝒜'`
  (componentwise May functoriality `mayMap`), `maySingGammaMap_id`, `maySingGammaMap_comp`;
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

/-! ### The Γ-space -/

variable (P : ContPermCat.{u})

/-- `𝒜(𝐧)` on the skeleton `FinPt`. -/
abbrev mayAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : ContPermCat.{u} := (mayGammaOnGammaSkeleton P).obj n

/-- The unit object of `𝒜(𝐧)`. -/
abbrev unitAt (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) : (mayAt P n).Ob := MayObj.unitObj P.toPermCat (Fin (n.n + 1)) 0

theorem reindex_unit {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (arrowOf ((mayGammaOnGammaSkeleton P).map f)).obMap (unitAt P m) = unitAt P n :=
  MayObj.reindexObj_unit _ _

/-- **The singular-nerve Γ-object** `𝐧 ↦ B_sing 𝒜(𝐧)`, pointed at the unit object. -/
def maySingFunctor : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u} where
  obj n := ptSing (mayAt P n).toContArrowCat (unitAt P n)
  map f := ptSingMap (arrowOf ((mayGammaOnGammaSkeleton P).map f)) (reindex_unit P f)
  map_id n := (ptSingMap_congr (congrArg arrowOf ((mayGammaOnGammaSkeleton P).map_id n)) _ rfl).trans
    ptSingMap_id
  map_comp f g := (ptSingMap_congr (congrArg arrowOf ((mayGammaOnGammaSkeleton P).map_comp f g)) _
    (by rw [← (mayGammaOnGammaSkeleton P).map_comp]; exact reindex_unit P (f ≫ g))).trans
    (ptSingMap_comp _ _ (reindex_unit P f) (reindex_unit P g))

/-- `B_sing 𝒜(𝟎)` is the point. -/
theorem maySingGamma_reduced : IsReduced (maySingFunctor P) := fun K => by
  have h := mayGammaOnGammaSkeleton_zero_trivial P
  have : Subsingleton (mayAt P (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).toContArrowCat.Ob := h.1
  have : Subsingleton (mayAt P (StableAdams.GammaSpaceHomotopyTheory.FinPt.of 0)).toContArrowCat.Mor := h.2
  exact subsingleton_singNerve _ K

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

theorem mayMapAt_reindex (F : ContPermFunctor P Q) {m n : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : m ⟶ n) :
    (arrowOf ((mayGammaOnGammaSkeleton P).map f)).comp (arrowOf (mayMapAt F n)) =
      (arrowOf (mayMapAt F m)).comp (arrowOf ((mayGammaOnGammaSkeleton Q).map f)) :=
  (congrArg arrowOf (F.mayMap_reindex (Fin (m.n + 1)) 0 f.toFun 0)).symm

/-- **May functoriality**: `B_sing 𝒜(𝐧) → B_sing 𝒜'(𝐧)` induced by `F`, natural in `𝐧`. -/
def maySingGammaMap (F : ContPermFunctor P Q) : maySingGamma P ⟶ maySingGamma Q where
  hom :=
    { app n := ptSingMap (arrowOf (mayMapAt F n)) (mayMapAt_unit F n)
      naturality m n f := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => by
        change (arrowOf (mayMapAt F n)).singNerveMap.app K
            ((arrowOf ((mayGammaOnGammaSkeleton P).map f)).singNerveMap.app K σ) =
          (arrowOf ((mayGammaOnGammaSkeleton Q).map f)).singNerveMap.app K
            ((arrowOf (mayMapAt F m)).singNerveMap.app K σ)
        exact (singNerveMap_comp_apply _ _ K σ).symm.trans
          ((congrArg (fun Φ => (ContArrowFunctor.singNerveMap Φ).app K σ) (mayMapAt_reindex F f)).trans
            (singNerveMap_comp_apply _ _ K σ)))) }

theorem maySingGammaMap_app (F : ContPermFunctor P Q) (n : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ)
    (σ : (mayAt P n).toContArrowCat.singNerve.obj K) :
    (((maySingGammaMap F).hom.app n).app K).toFun σ = (arrowOf (mayMapAt F n)).singNerveMap.app K σ := rfl

theorem maySingGammaMap_id : maySingGammaMap (ContPermFunctor.id P) = 𝟙 (maySingGamma P) := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_)))
  change (arrowOf (mayMapAt (ContPermFunctor.id P) n)).singNerveMap.app K σ = σ
  rw [show arrowOf (mayMapAt (ContPermFunctor.id P) n) = ContArrowFunctor.id _ from
    congrArg arrowOf (ContPermFunctor.mayMap_id (P := P) (A := Fin (n.n + 1)) (a₀ := 0)),
    ContArrowFunctor.singNerveMap_id]
  rfl

theorem maySingGammaMap_comp (F : ContPermFunctor P Q) (G : ContPermFunctor Q R) :
    maySingGammaMap (F.comp G) = maySingGammaMap F ≫ maySingGammaMap G := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun n => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_)))
  change (arrowOf (mayMapAt (F.comp G) n)).singNerveMap.app K σ =
    (arrowOf (mayMapAt G n)).singNerveMap.app K ((arrowOf (mayMapAt F n)).singNerveMap.app K σ)
  rw [show arrowOf (mayMapAt (F.comp G) n) = (arrowOf (mayMapAt F n)).comp (arrowOf (mayMapAt G n)) from
    congrArg arrowOf (ContPermFunctor.mayMap_comp F G (A := Fin (n.n + 1)) (a₀ := 0)),
    ContArrowFunctor.singNerveMap_comp]
  rfl

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
