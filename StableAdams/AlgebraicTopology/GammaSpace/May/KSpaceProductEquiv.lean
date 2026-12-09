module

public import StableAdams.AlgebraicTopology.GammaSpace.May.KSpaceCategory
public import StableAdams.Topology.Algebra.Monoid.CGWHProduct
import Mathlib.Algebra.Order.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.Coordinates

@[expose] public section

/-!
# The product equivalence for the k-native forward May category

For a permutative category `𝒜` internal to k-spaces (no separation axiom), restriction to singletons
`P : 𝒜(A) → 𝒜^{A∖a₀}` and the ordered-tensor section `J` are continuous internal functors with `PJ = 1`, where
`𝒜^{A∖a₀} = piK 𝒜 (A ∖ a₀)` is the finite k-product internal category; May's iterated forward comparisons give a
continuous internal natural transformation `γ : 1 ⇒ JP` (`gammaContNatTrans`). No continuous inverse
family is used. These are the `ContPermCat` statements, with the same formulas, for `KPermCat`.
-/

open CategoryTheory TopologicalSpace Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.KBar RigidSubset Shuffle

section Pi

variable (C : KArrowCat.{u}) (ι : Type)

/-- The finite k-product of an internal category in CGWH spaces. -/
def piK : KArrowCat.{u} where
  Ob := KPi fun _ : ι => C.Ob
  Mor := KPi fun _ : ι => C.Mor
  src f := show ι → C.Ob from fun i => C.src ((show ι → C.Mor from f) i)
  tgt f := show ι → C.Ob from fun i => C.tgt ((show ι → C.Mor from f) i)
  ident a := show ι → C.Mor from fun i => C.ident ((show ι → C.Ob from a) i)
  comp f g h := show ι → C.Mor from fun i =>
    C.comp ((show ι → C.Mor from f) i) ((show ι → C.Mor from g) i) (congrFun h i)
  src_ident a := funext fun i => C.src_ident _
  tgt_ident a := funext fun i => C.tgt_ident _
  src_comp f g h := funext fun i => C.src_comp _ _ _
  tgt_comp f g h := funext fun i => C.tgt_comp _ _ _
  ident_comp f := funext fun i => C.ident_comp _
  comp_ident f := funext fun i => C.comp_ident _
  assoc f g k h₁ h₂ := funext fun i => C.assoc _ _ _ _ _
  topOb := inferInstance
  topMor := inferInstance
  cgOb := inferInstance
  cgMor := inferInstance
  continuous_src := continuous_toKPi _ fun i => C.continuous_src.comp (continuous_kpi_apply i)
  continuous_tgt := continuous_toKPi _ fun i => C.continuous_tgt.comp (continuous_kpi_apply i)
  continuous_ident := continuous_toKPi _ fun i => C.continuous_ident.comp (continuous_kpi_apply i)
  continuous_comp := by
    let D := {p : KPi (fun _ : ι => C.Mor) × KPi (fun _ : ι => C.Mor) //
      (fun i => C.tgt ((show ι → C.Mor from p.1) i)) = fun i => C.src ((show ι → C.Mor from p.2) i)}
    change Continuous fun q : KSpace D => (show KPi fun _ : ι => C.Mor from fun i =>
      C.comp ((show ι → C.Mor from (show D from q).1.1) i) ((show ι → C.Mor from (show D from q).1.2) i)
        (congrFun (show D from q).2 i))
    refine continuous_toKPi _ fun i => ?_
    have hv : Continuous fun q : KSpace D => (show D from q) := continuous_kspace_val
    have h₁ : Continuous fun q : KSpace D => (show ι → C.Mor from (show D from q).1.1) i :=
      (continuous_kpi_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp hv))
    have h₂ : Continuous fun q : KSpace D => (show ι → C.Mor from (show D from q).1.2) i :=
      (continuous_kpi_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp hv))
    let E := {p : C.Mor × C.Mor // C.tgt p.1 = C.src p.2}
    have hE : Continuous fun q : KSpace D => (show KSpace E from
        (⟨((show ι → C.Mor from (show D from q).1.1) i, (show ι → C.Mor from (show D from q).1.2) i),
          congrFun (show D from q).2 i⟩ : E)) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace D) E _).1 ((h₁.prodMk h₂).subtype_mk _)
    exact (show Continuous fun p : KSpace E => C.comp (show E from p).1.1 (show E from p).1.2
      (show E from p).2 from C.continuous_comp).comp hE

end Pi

open RigidSubset Shuffle

variable {P : KPermCat.{u}} {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A}

lemma continuous_mapVal_cont {T : Type u} [TopologicalSpace T] [UCompactlyGeneratedSpace.{u} T]
    {ι : Type*} {y z : T → ι → P.Obj} (φ : ∀ w k, y w k ⟶ z w k)
    (hφ : ∀ k, Continuous fun w => ((φ w k : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    ∀ l : List ι, Continuous fun w => mapVal (φ w) l := by
  intro l
  induction l with
  | nil => exact (continuous_const : Continuous fun _ : T => P.ident P.unit)
  | cons k l ih => exact KPC.continuous_tensorMor_fam (hφ k) ih

omit [DecidableEq A] [LinearOrder A] in
lemma mapVal_congr_val {ι : Type*} {y z y' z' : ι → P.Obj} (φ : ∀ k, y k ⟶ z k) (ψ : ∀ k, y' k ⟶ z' k)
    (h : ∀ k, ((φ k : _ ⟶ _) : ArrowCat.Hom _ _ _).val = ((ψ k : _ ⟶ _) : ArrowCat.Hom _ _ _).val) :
    ∀ l : List ι, mapVal φ l = mapVal ψ l := by
  intro l
  induction l with
  | nil => rfl
  | cons k l ih => rw [mapVal_cons, mapVal_cons, h k, ih]

omit [DecidableEq A] [LinearOrder A] in
lemma continuous_toKSpace_of {X Y : Type u} [TopologicalSpace X] [UCompactlyGeneratedSpace.{u} X]
    [TopologicalSpace Y] {f : X → Y} (hf : Continuous f) : Continuous fun x => (show KSpace Y from f x) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X Y f).1 hf

instance (P : KPermCat.{u}) (A : Type) [DecidableEq A] (a₀ : A) : UCompactlyGeneratedSpace.{u} (mayK P A a₀).Ob :=
  (mayK P A a₀).cgOb
instance (P : KPermCat.{u}) (A : Type) [DecidableEq A] (a₀ : A) : UCompactlyGeneratedSpace.{u} (mayK P A a₀).Mor :=
  (mayK P A a₀).cgMor

variable (P A a₀) in
/-- The product internal category `𝒜^{A ∖ a₀}`. -/
abbrev prodCat : KArrowCat.{u} := piK P.toKArrowCat {s : A // s ≠ a₀}

variable (P A a₀) in
/-- **Restriction to singletons as a continuous internal functor** `P : 𝒜(A) → 𝒜^{A ∖ a₀}`. -/
def restrictionCont :
    KArrowFunctor (mayK P A a₀) (prodCat P A a₀) where
  obMap a := show {s : A // s ≠ a₀} → P.Ob from fun s =>
    (show MayObj P.toPermCat A a₀ from a).ob (single s)
  morMap f := show {s : A // s ≠ a₀} → P.Mor from fun s =>
    (show MayArr P.toPermCat A a₀ from f).cv (single s)
  continuous_obMap := by
    exact continuous_toKPi _ fun s => continuous_ob (single s)
  continuous_morMap := by
    exact continuous_toKPi _ fun s => continuous_cv (single s)
  src_morMap f := funext fun s => MayArr.src_cv _ _
  tgt_morMap f := funext fun s => MayArr.tgt_cv _ _
  morMap_ident _ := rfl
  morMap_comp f g h := funext fun s => (MayArr.cv_comp f g h _).trans rfl

/-- The section on arrows: the ordered tensor of a family of arrows. -/
def sectionArr (φ : {s : A // s ≠ a₀} → P.Mor) : MayArr P.toPermCat A a₀ :=
  ⟨sectionObj (fun s => (P.src (φ s) : P.Obj)), sectionObj (fun s => (P.tgt (φ s) : P.Obj)),
    sectionHom (fun s => (⟨φ s, rfl, rfl⟩ : (P.src (φ s) : P.Obj) ⟶ P.tgt (φ s)))⟩

lemma sectionArr_cv (φ : {s : A // s ≠ a₀} → P.Mor) (S : RigidSubset A a₀) :
    (sectionArr φ).cv S = mapVal (fun s => (⟨φ s, rfl, rfl⟩ : (P.src (φ s) : P.Obj) ⟶ P.tgt (φ s)))
      (ordList S) := rfl

variable (P A a₀) in
/-- **The ordered-tensor section as a continuous internal functor** `J : 𝒜^{A ∖ a₀} → 𝒜(A)`. -/
def sectionCont :
    KArrowFunctor (prodCat P A a₀) (mayK P A a₀) where
  obMap x := show KMayTop P A a₀ from sectionObj (P := P.toPermCat) (show {s : A // s ≠ a₀} → P.Obj from x)
  morMap φ := show KMayArrTop P A a₀ from sectionArr (show {s : A // s ≠ a₀} → P.Mor from φ)
  continuous_obMap := continuous_sectionObj
  continuous_morMap := by
    have := (prodCat P A a₀).cgMor
    refine continuous_toMayArrTop _ ?_ ?_ fun S => ?_
    · exact continuous_sectionObj.comp (continuous_toKSpace_of
        (continuous_pi fun s => P.continuous_src.comp (continuous_kpi_apply s)))
    · exact continuous_sectionObj.comp (continuous_toKSpace_of
        (continuous_pi fun s => P.continuous_tgt.comp (continuous_kpi_apply s)))
    · exact continuous_mapVal_cont _ (fun s => continuous_kpi_apply s) _
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident x := MayArr.ext_cv (congrArg sectionObj (funext fun s => P.src_ident _))
    (congrArg sectionObj (funext fun s => P.tgt_ident _)) fun S => by
      change mapVal _ (ordList S) = P.ident _
      rw [mapVal_of_ident _ (fun s => congrArg P.ident (P.src_ident _).symm)]
      exact congrArg P.ident (congrArg (fun y => tensorFam y (ordList S)) (funext fun s => P.src_ident _))
  morMap_comp f g h := MayArr.ext_cv (congrArg sectionObj (funext fun s => P.src_comp _ _ _))
    (congrArg sectionObj (funext fun s => P.tgt_comp _ _ _)) fun S => by
    refine Eq.trans ?_ (MayArr.cv_comp _ _ _ S).symm
    change mapVal _ (ordList S) = P.comp (mapVal _ (ordList S)) (mapVal _ (ordList S)) _
    let φ' : ∀ s, (P.src ((show {s : A // s ≠ a₀} → P.Mor from f) s) : P.Obj) ⟶
        P.src ((show {s : A // s ≠ a₀} → P.Mor from g) s) := fun s =>
      ⟨(show {s : A // s ≠ a₀} → P.Mor from f) s, rfl, congrFun h s⟩
    let ψ' : ∀ s, (P.src ((show {s : A // s ≠ a₀} → P.Mor from g) s) : P.Obj) ⟶
        P.tgt ((show {s : A // s ≠ a₀} → P.Mor from g) s) := fun s =>
      ⟨(show {s : A // s ≠ a₀} → P.Mor from g) s, rfl, rfl⟩
    have := congrArg (fun φ => ((φ : _ ⟶ _) : ArrowCat.Hom _ _ _).val) (mapFam_comp φ' ψ' (ordList S))
    refine Eq.trans (b := mapVal (fun s => φ' s ≫ ψ' s) (ordList S)) ?_ (this.trans ?_)
    · apply mapVal_congr_val; intro s; rfl
    · refine ArrowCat.comp_congr P.toArrowCat ?_ ?_ _
      · apply mapVal_congr_val; intro s; rfl
      · apply mapVal_congr_val; intro s; rfl

/-- **`PJ = 1` on objects.** -/
theorem restriction_section_obMap (x : (prodCat P A a₀).Ob) :
    (restrictionCont P A a₀).obMap ((sectionCont P A a₀).obMap x) = x :=
  funext fun s => sectionObj_ob_single (x := (show {s : A // s ≠ a₀} → P.Obj from x)) s

/-- **`PJ = 1` on arrows.** -/
theorem restriction_section_morMap (φ : (prodCat P A a₀).Mor) :
    (restrictionCont P A a₀).morMap ((sectionCont P A a₀).morMap φ) = φ := by
  funext s
  change mapVal _ (ordList (single s)) = _
  rw [ordList_single]
  exact P.tensorMor_unit _

/-- May's comparison `γ_a : a → J(P a)` as a total arrow. -/
def gammaArr (a : KMayTop P A a₀) : KMayArrTop P A a₀ :=
  ⟨a, (restriction P.toPermCat A a₀ ⋙ maySection P.toPermCat A a₀).obj a, gammaHom a⟩

/-- **`γ : 1 ⇒ JP` is a continuous internal natural transformation**: a continuous map from objects
to total arrows with source the object and target `J(P a)`, natural in total arrows. -/
theorem gammaArr_continuous_natural :
    Continuous (gammaArr (P := P) (A := A) (a₀ := a₀)) ∧
    (∀ a, (gammaArr (P := P) (A := A) (a₀ := a₀) a).src = a) ∧
    (∀ a, (show MayArr P.toPermCat A a₀ from gammaArr (P := P) (A := A) (a₀ := a₀) a).tgt =
      (sectionCont P A a₀).obMap ((restrictionCont P A a₀).obMap a)) ∧
    (∀ f : MayArr P.toPermCat A a₀,
      MayArr.comp f (gammaArr (P := P) (A := A) (a₀ := a₀) f.tgt) rfl =
        MayArr.comp (gammaArr (P := P) (A := A) (a₀ := a₀) f.src)
          ((sectionCont P A a₀).morMap ((restrictionCont P A a₀).morMap f)) (by
            change sectionObj _ = sectionObj _
            exact congrArg sectionObj (funext fun s => (MayArr.src_cv f (single s)).symm))) := by
  refine ⟨continuous_toMayArrTop _ continuous_id ?_ fun S => continuous_gammaApp S, fun _ => rfl,
    fun _ => rfl, fun f => ?_⟩
  · exact continuous_sectionObj.comp continuous_restriction_obj
  · refine MayArr.ext_cv rfl (congrArg sectionObj (funext fun s => (MayArr.tgt_cv f (single s)).symm))
      fun S => ?_
    refine (MayArr.cv_comp _ _ _ S).trans (Eq.trans ?_ (MayArr.cv_comp _ _ _ S).symm)
    have hn := congrArg (fun φ => ((((φ : MayObj.Hom _ _).app S) : _ ⟶ _) : ArrowCat.Hom _ _ _).val)
      ((gamma P.toPermCat A a₀).naturality (show f.src ⟶ f.tgt from f.hom))
    refine hn.trans ?_
    change P.comp _ (mapVal _ (ordList S)) _ = P.comp _ (mapVal _ (ordList S)) _
    refine ArrowCat.comp_congr P.toArrowCat rfl ?_ _
    apply mapVal_congr_val; intro s; rfl

section Continuous

variable {P : KPermCat.{u}} {A : Type} [DecidableEq A] [LinearOrder A] {a₀ : A}

variable (P A a₀) in
/-- May's `γ` as a continuous natural transformation `1 ⇒ JP` of continuous internal functors. -/
def gammaContNatTrans :
    KArrowFunctor.ContNatTrans (KArrowFunctor.id (mayK P A a₀))
      ((restrictionCont P A a₀).comp (sectionCont P A a₀)) where
  app := gammaArr
  continuous_app := gammaArr_continuous_natural.1
  src_app _ := rfl
  tgt_app _ := rfl
  naturality f := gammaArr_continuous_natural.2.2.2 f

variable (P A a₀) in
/-- `PJ = 1` as continuous internal functors. -/
theorem section_comp_restriction :
    (sectionCont P A a₀).comp (restrictionCont P A a₀) = KArrowFunctor.id _ :=
  kfunctor_ext (funext restriction_section_obMap) (funext restriction_section_morMap)

end Continuous

end StableAdams.ConnectiveComplexKTheory.MayGamma
