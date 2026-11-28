module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparison
import all StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewiseComparisonIso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.Degreewise
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite
public import Mathlib.CategoryTheory.Presentable.Type
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Limits
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct
public import Std.Internal.Order.Automation

@[expose] public section

/-!
# Pushout products of based simplicial sets (Tau Ceti model)

* Generic: `PushoutObjObj.arrowIso` (two pushout objects of the same data have isomorphic Leibniz
  maps) and `PushoutObjObj.mapFunctor` (a pushout-preserving functor carries pushout objects).
* `ptPP v j`: the smash pushout product `(B' ∧ K) ⊔_{B ∧ K} (B ∧ L) ⟶ B' ∧ L` of based maps in
  `PointedSSet`, and `ptPP_mono_weak`: if the underlying maps of `v, j` are monomorphisms,
  so is that of `ptPP v j`, and it is a weak equivalence if `v` or `j` is.  Proof: transport
  along `toSimplicialPointed` (an equivalence) and the natural comparison `smashCmpIso` to
  `StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.smashPP_cofibration`.
-/

open CategoryTheory MonoidalCategory Limits Simplicial MorphismProperty

namespace StableAdams.SectionedFibrationClassification.SymSp

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

section generic

variable {C₁ C₂ C₃ D : Type*} [Category C₁] [Category C₂] [Category C₃] [Category D]
  {F : C₁ ⥤ C₂ ⥤ C₃} {X₁ Y₁ : C₁} {f₁ : X₁ ⟶ Y₁} {X₂ Y₂ : C₂} {f₂ : X₂ ⟶ Y₂}

/-- Two pushout objects of the same data have isomorphic Leibniz maps. -/
noncomputable def ptoArrowIso (sq sq' : F.PushoutObjObj f₁ f₂) :
    CategoryTheory.Arrow.mk sq.ι ≅ CategoryTheory.Arrow.mk sq'.ι :=
  CategoryTheory.Arrow.isoMk (sq.isPushout.isoIsPushout _ _ sq'.isPushout) (Iso.refl _) (by
    change _ ≫ sq'.ι = sq.ι ≫ 𝟙 _
    apply sq.hom_ext
    · simp
    · simp)

/-- A pushout-preserving functor carries pushout objects. -/
noncomputable def ptoMap (sq : F.PushoutObjObj f₁ f₂) (H : C₃ ⥤ D)
    [PreservesColimitsOfShape WalkingSpan H] :
    (F ⋙ (Functor.whiskeringRight C₂ C₃ D).obj H).PushoutObjObj f₁ f₂ where
  pt := H.obj sq.pt
  inl := H.map sq.inl
  inr := H.map sq.inr
  isPushout := sq.isPushout.map H
  ι := H.map sq.ι
  inl_ι := by simp [← H.map_comp]
  inr_ι := by simp [← H.map_comp]

end generic

lemma mono_weak_of_arrowIso' {A B A' B' : SSet.{0}} {f : A ⟶ B} {g : A' ⟶ B'}
    (e : CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk g) :
    (Mono g → Mono f) ∧ (SSetW.IsWeakEquivalence g → SSetW.IsWeakEquivalence f) := by
  have hf : f = e.hom.left ≫ g ≫ e.inv.right := by
    have w : e.hom.left ≫ g = f ≫ e.hom.right := e.hom.w
    calc f = f ≫ (e.hom ≫ e.inv).right := by simp
      _ = _ := by rw [CategoryTheory.Arrow.comp_right, ← Category.assoc, ← w, Category.assoc]
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · rw [hf]
    have : IsIso e.hom.left := inferInstance
    have : IsIso e.inv.right := inferInstance
    infer_instance
  · rw [hf]
    exact (SSetW.isWeakEquivalence_of_isIso _).comp (hg.comp (SSetW.isWeakEquivalence_of_isIso _))

/-- The smash bifunctor of `PtSSet`, precomposed with `toSimplicialPointed`. -/
noncomputable def smashSP : PointedSSet.{0} ⥤ PointedSSet.{0} ⥤ PtSSet.{0} where
  obj X :=
    { obj := fun Y => PtSSet.smash (PointedSSet.toSimplicialPointed.obj X)
        (PointedSSet.toSimplicialPointed.obj Y)
      map := fun g => PtSSet.smashMap (𝟙 _) (PointedSSet.toSimplicialPointed.map g)
      map_id := fun Y => by
        rw [CategoryTheory.Functor.map_id]
        exact NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)
      map_comp := fun g g' => by
        rw [CategoryTheory.Functor.map_comp, smashMap_comp, Category.id_comp] }
  map f :=
    { app := fun Y => PtSSet.smashMap (PointedSSet.toSimplicialPointed.map f) (𝟙 _)
      naturality := fun Y Y' g => by
        change PtSSet.smashMap _ _ ≫ PtSSet.smashMap _ _ = PtSSet.smashMap _ _ ≫ PtSSet.smashMap _ _
        rw [smashMap_comp, smashMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
          Category.comp_id] }
  map_id X := by
    ext Y : 2
    change PtSSet.smashMap _ _ = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
    exact NatTrans.ext (funext fun _ => PointedSmash.hom_ext fun _ _ => rfl)
  map_comp f f' := by
    ext Y : 2
    change PtSSet.smashMap _ _ = PtSSet.smashMap _ _ ≫ PtSSet.smashMap _ _
    rw [CategoryTheory.Functor.map_comp, smashMap_comp, Category.id_comp]

/-- `toSimplicialPointed` after the smash of `PointedSSet`. -/
noncomputable abbrev smashTS : PointedSSet.{0} ⥤ PointedSSet.{0} ⥤ PtSSet.{0} :=
  curriedTensor PointedSSet.{0} ⋙
    (Functor.whiskeringRight PointedSSet.{0} PointedSSet.{0} PtSSet.{0}).obj
      PointedSSet.toSimplicialPointed

/-- The natural comparison `smashSP ≅ smashTS`. -/
@[no_expose] noncomputable def smashSPIso : smashSP ≅ smashTS :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => smashCmpIso X Y) (fun {Y Y'} g => by
      have := smashCmp_natural (𝟙 X) g
      rw [CategoryTheory.Functor.map_id, id_tensorHom] at this
      exact this))
    (fun {X X'} f => by
      ext Y : 2
      have := smashCmp_natural f (𝟙 Y)
      rw [CategoryTheory.Functor.map_id, tensorHom_id] at this
      exact this)

instance : PreservesColimitsOfShape WalkingSpan PointedSSet.toSimplicialPointed.{0} := by
  rw [← PointedSSet.simplicialPointedEquivalence_functor]
  infer_instance

/-- **The smash pushout product** of based maps in the Tau Ceti model. -/
noncomputable abbrev ptPPsq {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ L) :=
  Functor.PushoutObjObj.ofHasPushout (curriedTensor PointedSSet.{0}) v j

/-- The Leibniz map of `ptPPsq`. -/
noncomputable abbrev ptPP {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ L) :=
  (ptPPsq v j).ι

/-- **Pointed pushout-product theorem in the Tau Ceti model.** -/
theorem ptPP_mono_weak {B B' K L : PointedSSet.{0}} (v : B ⟶ B') (j : K ⟶ L)
    (hv : Mono v.right) (hj : Mono j.right) :
    Mono (ptPP v j).right ∧ (SSetW.IsWeakEquivalence v.right ∨ SSetW.IsWeakEquivalence j.right →
      SSetW.IsWeakEquivalence (ptPP v j).right) := by
  let sq2 := ptoMap (ptPPsq v j) PointedSSet.toSimplicialPointed
  let sq1 := sq2.ofNatIso smashSPIso.symm
  let sq0 := Functor.PushoutObjObj.ofHasPushout smashSP v j
  have e : CategoryTheory.Arrow.mk sq1.ι ≅ CategoryTheory.Arrow.mk sq0.ι := ptoArrowIso sq1 sq0 |>.trans
    (Iso.refl _)
  have H := smashPP_cofibration (PointedSSet.toSimplicialPointed.map v)
    (PointedSSet.toSimplicialPointed.map j) hv hj
  have e' := PtSSet.toSSet.mapArrow.mapIso e
  have M := mono_weak_of_arrowIso' (f := PtSSet.toSSet.map sq1.ι)
    (g := PtSSet.toSSet.map sq0.ι) e'
  have h0 : sq0.ι = smashPP (PointedSSet.toSimplicialPointed.map v)
      (PointedSSet.toSimplicialPointed.map j) := rfl
  have h1 : PtSSet.toSSet.map sq1.ι = (ptPP v j).right ≫
      PtSSet.toSSet.map ((smashSPIso.symm.hom.app B').app L) := rfl
  have iso1 : IsIso (PtSSet.toSSet.map ((smashSPIso.symm.hom.app B').app L)) := inferInstance
  rw [h0] at M
  refine ⟨?_, fun hw => ?_⟩
  · have := M.1 H.1
    rw [h1] at this
    exact @mono_of_mono _ _ _ _ _ _ _ this
  · have := M.2 (H.2 hw)
    rw [h1] at this
    exact SSetW.IsWeakEquivalence.of_comp_left (@SSetW.isWeakEquivalence_of_isIso _ _ _ iso1) this

end StableAdams.SectionedFibrationClassification.SymSp
