module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Skeleton.CoskeletalFiltration
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.SaturatedClass
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Equivariant.FreeCellLifting
import StableAdams.AlgebraicTopology.ModelCategory.Projective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The pointed group model: lifting

Lifting for a group `G` acting on
pointed simplicial sets (`Action PtSSet G`; the case used is `G = Σₙ`):

* `ptGLift`: an equivariant map `i : X → Y` which is a pointed `G`-cofibration
  (`IsPtGCof`: mono with free action off its image) lifts against every equivariant map whose
  underlying map is a trivial Kan fibration;
* `ptGLiftTriv`: if moreover `i` is an underlying weak equivalence it lifts against every
  equivariant map whose underlying map is a Kan fibration.

The first is the free-orbit lifting `hasLiftingProperty_of_free`. The second uses the projective
model structure on diagrams `SingleObj G' ⥤ sSet` (`StableAdams.SectionedFibrationClassification.ProjModel`, with
`G' = ULift G` for universe reasons; `Action sSet G ≌ (SingleObj G' ⥤ sSet)`): a `G`-cofibration
lifts against objectwise trivial fibrations, hence is a projective cofibration; being weak, it is a
projective trivial cofibration, i.e. lifts against objectwise fibrations.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory HomotopicalAlgebra MorphismProperty

universe u

namespace StableAdams.SectionedFibrationClassification.BFGamma.GroupModel

open SSet SSet.modelCategoryQuillen PointedSimplicialSetModel.PointedModel

attribute [local instance] KanQuillen.modelCategory

variable {G : Type} [Group G]

/-- Underlying simplicial `G`-sets. -/
abbrev U : Action PtSSet.{u} G ⥤ Action SSet.{u} G := PtSSet.toSSet.mapAction G

/-- The one-object category of `G`, made `u`-small. -/
abbrev BG (G : Type) [Group G] : Type u := AsSmall.{u} (SingleObj G)

/-- `Action sSet G ≌ (BG ⥤ sSet)`. -/
noncomputable def eqv : Action SSet.{u} G ≌ (BG.{u} G ⥤ SSet.{u}) :=
  (Action.functorCategoryEquivalence SSet.{u} G).trans (AsSmall.equiv.{0, 0, u}.congrLeft)

lemma lift_of_equivalence {C D : Type*} [Category C] [Category D] (e : C ≌ D) {A B X Y : C}
    (i : A ⟶ B) (p : X ⟶ Y) (h : HasLiftingProperty (e.functor.map i) (e.functor.map p)) :
    HasLiftingProperty i p := by
  have h' := (e.toAdjunction.hasLiftingProperty_iff i (e.functor.map p)).1 h
  have e' : CategoryTheory.Arrow.mk (e.inverse.map (e.functor.map p)) ≅ CategoryTheory.Arrow.mk p :=
    CategoryTheory.Arrow.isoMk (e.unitIso.app X).symm (e.unitIso.app Y).symm (e.unitIso.inv.naturality p).symm
  exact (HasLiftingProperty.iff_of_arrow_iso_right i e').1 h'

/-- Lifting problems of pointed `G`-maps reduce to the underlying simplicial `G`-maps. -/
lemma ptLift_of_U {X Y E B : Action PtSSet.{u} G} (i : X ⟶ Y) (p : E ⟶ B)
    (h : HasLiftingProperty ((U (G := G)).map i) ((U (G := G)).map p)) :
    HasLiftingProperty i p := by
  refine ⟨fun {t b} sq => ?_⟩
  have sq' : CommSq ((U (G := G)).map t) ((U (G := G)).map i) ((U (G := G)).map p)
      ((U (G := G)).map b) := ⟨by rw [← Functor.map_comp, sq.w, Functor.map_comp]⟩
  let l := sq'.lift
  have hl₁ : PtSSet.toSSet.map i.hom ≫ l.hom = PtSSet.toSSet.map t.hom :=
    congrArg Action.Hom.hom sq'.fac_left
  have hl₂ : l.hom ≫ PtSSet.toSSet.map p.hom = PtSSet.toSSet.map b.hom :=
    congrArg Action.Hom.hom sq'.fac_right
  have hpt : ∀ n, l.hom.app n (Y.V.obj n).point = (E.V.obj n).point := fun n => by
    rw [← (i.hom.app n).map_point]
    change (PtSSet.toSSet.map i.hom ≫ l.hom).app n (X.V.obj n).point = _
    rw [hl₁]; exact (t.hom.app n).map_point
  refine ⟨⟨⟨⟨liftHom l.hom hpt, fun g => ext_of_toSSet ?_⟩, Action.Hom.ext (ext_of_toSSet ?_),
    Action.Hom.ext (ext_of_toSSet ?_)⟩⟩⟩
  · rw [Functor.map_comp, Functor.map_comp]
    erw [toSSet_map_liftHom]
    exact l.comm g
  · rw [Action.comp_hom, Functor.map_comp]
    erw [toSSet_map_liftHom]
    exact hl₁
  · rw [Action.comp_hom, Functor.map_comp]
    erw [toSSet_map_liftHom]
    exact hl₂

lemma boundary_lift_of_tfibP {E B : PtSSet.{u}} (p : E ⟶ B) (hp : tfibP p) (d : ℕ) :
    HasLiftingProperty (boundary.{u} d).ι (PtSSet.toSSet.map p) := by
  have : Cofibration (boundary.{u} d).ι := by
    rw [HomotopicalAlgebra.cofibration_iff]
    exact monomorphisms.infer_property _
  have : Fibration (PtSSet.toSSet.map p) := by
    rw [HomotopicalAlgebra.fibration_iff]
    exact hp.1
  have : WeakEquivalence (PtSSet.toSSet.map p) := by
    rw [HomotopicalAlgebra.weakEquivalence_iff]
    exact hp.2
  infer_instance

/-- **Equivariant lifting, cofibration against trivial fibration.** -/
theorem ptGLift {X Y E B : Action PtSSet.{u} G} (i : X ⟶ Y) (hi : IsPtGCof Y i.hom)
    (p : E ⟶ B) (hp : tfibP p.hom) : HasLiftingProperty i p := by
  have := hi.1
  have : Mono ((U (G := G)).map i).hom := (cofP_iff _).1 (cofP_of_mono i.hom)
  apply ptLift_of_U
  exact hasLiftingProperty_of_free ((U (G := G)).map i) (fun d y hy g hg => hi.2 _ y hy g hg)
    ((U (G := G)).map p) (fun d => boundary_lift_of_tfibP p.hom hp d)

/-- A pointed `G`-cofibration is a projective cofibration of diagrams on `BG`. -/
lemma projCof_of_ptGCof {X Y : Action PtSSet.{u} G} (i : X ⟶ Y) (hi : IsPtGCof Y i.hom) :
    (CommaRect.Ibd (B := BG.{u} G)).rlp.llp ((eqv (G := G)).functor.map ((U (G := G)).map i)) := by
  intro P Q q hq
  rw [ProjModel.rlp_Ibd] at hq
  rw [(eqv (G := G)).toAdjunction.hasLiftingProperty_iff]
  have := hi.1
  have : Mono ((U (G := G)).map i).hom := (cofP_iff _).1 (cofP_of_mono i.hom)
  exact hasLiftingProperty_of_free ((U (G := G)).map i) (fun d y hy g hg => hi.2 _ y hy g hg)
    ((eqv (G := G)).inverse.map q) (fun d => hq (AsSmall.up.obj (SingleObj.star G)) _
      (boundary_ι_mem_I d))

/-- **Equivariant lifting, trivial cofibration against fibration.** -/
theorem ptGLiftTriv {X Y E B : Action PtSSet.{u} G} (i : X ⟶ Y) (hi : IsPtGCof Y i.hom)
    (hw : weP i.hom) (p : E ⟶ B) (hp : fibP p.hom) : HasLiftingProperty i p := by
  apply ptLift_of_U
  apply lift_of_equivalence (eqv (G := G))
  have hW : ProjModel.Wobj ((eqv (G := G)).functor.map ((U (G := G)).map i)) :=
    fun _ => (weP_iff _).1 hw
  have htc := ProjModel.trivCof_le_Jproj_llp (B := BG.{u} G) _ ⟨projCof_of_ptGCof i hi, hW⟩
  exact htc _ ((ProjModel.rlp_Jproj _).2 (fun _ => (fibP_iff _).1 hp))

end StableAdams.SectionedFibrationClassification.BFGamma.GroupModel
