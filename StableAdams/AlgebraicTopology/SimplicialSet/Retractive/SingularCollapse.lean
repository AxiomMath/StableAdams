module

public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.CofiberRealization
public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.PointedSingular
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology Set
open StableAdams.ArithmeticFractureSquare.RetBar StableAdams.ArithmeticFractureSquare.NDR StableAdams.SimplicialSpaceRealization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.ArithmeticFractureSquare.SingularCounitTriad
open StableAdams.RetractiveCofiber.RetractiveSpanBar
noncomputable section
namespace StableAdams.RetractiveCofiber.OrdinarySpanFibre

variable (T : TopCat.{0}) (A : Set T) (p : T) (hp : p ∈ A)

def singularInclusion : pointSing (TopCat.of A) ⟨p, hp⟩ ⟶ pointSing T p :=
  pointSingMap (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩) rfl

instance singularInclusion_mono : Mono (singularInclusion T A p hp).f :=
  show Mono (singMap T A) from inferInstance

theorem singularInclusion_carrier :
    nativeCollapseCarrier (singularInclusion T A p hp) = singularCarrier T A :=
  range_toTop_singMap T A

theorem singularInclusion_closedHEP :
    IsClosedHEP.{0} (nativeCollapseCarrier (singularInclusion T A p hp)) := by
  rw [singularInclusion_carrier]
  exact realizedCarrier_isClosedHEP (singSub T A)

theorem singularInclusion_counit_mapsTo :
    MapsTo (sSetTopAdj.counit.app T).hom (nativeCollapseCarrier (singularInclusion T A p hp)) A := by
  rw [singularInclusion_carrier]
  exact counit_mapsTo T A

def singularCollapseCounit :
    C(nativeCollapse (singularInclusion T A p hp), pushP (collapseAttach T A)) :=
  pushMap _ _ (ContinuousMap.id _) (sSetTopAdj.counit.app T).hom
    (singularInclusion_counit_mapsTo T A p hp) (fun _ => rfl)

theorem singularCollapseCounit_left (x : SSet.toTop.obj (TopCat.toSSet.obj T)) :
    singularCollapseCounit T A p hp (Pushout.inB _ x) =
      Pushout.inB _ (sSetTopAdj.counit.app T x) := rfl

theorem singularCollapseCounit_point (x : PUnit) :
    singularCollapseCounit T A p hp (Pushout.inX _ x) = Pushout.inX _ x := rfl

theorem singularCollapseCounit_weak (hA : IsClosedHEP.{0} A) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (singularCollapseCounit T A p hp) := by
  have hs := singularInclusion_closedHEP T A p hp
  apply isWeak_pushMap _ _ (ContinuousMap.id _) (sSetTopAdj.counit.app T).hom
    (singularInclusion_counit_mapsTo T A p hp) (fun _ => rfl) hs.1 hA.1
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.id _ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit T) hs hA
  refine isWeak_of_homeo_square
    (isClosedEmbedding_toTop_singMap T A).isEmbedding.toHomeomorph
    (Homeomorph.refl A) (φ := (sSetTopAdj.counit.app (TopCat.of A)).hom) (fun x => ?_)
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakHomotopyEquivalence_counit _)
  apply Subtype.ext
  exact counit_singMap_apply T A x

def nativeStrictCounit :
    C(SSet.toTop.obj (strictPushout (singularInclusion T A p hp)).E, pushP (collapseAttach T A)) :=
  (singularCollapseCounit T A p hp).comp
    ⟨nativeCollapseHomeo (singularInclusion T A p hp),
      (nativeCollapseHomeo (singularInclusion T A p hp)).continuous⟩

theorem nativeStrictCounit_weak (hA : IsClosedHEP.{0} A) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (nativeStrictCounit T A p hp) :=
  (singularCollapseCounit_weak T A p hp hA).comp
    (isWeak_of_homeomorph (nativeCollapseHomeo (singularInclusion T A p hp)))

theorem nativeStrictCounit_left (x : SSet.toTop.obj (TopCat.toSSet.obj T)) :
    nativeStrictCounit T A p hp (SSet.toTop.map (strictLeft (singularInclusion T A p hp)).f x) =
      Pushout.inB _ (sSetTopAdj.counit.app T x) := by
  change singularCollapseCounit T A p hp (nativeCollapseHomeo _ _) = _
  erw [nativeCollapseHomeo_left]
  rfl

theorem nativeStrictCounit_base (t : SSet.toTop.obj (Δ[0] : SSet.{0})) :
    nativeStrictCounit T A p hp (SSet.toTop.map (strictBase (singularInclusion T A p hp)).f t) =
      Pushout.inX _ PUnit.unit := by
  change singularCollapseCounit T A p hp (nativeCollapseHomeo _ _) = _
  rw [nativeCollapseHomeo_base]
  rfl

end StableAdams.RetractiveCofiber.OrdinarySpanFibre
