module

public import StableAdams.AlgebraicTopology.Picard.DegreeFiber.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LeftBaseArrow
import StableAdams.AlgebraicTopology.SimplicialNerve.FullSubcategory
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory

universe u

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem lmapMap_isIso_of_vertex_lifting {P X : SSet.{u}} (i : P ⟶ X)
    (inj : ∀ K, Function.Injective (i.app K))
    (lift : ∀ K (s : X.obj K) (a : P _⦋0⦌),
      CoherentNerveFullSubcategory.vtx s 0 = i.app (op ⦋0⦌) a → ∃ t, i.app K t = s)
    (x y : P _⦋0⦌) : IsIso (NLMap.lmapMap i x y) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  rw [isIso_iff_bijective]
  constructor
  · intro l r same
    exact Subtype.ext (inj _ (congrArg Subtype.val same))
  · intro s
    obtain ⟨t, ht⟩ := lift (op ⦋K.unop.len + 1⦌) s.val x s.property.1
    have begin : CoherentNerveFullSubcategory.vtx t 0 = x := by
      apply inj (op ⦋0⦌)
      rw [← CoherentNerveFullSubcategory.vtx_app i t, ht]
      exact s.property.1
    have tail : P.map (SimplexCategory.δ (0 : Fin (K.unop.len + 2))).op t =
        P.map (SimplexCategory.const ⦋K.unop.len⦌ ⦋0⦌ 0).op y := by
      apply inj (op ⦋K.unop.len⦌)
      rw [i.naturality_apply, i.naturality_apply, ht]
      exact s.property.2
    exact ⟨⟨t, begin, tail⟩, Subtype.ext ht⟩

private theorem pullbackFst_injective {P X Y Z : SSet.{u}}
    {i : P ⟶ X} {j : P ⟶ Y} {c : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback i j c b)
    (binj : ∀ K, Function.Injective (b.app K)) (K : SimplexCategoryᵒᵖ) :
    Function.Injective (i.app K) := by
  have square := pb.map (SSet.evaluation.obj K)
  have compat (x : P.obj K) : c.app K (i.app K x) = b.app K (j.app K x) :=
    ConcreteCategory.congr_hom square.w x
  intro x y same
  exact Types.ext_of_isPullback square same
    (binj K ((compat x).symm.trans ((congrArg (c.app K) same).trans (compat y))))

private theorem pullbackFst_lift_zero {P X Y Z : SSet.{u}}
    {i : P ⟶ X} {j : P ⟶ Y} {c : X ⟶ Z} {b : Y ⟶ Z} (pb : IsPullback i j c b)
    (read : ∀ K, Z.obj K → ℤ)
    (constant : ∀ {K L} (f : K ⟶ L) (z : Z.obj K), read L (Z.map f z) = read K z)
    (degree : ℤ) (inDegree : ∀ K y, read K (b.app K y) = degree)
    (liftDegree : ∀ K z, read K z = degree → ∃ y, b.app K y = z)
    (K : SimplexCategoryᵒᵖ) (s : X.obj K) (a : P _⦋0⦌)
    (first : CoherentNerveFullSubcategory.vtx s 0 = i.app (op ⦋0⦌) a) : ∃ t, i.app K t = s := by
  have same : c.app (op ⦋0⦌) (i.app (op ⦋0⦌) a) = b.app (op ⦋0⦌) (j.app (op ⦋0⦌) a) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app pb.w (op ⦋0⦌)) a
  have firstDegree : read (op ⦋0⦌) (CoherentNerveFullSubcategory.vtx (c.app K s) 0) = degree := by
    rw [CoherentNerveFullSubcategory.vtx_app, first, same]
    exact inDegree _ _
  have stageDegree : read K (c.app K s) = degree :=
    (constant (SimplexCategory.const ⦋0⦌ K.unop 0).op (c.app K s)).symm.trans firstDegree
  obtain ⟨u, hu⟩ := liftDegree K (c.app K s) stageDegree
  obtain ⟨t, ht, _⟩ := Types.exists_of_isPullback (pb.map (SSet.evaluation.obj K)) s u hu.symm
  exact ⟨t, ht⟩

variable (p : ℕ) [Fact p.Prime] (d : ℤ)

private abbrev coreAt :=
  StableAdams.PicardGammaSpace.InvertibleFiberCore.invertibleCore (presentation p) (monoidalPresentation p)

theorem originalPicardCoreDegreeFiberInclusion_app_injective (K : SimplexCategoryᵒᵖ) :
    Function.Injective ((originalPicardCoreDegreeFiberInclusion p d).app K) :=
  pullbackFst_injective (IsPullback.of_hasPullback (originalPicardCoreToUnary p)
    (ambientPicardUnaryDegreeFiberInclusion p d)) (fun _ _ _ h => Subtype.ext h) K

private theorem degreeFibreInclusion_lift (K : SimplexCategoryᵒᵖ)
    (s : (coreAt p).obj K) (a : (originalPicardCoreDegreeFiber p d) _⦋0⦌)
    (first : CoherentNerveFullSubcategory.vtx s 0 = (originalPicardCoreDegreeFiberInclusion p d).app (op ⦋0⦌) a) :
    ∃ t, (originalPicardCoreDegreeFiberInclusion p d).app K t = s :=
  pullbackFst_lift_zero (IsPullback.of_hasPullback (originalPicardCoreToUnary p)
    (ambientPicardUnaryDegreeFiberInclusion p d)) (ambientPicardUnaryDegree p)
    (fun f z => ambientPicardUnaryDegree_map p f z) d (fun _ y => y.property)
    (fun _ z hz => ⟨⟨z, hz⟩, rfl⟩) K s a first

/-- The left mapping objects of the fixed-degree original Picard core are
the left mapping objects of the actual original localized core at the
same vertices. The map is the one induced by the actual inclusion. -/
theorem originalPicardCoreDegreeFiber_lmapMap_isIso
    (x y : (originalPicardCoreDegreeFiber p d) _⦋0⦌) :
    IsIso (NLMap.lmapMap (originalPicardCoreDegreeFiberInclusion p d) x y) :=
  lmapMap_isIso_of_vertex_lifting _ (originalPicardCoreDegreeFiberInclusion_app_injective p d)
    (degreeFibreInclusion_lift p d) x y

end StableAdams.EvenPicardSpectrum.MayRectification
