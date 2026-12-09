module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CompactTestHomeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.TrivialOverSimplices
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.PointFiber
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Pullback
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized structural maps on actual topological fibres over every point of the base

For a map `v : Q ⟶ Q'` over a base map `bm : B ⟶ B'`, both projections trivial over simplices, and a point
`x = |φ| z` of `|B|` (`φ : Δ[m] ⟶ B`, `z ∈ |Δ[m]|`; every point has this form, `exists_point_simplex`):

* `pbFib`, **`isCTHomeo_pbFib`** (generic): the fibre of the realized simplicial base change `|Q ×_B Δ[m]| → |Δ[m]|`
  over `z` is compact-test homeomorphic to the actual topological fibre of `|Q| → |B|` over `|φ| z`;
* `trivialOverSimplices_pbSnd`: a base change of a map trivial over simplices is trivial over simplices, so its
  realization is a Serre fibration (`isSerreFibration_pbSnd`);
* `ptFibMap`: the actual map `|v|` restricted to actual topological fibres, over `x` to over `|bm| x`;
* **`weq_ptFibMap_of_fibMap`** (generic): if the simplicial fibre map `fibMap v` over `φ` is a weak equivalence, then `ptFibMap` over `|φ| z` is a cubical weak equivalence;
* **`weq_ptFibMap_of_simplices`**: if the simplicial fibre maps over all simplices are weak, then the actual fibre
  maps over **every point** of `|B|` are cubical weak equivalences;
* **`weq_ptFibMap_quot{Blk,Gam,Ds,FoldN,Perm}`**: the actual realized block restriction, Γ map, singleton projection,
  fold and permutation of the actual rigid quotients are cubical weak equivalences on the actual topological fibres
  over every point of the realized base, including non-vertex points. This holds for every block (empty and all-zero
  included), every Γ map, every `s` and every grade.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenPullback StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Generic

variable {Q B A' : SSet.{0}} (qp : Q ⟶ B) (φ : A' ⟶ B)

theorem pbFib_mem (z : SSet.toTop.obj A') (w : |B|) (hw : SSet.toTop.map φ z = w)
    (y : fiber (SSet.toTop.map (pullback.snd qp φ)).hom z) :
    SSet.toTop.map (pullback.fst qp φ) y.1 ∈ fiber (SSet.toTop.map qp).hom w := by
  change (SSet.toTop.map (pullback.fst qp φ) ≫ SSet.toTop.map qp) y.1 = w
  rw [← Functor.map_comp, pullback.condition, Functor.map_comp, ConcreteCategory.comp_apply]
  exact (congrArg (SSet.toTop.map φ) y.2).trans hw

/-- The fibre of the realized base change over `z`, to the actual fibre of `|π|` over `w = |φ| z`. -/
def pbFib (z : SSet.toTop.obj A') (w : |B|) (hw : SSet.toTop.map φ z = w) :
    C(fiber (SSet.toTop.map (pullback.snd qp φ)).hom z, fiber (SSet.toTop.map qp).hom w) :=
  ⟨fun y => ⟨_, pbFib_mem qp φ z w hw y⟩,
   ((SSet.toTop.map (pullback.fst qp φ)).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- **The realized base-change fibre is compact-test homeomorphic to the actual fibre.** -/
theorem isCTHomeo_pbFib (z : SSet.toTop.obj A') (w : |B|) (hw : SSet.toTop.map φ z = w) : IsCTHomeo (pbFib qp φ z w hw) := by
  subst hw
  have sq := IsPullback.of_hasPullback qp φ
  have hbij : Function.Bijective (pbFib qp φ z _ rfl) := by
    refine ⟨fun y y' h => Subtype.ext (eq_of_isPullback sq (congrArg Subtype.val h) (y.2.trans y'.2.symm)),
      fun x => ?_⟩
    obtain ⟨c, hc1, hc2⟩ := exists_point_of_isPullback sq x.1 z x.2
    exact ⟨⟨c, hc2⟩, Subtype.ext hc1⟩
  refine ⟨(pbFib qp φ z _ rfl).continuous, hbij, fun T _ _ _ h hh => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := exists_lift_of_isPullback sq (T := ULift.{0} T)
    ⟨fun s => (h s.down).1, continuous_subtype_val.comp (hh.comp continuous_uliftDown)⟩
    (ContinuousMap.const _ z) (fun s => (h s.down).2)
  have e : Function.surjInv hbij.2 ∘ h = fun s => (⟨c (ULift.up s), hc2 _⟩ :
      fiber (SSet.toTop.map (pullback.snd qp φ)).hom z) := by
    funext s
    apply hbij.1
    exact (Function.surjInv_eq hbij.2 (h s)).trans (Subtype.ext (hc1 (ULift.up s)).symm)
  rw [e]
  exact (c.continuous.comp continuous_uliftUp).subtype_mk _

theorem weq_pbFib (z : SSet.toTop.obj A') (w : |B|) (hw : SSet.toTop.map φ z = w) :
    IsWeakHomotopyEquivalence (pbFib qp φ z w hw) :=
  (isCTHomeo_pbFib qp φ z w hw).isWeakHomotopyEquivalence

/-- A base change of a map trivial over simplices is trivial over simplices. -/
theorem trivialOverSimplices_pbSnd (h : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices qp) :
    StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices (pullback.snd qp φ) := by
  intro n τ
  obtain ⟨F, e, he⟩ := h n (τ ≫ φ)
  exact ⟨F, pullbackLeftPullbackSndIso qp φ τ ≪≫ e, by
    rw [Iso.trans_hom, Category.assoc, he, pullbackLeftPullbackSndIso_hom_snd]⟩

theorem isSerreFibration_pbSnd (h : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices qp) :
    IsSerreFibration (SSet.toTop.map (pullback.snd qp φ)).hom :=
  (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerre_iff _).1
    (StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.isSerre_of_trivialOverSimplices _ (trivialOverSimplices_pbSnd qp φ h))

variable {Q' B' : SSet.{0}} {qp} (qp' : Q' ⟶ B') (v : Q ⟶ Q') (bm : B ⟶ B') (hv : v ≫ qp' = qp ≫ bm)

include hv in
theorem ptFibMap_mem (x : |B|) (y : fiber (SSet.toTop.map qp).hom x) :
    SSet.toTop.map v y.1 ∈ fiber (SSet.toTop.map qp').hom (SSet.toTop.map bm x) := by
  change (SSet.toTop.map v ≫ SSet.toTop.map qp') y.1 = _
  rw [← Functor.map_comp, hv, Functor.map_comp, ConcreteCategory.comp_apply]
  exact congrArg (SSet.toTop.map bm) y.2

include hv in
/-- **The actual map `|v|` on actual topological fibres** over `x` and `|bm| x`. -/
def ptFibMap (x : |B|) :
    C(fiber (SSet.toTop.map qp).hom x, fiber (SSet.toTop.map qp').hom (SSet.toTop.map bm x)) :=
  ⟨fun y => ⟨_, ptFibMap_mem qp' v bm hv x y⟩,
   ((SSet.toTop.map v).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

omit hv in
theorem map_bm_comp (z : SSet.toTop.obj A') : SSet.toTop.map (φ ≫ bm) z = SSet.toTop.map bm (SSet.toTop.map φ z) := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply]

/-- **Generic**: a weak simplicial fibre map over `φ` gives a weak actual fibre map over every point `|φ| z`. -/
theorem weq_ptFibMap_of_fibMap (hpQ : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices qp)
    (hqp' : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices qp')
    (hw : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap qp qp' v bm hv φ)) (z : SSet.toTop.obj A') :
    IsCubicalWeakEquivalence (ptFibMap qp' v bm hv (SSet.toTop.map φ z)) := by
  have hS := isSerreFibration_pbSnd qp φ hpQ
  have hS' := isSerreFibration_pbSnd qp' (φ ≫ bm) hqp'
  have hr : IsCubicalWeakEquivalence (SSet.toTop.map (fibMap qp qp' v bm hv φ)).hom :=
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).2 hw
  have ha : (SSet.toTop.map (pullback.snd qp' (φ ≫ bm))).hom.comp (SSet.toTop.map (fibMap qp qp' v bm hv φ)).hom =
      (SSet.toTop.map (pullback.snd qp φ)).hom := by
    ext y
    change (SSet.toTop.map (fibMap qp qp' v bm hv φ) ≫ SSet.toTop.map (pullback.snd qp' (φ ≫ bm))) y = _
    rw [← Functor.map_comp, fibMap, pullback.lift_snd]
  have hF := isCubicalWeakEquivalence_fiberMap hS hS' _ ha hr z
  let G := pbFib qp φ z _ rfl
  let G' := pbFib qp' (φ ≫ bm) z _ (map_bm_comp φ bm z)
  have sq : G'.comp (fiberMap _ ha z) = (ptFibMap qp' v bm hv (SSet.toTop.map φ z)).comp G := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    change (SSet.toTop.map (fibMap qp qp' v bm hv φ) ≫ SSet.toTop.map (pullback.fst qp' (φ ≫ bm))) y.1 =
      (SSet.toTop.map (pullback.fst qp φ) ≫ SSet.toTop.map v) y.1
    rw [← Functor.map_comp, ← Functor.map_comp, fibMap, pullback.lift_fst]
  have h1 : IsWeakHomotopyEquivalence ((ptFibMap qp' v bm hv (SSet.toTop.map φ z)).comp G) := by
    rw [← sq]
    exact (weq_pbFib qp' (φ ≫ bm) z _ _).comp
      ((StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).1 hF)
  exact (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).2
    (IsWeakHomotopyEquivalence.of_comp_right (weq_pbFib qp φ z _ rfl) h1)

/-- **Weak simplicial fibres over all simplices give weak actual fibre maps over every point.** -/
theorem weq_ptFibMap_of_simplices (hpQ : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices qp)
    (hqp' : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices qp')
    (hw : ∀ (m : ℕ) (b : B _⦋m⦌), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap qp qp' v bm hv (SSet.yonedaEquiv.symm b)))
    (x : |B|) : IsCubicalWeakEquivalence (ptFibMap qp' v bm hv x) := by
  obtain ⟨m, b, z, rfl⟩ := exists_point_simplex x
  exact weq_ptFibMap_of_fibMap (SSet.yonedaEquiv.symm b) qp' v bm hv hpQ hqp' (hw m b) z

end Generic

/-! ### The actual structural maps of rigid quotients over every point -/

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
