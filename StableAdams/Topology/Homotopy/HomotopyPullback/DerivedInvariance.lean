module

public import StableAdams.Topology.Homotopy.HomotopyPullback.CospanDiagramWhiskering
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Pointed.Comparison
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.FinitelyGeneratedHomology
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.CospanComparison
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.KanReplacement
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.HomotopyPullback.MappingPathZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Derived-pullback invariance without a strict source point

The mapping-path homotopy pullback `hoPullback r l` is the strict pullback of `l` along the Serre
fibration `endpointMap r`. A point of it is a strict point of the mapping-path cospan
`(endpointMap r, l)`, whereas it is in general NOT a strict point of `(r, l)`.

* `hoStrict r l : hoPullback r l → hoPullback (endpointMap r) l`, the inclusion by constant paths, is a
  weak equivalence for every cospan (`isCubicalWeakEquivalence_hoStrict`; fiberwise comparison over
  `C`), and is natural for maps of cospans (`hoStrict_natural`).
* `MVSurj.endpoint`: Mayer–Vietoris surjectivity passes from `(r, l)` to `(endpointMap r, l)`.
* **`isCubicalWeakEquivalence_hoPbMap_of_target`**: for a map of cospans whose three components are
  weak homotopy equivalences, into a target cospan with simply connected spaces and homotopy pullback
  and Mayer–Vietoris surjectivity at one strict target point, the induced map of homotopy pullbacks
  is a weak equivalence. No point, connectivity or Mayer–Vietoris hypothesis is placed on the source;
  in particular no strict equation `r y₀ = l c₀`.
* `hoPbNat_app_weq_canon_kan_derived`: the application to cospan diagrams over the canonical
  arithmetic cospan of the Kan replacement, without a strict source point.
-/

open CategoryTheory Simplicial
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.StrictLocalizationHomotopy StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.SphereDegree
  StableAdams.ArithmeticFractureSquare.ReducedLocalization StableAdams.ArithmeticFractureSquare.CompactTest
open scoped Topology unitInterval

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP

section Strict

variable {Y B C : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]

/-- **The inclusion of the homotopy pullback into the mapping-path homotopy pullback** by constant
paths. -/
def hoStrict (r : C(Y, B)) (l : C(C, B)) : C(hoPullback r l, hoPullback (endpointMap r) l) :=
  hoLift (endpointMap r) l (hoSnd r l) (hoFst r l) (pullback_square l (endpointMap r))

/-- **`hoStrict` is a weak equivalence.** -/
theorem isCubicalWeakEquivalence_hoStrict (r : C(Y, B)) (l : C(C, B)) :
    IsCubicalWeakEquivalence (hoStrict r l) := by
  have hκ : (hoFst (endpointMap r) l).comp (hoStrict r l) = hoFst r l := rfl
  refine isCubicalWeakEquivalence_of_fiberMap (isSerreFibration_hoFst r l)
    (isSerreFibration_hoFst (endpointMap r) l) (hoStrict r l) hκ fun c => ?_
  have hf := isCubicalWeakEquivalence_fiberMap_ho r l c
  have hg := isCubicalWeakEquivalence_fiberMap_ho (endpointMap r) l c
  have hh := isCubicalWeakEquivalence_fiberMap (isSerreFibration_endpointMap r)
    (isSerreFibration_endpointMap (endpointMap r)) (mappingPathConst (endpointMap r))
    (endpointMap_comp_const _) (isCubicalWeakEquivalence_mappingPathConst _) (l c)
  have sq : (fiberMapOver (hoSnd (endpointMap r) l) l
        (pullback_square l (endpointMap (endpointMap r))) c).comp (fiberMap (hoStrict r l) hκ c) =
      (fiberMap (mappingPathConst (endpointMap r)) (endpointMap_comp_const _) (l c)).comp
        (fiberMapOver (hoSnd r l) l (pullback_square l (endpointMap r)) c) :=
    ContinuousMap.ext fun _ => rfl
  refine hg.of_comp ?_
  rw [sq]
  exact hh.comp hf

variable {Y' B' C' : Type*} [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
  (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
  (h2 : l'.comp c = b.comp l)

/-- **Naturality of `hoStrict`** for maps of cospans. -/
theorem hoStrict_natural :
    (hoStrict r' l').comp (hoPbMap a b c h1 h2) =
      (hoPbMap (mappingPathMap a b h1) b c (endpointMap_mappingPathMap a b h1) h2).comp
        (hoStrict r l) :=
  ContinuousMap.ext fun _ => Subtype.ext (Prod.ext rfl (mappingPath_ext rfl fun _ => rfl))

end Strict

/-- **Mayer–Vietoris surjectivity passes to the mapping-path cospan.** -/
theorem MVSurj.endpoint {Y B C : Type*} [TopologicalSpace Y] [TopologicalSpace B]
    [TopologicalSpace C] {r : C(Y, B)} {l : C(C, B)} {y₀ : Y} {c₀ : C} {h₀ : r y₀ = l c₀} {m : ℕ}
    (H : MVSurj r l y₀ c₀ h₀ m) :
    MVSurj (endpointMap r) l (mappingPathConst r y₀) c₀ h₀ m := by
  intro w
  obtain ⟨y, c, hw⟩ := H w
  refine ⟨StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (mappingPathConst r) rfl y, c, ?_⟩
  rw [hw, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply]
  congr 1
  exact (endpoint_const r l h₀ (m + 2) h₀ y).symm

/-- **Derived-pullback invariance under three weak equivalences, with no source point.** -/
theorem isCubicalWeakEquivalence_hoPbMap_of_target {Y B C Y' B' C' : Type u}
    [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
    [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
    {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
    (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
    (h2 : l'.comp c = b.comp l) (ha : IsWeakHomotopyEquivalence a)
    (hb : IsWeakHomotopyEquivalence b) (hc : IsWeakHomotopyEquivalence c)
    [SimplyConnectedSpace Y'] [SimplyConnectedSpace B'] [SimplyConnectedSpace C']
    [SimplyConnectedSpace (hoPullback r' l')]
    {y₁ : Y'} {c₁ : C'} {h₁ : r' y₁ = l' c₁} (hT : ∀ m, MVSurj r' l' y₁ c₁ h₁ m) :
    IsCubicalWeakEquivalence (hoPbMap a b c h1 h2) := by
  have ca := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence ha
  have cb := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hb
  have cc := StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence hc
  -- a point of the source homotopy pullback
  obtain ⟨y, -⟩ := ca.1 y₁
  obtain ⟨c₀, -⟩ := cc.1 c₁
  have hB : Joined (r y) (l c₀) := cb.2.1 _ _ (PathConnectedSpace.joined _ _)
  let γ := hB.somePath
  let z : hoPullback r l := ⟨(c₀, ⟨(y, γ.toContinuousMap), γ.source⟩), γ.target.symm⟩
  -- the mapping-path cospans
  let aM := mappingPathMap a b h1
  have h1M : (endpointMap r').comp aM = b.comp (endpointMap r) := endpointMap_mappingPathMap a b h1
  have caM : IsCubicalWeakEquivalence aM := by
    refine (isCubicalWeakEquivalence_mappingPathPr r').of_comp ?_
    rw [mappingPathPr_mappingPathMap]
    exact ca.comp (isCubicalWeakEquivalence_mappingPathPr r)
  have : SimplyConnectedSpace (mappingPath r') :=
    StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.simplyConnectedSpace_of_weq (mappingPathConst r') (isCubicalWeakEquivalence_mappingPathConst r')
  have : SimplyConnectedSpace (hoPullback (endpointMap r') l') :=
    StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber.simplyConnectedSpace_of_weq (hoStrict r' l') (isCubicalWeakEquivalence_hoStrict r' l')
  have hT' : ∀ m, MVSurj (endpointMap r') l' (aM z.1.2) (c z.1.1)
      (hoBase' aM b c h1M h2 z.2.symm) m := fun m =>
    MVSurj.of_basepoint _ (MVSurj.endpoint (hT m))
  have hM := (transfer_of_target aM b c h1M h2
    (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence caM)
    hb hc z.2.symm hT').2.2
  have hsq := hoStrict_natural a b c h1 h2
  refine (isCubicalWeakEquivalence_hoStrict r' l').of_comp ?_
  rw [hsq]
  exact hM.comp (isCubicalWeakEquivalence_hoStrict r l)

variable {J : Type w} [Category.{v} J] (p : ℕ) [_root_.Fact p.Prime]

/-- **The comparison into the canonical cospan of the Kan replacement, with no source point**: at
every object of an arbitrary diagram with simply connected realization of finite integral homology,
a cospan map whose three components are weak homotopy equivalences induces a weak equivalence of
homotopy pullbacks. -/
theorem hoPbNat_app_weq_canon_kan_derived {E : CospanDiag.{w, v, u} J} {D : J ⥤ SSet.{u}}
    (F : CospanDiagHom E ((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet))) (j : J)
    (x : (D.obj j) _⦋0⦌) [SimplyConnectedSpace (SSet.toTop.obj (D.obj j))]
    (hH : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj (D.obj j))) n))
    (ha : IsWeakHomotopyEquivalence (F.a.app j).hom)
    (hb : IsWeakHomotopyEquivalence (F.b.app j).hom)
    (hc : IsWeakHomotopyEquivalence (F.c.app j).hom) :
    IsCubicalWeakEquivalence (F.hoPbNat.app j).hom := by
  let X : PtSp.{u} := ⟨SSet.toTop.obj (D.obj j), vPt (D.obj j) x⟩
  have : SimplyConnectedSpace X.carrier :=
    inferInstanceAs (SimplyConnectedSpace (SSet.toTop.obj (D.obj j)))
  have : T2Space X.carrier := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space (D.obj j)
  let _ : Topology.CWComplex (Set.univ : Set X.carrier) :=
    StableAdams.GammaSpaceHomotopyTheory.RealizationCW.instCWComplex (D.obj j)
  let K := (D ⋙ SSet.toTop ⋙ TopCat.toSSet).obj j
  have : KanComplex K := inferInstanceAs (KanComplex (TopCat.toSSet.obj (SSet.toTop.obj (D.obj j))))
  have h0 : Subsingleton K.π₀ := sing_h0 X
  have h1 : ∀ y, Subsingleton (KanCx.π K 1 y) := sing_h1 X
  have hfg := sing_fg X (serreFG.{u} X hH)
  let _ : KanComplex (completion p K) := kanComplex_affineCompletion (Fp.{u} p) K (sx₀ X)
  obtain ⟨sY, sB, sC⟩ := sc_PU_spaces p K (sx₀ X) h0 h1
  have : SimplyConnectedSpace (((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet)).Y.obj j) :=
    sY
  have : SimplyConnectedSpace (((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet)).B.obj j) :=
    sB
  have : SimplyConnectedSpace (((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet)).C.obj j) :=
    sC
  have : SimplyConnectedSpace (PUp p K) := simplyConnected_PU p K (sx₀ X) h0 h1 hfg
  have : SimplyConnectedSpace (hoPullback
      ((((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet))).r.app j).hom
      ((((canonCospan p).whisker (D ⋙ SSet.toTop ⋙ TopCat.toSSet))).l.app j).hom) := this
  exact isCubicalWeakEquivalence_hoPbMap_of_target _ _ _ (F.h1_app j) (F.h2_app j) ha hb hc
    (fun m => mvSurj_N p K (sx₀ X) h0 h1 hfg m)

end StableAdams.ArithmeticFractureSquare.ModP
