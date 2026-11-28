module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaComponentSingletonBlock
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.OverPoint
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.HomotopyCartesian
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy cartesian squares from simplexwise weak fibre maps, and the rigid clause-(3) square

* **`isHomotopyCartesian_of_fibMap`** (generic): a strict square `v ≫ q' = q ≫ b` of simplicial sets whose two
  projections `q`, `q'` are trivial over simplices and whose simplicial fibre maps over every simplex of the base are
  weak equivalences is homotopy cartesian in the convention `StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact`. Proof: realization detects
  homotopy cartesian squares (`RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized`), transposition
  (`SecU.isOrdHomotopyCartesian_symm`), the ordinary derived-fibre criterion, and the weak inclusion of the actual
  fibre of a Serre fibration into its derived fibre; the actual fibre maps over every point are weak by
  `weq_ptFibMap_of_simplices`.
* **`rigid_clause3_hc`**: the actual rigid clause-(3) square of the topological GL rigid bundle,
  `p d^E_s = pdE d I s : Q_{I,T_s}(𝐦) → E^{{0,s}}_{d(I)}(𝐧)` over the actual Γ base map `d^B = baseGam d I` with
  projections `quotProj` and `rigidRetrGL {s} ∅`, is homotopy cartesian, for every pointed `d`, every grade `I` and
  every `s` (the empty preimage `T_s = {0}` and all-zero blocks included).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

section Generic

variable {Q Q' B B' : SSet.{0}} {q : Q ⟶ B} (q' : Q' ⟶ B') (v : Q ⟶ Q') (b : B ⟶ B') (hv : v ≫ q' = q ≫ b)

include hv in
theorem rzw : (SSet.toTop.map q').hom.comp (SSet.toTop.map v).hom =
    (SSet.toTop.map b).hom.comp (SSet.toTop.map q).hom := by
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz_comp, StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.rz_comp, hv]

/-- The derived-fibre map restricted along the constant-path inclusions is the actual fibre map. -/
theorem ordDerivedFibreMap_const (x : SSet.toTop.obj B) :
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap (SSet.toTop.map q).hom (SSet.toTop.map q').hom (SSet.toTop.map v).hom
        (SSet.toTop.map b).hom (rzw q' v b hv) x).comp
        (fiberMap (mappingPathConst (SSet.toTop.map q).hom) rfl x) =
      (fiberMap (mappingPathConst (SSet.toTop.map q').hom) rfl (SSet.toTop.map b x)).comp
        (ptFibMap q' v b hv x) := by
  ext z
  · rfl
  · exact (congrArg (fun φ : C(_, _) => φ z.1) (rzw q' v b hv)).symm

/-- **Simplexwise weak fibre maps between projections trivial over simplices give a homotopy cartesian square.** -/
theorem isHomotopyCartesian_of_fibMap (hq : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices q)
    (hq' : StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.TrivialOverSimplices q')
    (hw : ∀ (m : ℕ) (y : B _⦋m⦌), StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap q q' v b hv (SSet.yonedaEquiv.symm y))) :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact q' b v q hv := by
  have hS : IsSerreFibration (SSet.toTop.map q).hom :=
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerre_iff _).1 (StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.isSerre_of_trivialOverSimplices _ hq)
  have hS' : IsSerreFibration (SSet.toTop.map q').hom :=
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerre_iff _).1 (StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFinite.isSerre_of_trivialOverSimplices _ hq')
  refine (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isHomotopyCartesian_iff_realized v b q q' hv).2 ?_
  refine (StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.isOrdHomotopyCartesian_symm _ _ _ _ _).2 ?_
  refine (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isOrdHomotopyCartesian_iff _ _ _ _ _).2 fun x => ?_
  have hpt := (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_iff _).1
    (weq_ptFibMap_of_simplices q' v b hv hq hq' hw x)
  have h1 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((fiberMap (mappingPathConst (SSet.toTop.map q').hom) rfl (SSet.toTop.map b x)).comp
        (ptFibMap q' v b hv x)) :=
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_fibre_to_hofib hS' _).comp hpt
  have h2 : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      ((StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap (SSet.toTop.map q).hom (SSet.toTop.map q').hom (SSet.toTop.map v).hom
        (SSet.toTop.map b).hom (rzw q' v b hv) x).comp
        (fiberMap (mappingPathConst (SSet.toTop.map q).hom) rfl x)) := by
    rw [ordDerivedFibreMap_const q' v b hv x]; exact h1
  exact StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_comp_right
    (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_fibre_to_hofib hS x) h2

end Generic

section Rigid

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (s : Fin n)

/-- **The actual rigid clause-(3) square is homotopy cartesian**: `p d^E_s = pdE d I s` is a fibrewise equivalence over
the actual Γ base map `d^B`, for every pointed `d`, grade `I` and `s` (empty preimage and all-zero blocks included). -/
theorem rigid_clause3_hc :
    StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.IsHomotopyCartesian StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback.sSetFact (rigidRetrGL (I := gamI d I) {s} ∅) (baseGam d I)
      (pdE d I s) (quotProj I (gPre d s)) (pdE_proj d I s) :=
  isHomotopyCartesian_of_fibMap _ _ _ (pdE_proj d I s) (trivialOverSimplices_quotProj I _)
    (trivialOverSimplices_rigidRetrGL n (gamI d I) {s}) fun _ y => weq_fib_pdE_simplex d I s y

end Rigid

end StableAdams.SectionedFibrationClassification.FracQ
