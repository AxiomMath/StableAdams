module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.Comparison
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.Topology.Homotopy.HomotopyPullback.ConnectedBase
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyFiberMap
import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianPairing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invariance of ordinary homotopy cartesian squares under weak maps of squares

For a strict square `(p : X → B) ⟶ (q : X' → B')` (maps `a : X → X'`, `f : B → B'`):

* `weq_ordDerived_iff_hofib`: its ordinary derived-fibre map over `b` (`RestrictedEndRoofComparison.ordDerivedFibreMap`) is weak iff the
  path-fibre map `hofibMap a f w rfl` over `b` is;
* `isOrdHomotopyCartesian_iff_hofib`: the square is homotopy cartesian iff every path-fibre map is weak;
* `weq_hofib_of_joined`: weakness of the path-fibre map propagates along paths in the base (connected-base
  transport `weq_fiberMap_of_joined` applied to `RestrictedEndRoofComparison.ordTotalMap`);
* **`isOrdHomotopyCartesian_iff_of_weq`**: for a strict map of squares whose four components are cubical weak
  equivalences, one square is homotopy cartesian iff the other is (cube transport over every base point, and
  π₀-surjectivity of the base comparison with connected-base transport for the base points not in its image).
-/

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

universe u₁ u₂ u₃ u₄ u₅ u₆ u₇ u₈

section One

variable {X : Type u₁} {B : Type u₂} {X' : Type u₃} {B' : Type u₄} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace X'] [TopologicalSpace B'] (p : C(X, B)) (q : C(X', B')) (a : C(X, X')) (f : C(B, B'))
  (w : q.comp a = f.comp p)

/-- The ordinary derived-fibre map is the path-fibre map, up to the model homeomorphisms. -/
theorem weq_ordDerived_iff_hofib (b : B) :
    IsCubicalWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap p q a f w b) ↔
      IsCubicalWeakEquivalence (hofibMap (f := p) (f' := q) a f w (rfl : f b = f b)) := by
  have e : (pathFiberHofibHomeo q (f b) : C(pathFiber q (f b), _)).comp
      (hofibMap (f := p) (f' := q) a f w (rfl : f b = f b)) =
      (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap p q a f w b).comp (pathFiberHofibHomeo p b : C(pathFiber p b, _)) :=
    ContinuousMap.ext fun _ => rfl
  have h1 := isCubicalWeakEquivalence_homeomorph (pathFiberHofibHomeo q (f b))
  have h2 := isCubicalWeakEquivalence_homeomorph (pathFiberHofibHomeo p b)
  constructor
  · intro h
    have h3 := h.comp h2
    rw [← e] at h3
    exact IsCubicalWeakEquivalence.of_comp h1 h3
  · intro h
    have h3 := h1.comp h
    rw [e] at h3
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right h2 h3

/-- The derived-fibre maps are the fibre maps of `ordTotalMap`, up to homeomorphism. -/
theorem weq_fiberMap_total_iff (b : B) :
    IsCubicalWeakEquivalence (fiberMap (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordTotalMap p q a f w)
        (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPbFst_comp_ordTotalMap p q a f w) b) ↔
      IsCubicalWeakEquivalence (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.ordDerivedFibreMap p q a f w b) := by
  rw [← StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPbFibreHomeo_comp_fiberMap]
  have h1 := isCubicalWeakEquivalence_homeomorph (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.hPbFibreHomeo q f b)
  exact ⟨fun h => h1.comp h, fun h => IsCubicalWeakEquivalence.of_comp h1 h⟩

/-- **Homotopy cartesian iff every path-fibre map is weak.** -/
theorem isOrdHomotopyCartesian_iff_hofib :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian p q a f w ↔
      ∀ b, IsCubicalWeakEquivalence (hofibMap (f := p) (f' := q) a f w (rfl : f b = f b)) := by
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isOrdHomotopyCartesian_iff]
  refine forall_congr' fun b => ?_
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical]
  exact weq_ordDerived_iff_hofib p q a f w b

/-- **Connected-base transport of the path-fibre map.** -/
theorem weq_hofib_of_joined {b b' : B} (hj : Joined b b')
    (h : IsCubicalWeakEquivalence (hofibMap (f := p) (f' := q) a f w (rfl : f b = f b))) :
    IsCubicalWeakEquivalence (hofibMap (f := p) (f' := q) a f w (rfl : f b' = f b')) := by
  rw [← weq_ordDerived_iff_hofib, ← weq_fiberMap_total_iff] at h ⊢
  exact weq_fiberMap_of_joined (isSerreFibration_endpointMap p) (StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isSerreFibration_hPbFst _ _)
    _ _ hj h

end One

section Two

variable {X : Type u₁} {B : Type u₂} {X' : Type u₃} {B' : Type u₄} {Y : Type u₅} {C : Type u₆} {Y' : Type u₇}
  {C' : Type u₈} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace X'] [TopologicalSpace B']
  [TopologicalSpace Y] [TopologicalSpace C] [TopologicalSpace Y'] [TopologicalSpace C']
  {p : C(X, B)} {q : C(X', B')} {a : C(X, X')} {f : C(B, B')} (w : q.comp a = f.comp p)
  {p₂ : C(Y, C)} {q₂ : C(Y', C')} {a₂ : C(Y, Y')} {f₂ : C(C, C')} (w₂ : q₂.comp a₂ = f₂.comp p₂)
  (s : C(X, Y)) (s' : C(X', Y')) (t : C(B, C)) (t' : C(B', C')) (hp : p₂.comp s = t.comp p)
  (hq : q₂.comp s' = t'.comp q) (ha : a₂.comp s = s'.comp a) (hf : f₂.comp t = t'.comp f)

include hp hq ha hf in
/-- Over corresponding base points, the two path-fibre maps are weak together. -/
theorem weq_hofib_square_iff (hs : IsCubicalWeakEquivalence s) (hs' : IsCubicalWeakEquivalence s')
    (ht : IsCubicalWeakEquivalence t) (ht' : IsCubicalWeakEquivalence t') (b : B) :
    IsCubicalWeakEquivalence (hofibMap (f := p) (f' := q) a f w (rfl : f b = f b)) ↔
      IsCubicalWeakEquivalence (hofibMap (f := p₂) (f' := q₂) a₂ f₂ w₂ (rfl : f₂ (t b) = f₂ (t b))) :=
  weq_hofibMap_cube_iff a f w a₂ f₂ w₂ s t hp s' t' hq ha.symm hf.symm rfl rfl rfl
    (DFunLike.congr_fun hf b).symm hs ht hs' ht'

include hp hq ha hf in
/-- **Ordinary homotopy cartesian squares are invariant under weak maps of squares.** -/
theorem isOrdHomotopyCartesian_iff_of_weq (hs : IsCubicalWeakEquivalence s) (hs' : IsCubicalWeakEquivalence s')
    (ht : IsCubicalWeakEquivalence t) (ht' : IsCubicalWeakEquivalence t') :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian p q a f w ↔ StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian p₂ q₂ a₂ f₂ w₂ := by
  rw [isOrdHomotopyCartesian_iff_hofib, isOrdHomotopyCartesian_iff_hofib]
  constructor
  · intro h c
    obtain ⟨b, hb⟩ := ht.1 c
    exact weq_hofib_of_joined p₂ q₂ a₂ f₂ w₂ hb
      ((weq_hofib_square_iff w w₂ s s' t t' hp hq ha hf hs hs' ht ht' b).1 (h b))
  · intro h b
    exact (weq_hofib_square_iff w w₂ s s' t t' hp hq ha hf hs hs' ht ht' b).2 (h (t b))

end Two

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
