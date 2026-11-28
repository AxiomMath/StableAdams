module

public import StableAdams.Topology.Homotopy.MappingPathSpace.Fibration
import StableAdams.Topology.Homotopy.MappingPathSpace.LoopShift
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.FiberTransport
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Connectivity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Connected-base transport of fibre-map weakness

For Serre fibrations `p : E → B`, `p' : E' → B` and a map `a : E → E'` over `B`:

* `pbMapOver`: the induced map of pullbacks along any `g : Z → B`;
* **`weq_fiberMap_of_joined`**: if the fibre map of `a` over `b` is a cubical weak equivalence, then so is the fibre
  map over every point joined to `b`. Proof: pull both fibrations back along the path; over the contractible
  interval the fibre inclusions are weak (`StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl`), so the pulled-back total map is weak by
  two-out-of-three at `0`, and the fibre map at `1` by two-out-of-three again.
* `weq_fiberMap_of_pathConnected`: over a path-connected base, one fibre suffices.
-/

open StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval Topology Topology.Homotopy

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

universe u v w x

variable {E : Type u} {B : Type v} {E' : Type w} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace E']
  {p : C(E, B)} {p' : C(E', B)}

/-- The map of pullbacks along `g` induced by a map over `B`. -/
def pbMapOver {Z : Type x} [TopologicalSpace Z] (g : C(Z, B)) (a : C(E, E')) (ha : p'.comp a = p) :
    C(pullback g p, pullback g p') :=
  ⟨fun z => ⟨(z.1.1, a z.1.2), z.2.trans (congrArg (fun f : C(E, B) => f z.1.2) ha).symm⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_fst.comp continuous_subtype_val).prodMk (a.continuous.comp
      (continuous_snd.comp continuous_subtype_val))⟩

theorem pbMapOver_fst {Z : Type x} [TopologicalSpace Z] (g : C(Z, B)) (a : C(E, E')) (ha : p'.comp a = p) :
    (pullbackFst g p').comp (pbMapOver g a ha) = pullbackFst g p := rfl

/-- The fibre maps of the pulled-back map are conjugate to those of `a`. -/
theorem weq_fiberMap_pb_iff {Z : Type x} [TopologicalSpace Z] (g : C(Z, B)) (a : C(E, E')) (ha : p'.comp a = p)
    (z : Z) :
    IsCubicalWeakEquivalence (fiberMap (pbMapOver g a ha) (pbMapOver_fst g a ha) z) ↔
      IsCubicalWeakEquivalence (fiberMap a ha (g z)) := by
  have e : (pullbackFiberHomeomorph g p' z : C(fiber (pullbackFst g p') z, fiber p' (g z))).comp
      (fiberMap (pbMapOver g a ha) (pbMapOver_fst g a ha) z) =
      (fiberMap a ha (g z)).comp (pullbackFiberHomeomorph g p z : C(fiber (pullbackFst g p) z, fiber p (g z))) :=
    ContinuousMap.ext fun _ => rfl
  have h1 := isCubicalWeakEquivalence_homeomorph (pullbackFiberHomeomorph g p' z)
  have h2 := isCubicalWeakEquivalence_homeomorph (pullbackFiberHomeomorph g p z)
  constructor
  · intro h
    have h3 := h1.comp h
    rw [e] at h3
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right h2 h3
  · intro h
    have h3 := h.comp h2
    rw [← e] at h3
    exact IsCubicalWeakEquivalence.of_comp h1 h3

/-- **Connected-base transport**: weakness of the fibre map over `b` propagates to every point joined to `b`. -/
theorem weq_fiberMap_of_joined (hp : IsSerreFibration p) (hp' : IsSerreFibration p') (a : C(E, E'))
    (ha : p'.comp a = p) {b b' : B} (hj : Joined b b') (h : IsCubicalWeakEquivalence (fiberMap a ha b)) :
    IsCubicalWeakEquivalence (fiberMap a ha b') := by
  obtain ⟨ω⟩ := hj
  let g : C(I, B) := ω.toContinuousMap
  have hq := isSerreFibration_pullbackFst hp g
  have hq' := isSerreFibration_pullbackFst hp' g
  have hI : ∀ (k : ℕ) (t : I), Subsingleton (HomotopyGroup (Fin (k + 1)) I t) :=
    fun k t => StableAdams.ArithmeticFractureSquare.EMPathFibration.subsingleton_homotopyGroup_of_contractible t (k + 1)
  let A := pbMapOver g a ha
  have hA := pbMapOver_fst g a ha
  have hsq : ∀ t, A.comp (fiberIncl (pullbackFst g p) t) =
      (fiberIncl (pullbackFst g p') t).comp (fiberMap A hA t) := fun t => ContinuousMap.ext fun _ => rfl
  have h0 : IsCubicalWeakEquivalence (fiberMap A hA 0) :=
    (weq_fiberMap_pb_iff g a ha 0).2 (by
      have : g 0 = b := ω.source
      rw [this]; exact h)
  have hAw : IsCubicalWeakEquivalence A := by
    have h3 := (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl hq' hI 0).comp h0
    rw [← hsq 0] at h3
    exact StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl hq hI 0) h3
  have h1 : IsCubicalWeakEquivalence (fiberMap A hA 1) := by
    have h3 := hAw.comp (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl hq hI 1)
    rw [hsq 1] at h3
    exact IsCubicalWeakEquivalence.of_comp (StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr.weq_fiberIncl hq' hI 1) h3
  have := (weq_fiberMap_pb_iff g a ha 1).1 h1
  have e : g 1 = b' := ω.target
  rw [e] at this
  exact this

/-- Over a path-connected base, weakness of one fibre map gives weakness of all of them. -/
theorem weq_fiberMap_of_pathConnected [PathConnectedSpace B] (hp : IsSerreFibration p)
    (hp' : IsSerreFibration p') (a : C(E, E')) (ha : p'.comp a = p) (b : B)
    (h : IsCubicalWeakEquivalence (fiberMap a ha b)) (b' : B) :
    IsCubicalWeakEquivalence (fiberMap a ha b') :=
  weq_fiberMap_of_joined hp hp' a ha (PathConnectedSpace.joined b b') h

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
