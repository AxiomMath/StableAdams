module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Circle
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological loop convention `Ω Y = Map_*(I/∂I, Y)`

* `IntervalModBoundary = I/∂I` (quotient topology) is compact Hausdorff.
* `BasedMap Y y`: based maps `(I/∂I, [0]) → (Y, y)` with the subspace topology of the
  compact-open topology; `BasedMap.ofPath` sends a loop in `Path y y` to its based map, and is
  continuous (`continuous_ofPath`), for an arbitrary space `Y`.
* `kMap1 f`: the map of kifications induced by a continuous map `f`, continuous
  (`continuous_kMap1`).
* `pathHomeo`: a pointed homeomorphism induces a homeomorphism of the loop spaces `Path x x`.
-/

open CategoryTheory Topology

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

instance : T2Space IntervalModBoundary :=
  (CircleRealization.circleHomeo.{0}).t2Space

/-- `I/∂I` is compact. -/
instance : CompactSpace IntervalModBoundary := Quot.compactSpace

/-- The basepoint of `I/∂I`, the class of the boundary. -/
def intervalBase : IntervalModBoundary := Quot.mk _ 0

/-- The quotient map `I → I/∂I`. -/
def intervalQuot : C(unitInterval, IntervalModBoundary) := ⟨Quot.mk _, continuous_quot_mk⟩

lemma intervalQuot_surjective : Function.Surjective intervalQuot := fun q => Quot.exists_rep q

section BasedMap

variable {Y : Type u} [TopologicalSpace Y]

/-- **Based maps `(I/∂I, *) → (Y, y)`**, with the compact-open subspace topology. -/
def BasedMap (Y : Type u) [TopologicalSpace Y] (y : Y) : Type u :=
  {f : C(IntervalModBoundary, Y) // f intervalBase = y}

instance (y : Y) : TopologicalSpace (BasedMap Y y) := instTopologicalSpaceSubtype

/-- The based map of a loop. -/
def BasedMap.ofPath {y : Y} (γ : Path y y) : BasedMap Y y :=
  ⟨⟨Quot.lift γ fun s t ⟨hs, ht⟩ => by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp,
    continuous_quot_lift _ γ.continuous⟩, γ.source⟩

lemma continuous_ofPath (y : Y) : Continuous (BasedMap.ofPath (y := y)) := by
  refine Continuous.subtype_mk ?_ _
  rw [ContinuousMap.continuous_compactOpen]
  intro K hK U hU
  have hK' : IsCompact (intervalQuot ⁻¹' K) :=
    (hK.isClosed.preimage intervalQuot.continuous).isCompact
  have e : {γ : Path y y | Set.MapsTo (BasedMap.ofPath γ).1 K U} =
      (fun γ : Path y y => (γ : C(unitInterval, Y))) ⁻¹'
        {g | Set.MapsTo g (intervalQuot ⁻¹' K) U} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · intro h t ht
      exact h ht
    · intro h q hq
      obtain ⟨t, rfl⟩ := intervalQuot_surjective q
      exact h hq
  have h := (ContinuousMap.isOpen_setOfPred_mapsTo hK' hU).preimage
    (continuous_induced_dom (t := ContinuousMap.compactOpen)
      (f := fun γ : Path y y => (γ : C(unitInterval, Y))))
  rw [← e] at h
  exact h

end BasedMap

/-! ### Kification of continuous maps -/

section K

variable {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']

/-- Kification of a continuous map. -/
def kMap1 (f : C(X, X')) (p : KSpace X) : KSpace X' := f (show X from p)

lemma continuous_kMap1 (f : C(X, X')) : Continuous (kMap1 f) := by
  refine continuous_from_compactlyGenerated (X := X) _ fun S g => ?_
  exact continuous_toKSpace_compHaus S ⟨_, f.continuous.comp g.continuous⟩

end K

/-! ### Homeomorphisms of loop spaces -/

/-- A pointed homeomorphism induces a homeomorphism of based loop spaces. -/
def pathHomeo {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X'] (e : X ≃ₜ X')
    {x : X} {x' : X'} (h : e x = x') : Path x x ≃ₜ Path x' x' where
  toFun γ := ⟨(⟨e, e.continuous⟩ : C(X, X')).comp γ.toContinuousMap,
    by simp [h], by simp [h]⟩
  invFun γ := ⟨(⟨e.symm, e.symm.continuous⟩ : C(X', X)).comp γ.toContinuousMap,
    by simp [← h], by simp [← h]⟩
  left_inv γ := by ext t; simp
  right_inv γ := by ext t; simp
  continuous_toFun := continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp (⟨e, e.continuous⟩ : C(X, X'))).comp
      (continuous_induced_dom (t := ContinuousMap.compactOpen)
        (f := fun γ : Path x x => (γ : C(unitInterval, X)))))
  continuous_invFun := continuous_induced_rng.2
    ((ContinuousMap.continuous_postcomp (⟨e.symm, e.symm.continuous⟩ : C(X', X))).comp
      (continuous_induced_dom (t := ContinuousMap.compactOpen)
        (f := fun γ : Path x' x' => (γ : C(unitInterval, X')))))

end StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback
