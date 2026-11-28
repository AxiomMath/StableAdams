module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
public import StableAdams.Topology.Grassmannian.Infinite
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.SphericalFibration.NormalizerComparison.SphereCover
import StableAdams.Topology.Grassmannian.InfiniteFrameContractible
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.LevelwiseWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The left leg `W_n → singBar U(n)` of the classifying comparison

`W_n` is the singular nerve of the action category of the frame action `frameAction n` of `U(n)` on
`F∞(n)`; the left map forgets the frame (`bundleProj`, the `actionProj` singular-nerve map).

* `uCompactlyGenerated_Un_prod`: `Un × K` is compactly generated for `K` locally compact when every `X N × K` is
  (the union times `K` is a quotient of `Σ N, X N × K`, by the stagewise continuity test `continuous_of_stg_prod'`);
* in particular `F∞(n) × U(n)ᵖ` is compactly generated, as the level homotopy equivalences require;
* **`isWeakEquivalence_bundleProj_frame`**: the left map is a Kan–Quillen weak equivalence, because every nerve level
  `F∞(n) ×_k U(n)ᵖ → * ×_k U(n)ᵖ` is a homotopy equivalence (`F∞(n)` is contractible, `contractibleSpace_Finf`), by
  `isWeakEquivalence_singNerveMap_of_level` and `actLevelHomotopyEquiv`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Compact generation of `Un × K` -/

section UnProd

variable {Z : Type} {X : ℕ → Type} [∀ N, TopologicalSpace (X N)] (pad : ∀ N, X N → Z)
  (K : Type) [TopologicalSpace K] [LocallyCompactSpace K]

/-- The stagewise map `Σ N, X N × K → Un × K`. -/
def sigmaProdStg (q : Σ N, X N × K) : Union.Un pad × K := (Union.stg pad q.1 q.2.1, q.2.2)

theorem isQuotientMap_sigmaProdStg : IsQuotientMap (sigmaProdStg pad K) := by
  have hcont : Continuous (sigmaProdStg pad K) :=
    continuous_sigma fun N => ((Union.continuous_stg pad N).comp continuous_fst).prodMk continuous_snd
  refine ⟨IsCoinducing.of_isOpen_preimage_iff_isOpen fun U => ⟨fun hU => ?_, fun hU => hU.preimage hcont⟩,
    fun z => ?_⟩
  · have hc : Continuous fun z : Union.Un pad × K => z ∈ U := by
      refine Union.continuous_of_stg_prod' pad fun N => ?_
      exact continuous_Prop.2 ((isOpen_sigma_iff.1 hU) N)
    exact continuous_Prop.1 hc
  · obtain ⟨N, x, hx⟩ := Union.exists_stg pad z.1
    exact ⟨⟨N, x, z.2⟩, Prod.ext hx rfl⟩

theorem uCompactlyGenerated_Un_prod [∀ N, UCompactlyGeneratedSpace.{0} (X N × K)] :
    UCompactlyGeneratedSpace.{0} (Union.Un pad × K) :=
  uCompactlyGeneratedSpace_of_coinduced (isQuotientMap_sigmaProdStg pad K).continuous
    (isQuotientMap_sigmaProdStg pad K).eq_coinduced

end UnProd

instance (n p : ℕ) : UCompactlyGeneratedSpace.{0} (Finf n × (Fin p → UG (Fin n))) :=
  uCompactlyGenerated_Un_prod _ _

/-! ### The left leg -/

/-- **The left leg `W_n → singBar U(n)` is a Kan–Quillen weak equivalence.** -/
theorem isWeakEquivalence_bundleProj_frame (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (bundleProj (frameAction n)) := by
  have := contractibleSpace_Finf n
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit' (X := Finf n)
  rw [← toPointMap_eq]
  exact isWeakEquivalence_singNerveMap_of_level _
    (fun p => actLevelHomotopyEquiv (frameAction n) (pointAction (UG (Fin n))) e p)
    (fun p => actLevelHomotopyEquiv_apply (frameAction n) (pointAction (UG (Fin n))) (fun _ => PUnit.unit)
      continuous_const (fun _ _ => rfl) e (fun _ => Subsingleton.elim _ _) p)

end StableAdams.ConnectiveComplexKTheory.KGeom
