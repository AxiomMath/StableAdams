module

public import Mathlib.Topology.Compactness.Paracompact
public import StableAdams.Topology.Sheaves.SingularCohomology.LocallyZeroQuotient
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Separation.CompletelyRegular
import StableAdams.Topology.Sheaves.SingularCohomology.CochainGluing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sheaves of singular cochains

On a space all of whose open subspaces are paracompact and
normal (`OpensParaNormal`, e.g. every metrizable space, `paraNormal_of_metrizable`), the presheaf
`Qⁿ = Cⁿ / Cⁿ₀` satisfies the sheaf condition (locality `qPre_locality` + gluing `qPre_glue`, through Mathlib's unique
gluing criterion), giving actual abelian sheaves `qSheaf k n` on the site of opens with the singular coboundary
`qSheafD`, `d ∘ d = 0`, flasque in every degree.

* `OpensParaNormal`, **`paraNormal_of_metrizable`**;
* **`qPre_isSheaf`**, `qSheaf`, `qSheafD`, `qSheafD_comp`, **`isFlasque_qSheaf`**.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

/-- Every open subspace is paracompact and normal. -/
def OpensParaNormal (X : TopCat.{u}) : Prop := ∀ U : Opens X, ParacompactSpace U ∧ NormalSpace U

/-- **Metrizable spaces are hereditarily paracompact and normal.** -/
theorem paraNormal_of_metrizable (X : TopCat.{u}) [MetrizableSpace X] : OpensParaNormal X := fun U => by
  have : PseudoMetrizableSpace U :=
    inferInstanceAs (PseudoMetrizableSpace (U : Set X))
  let _ := TopologicalSpace.pseudoMetrizableSpacePseudoMetric U
  exact ⟨inferInstance, inferInstance⟩

variable (k : Type u) [Field k] {X : TopCat.{u}}

/-- **`Qⁿ` is a sheaf** on a hereditarily paracompact normal space. -/
theorem qPre_isSheaf (hX : OpensParaNormal X) (n : ℕ) : TopCat.Presheaf.IsSheaf (qPre (X := X) k n) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V sf hsf
  obtain ⟨hP, hN⟩ := hX (iSup V)
  have hcov : ∀ x ∈ iSup V, ∃ i, x ∈ V i := fun x hx => by
    simpa only [Opens.mem_iSup] using hx
  obtain ⟨s, hs⟩ := qPre_glue k n V (fun i => le_iSup V i) hcov sf hsf
  refine ⟨s, hs, fun s' hs' => ?_⟩
  have h0 := qPre_locality k n V (fun i => le_iSup V i) hcov (s' - s) (fun i => by
    rw [map_sub, sub_eq_zero]
    exact (hs' i).trans (hs i).symm)
  exact sub_eq_zero.1 h0

/-- **The sheaf of singular `n`-cochains.** -/
def qSheaf (hX : OpensParaNormal X) (n : ℕ) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  ⟨qPre k n, qPre_isSheaf k hX n⟩

/-- The singular coboundary of sheaves. -/
def qSheafD (hX : OpensParaNormal X) (n : ℕ) : qSheaf k hX n ⟶ qSheaf k hX (n + 1) :=
  ⟨qD k n⟩

theorem qSheafD_comp (hX : OpensParaNormal X) (n : ℕ) : qSheafD k hX n ≫ qSheafD k hX (n + 1) = 0 := by
  ext1
  exact qD_comp k n

/-- **The singular cochain sheaves are flasque.** -/
theorem isFlasque_qSheaf (hX : OpensParaNormal X) (n : ℕ) :
    TopCat.Sheaf.IsFlasque (C := AddCommGrpCat.{u}) (qSheaf k hX n) :=
  isFlasque_qPre k n

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
