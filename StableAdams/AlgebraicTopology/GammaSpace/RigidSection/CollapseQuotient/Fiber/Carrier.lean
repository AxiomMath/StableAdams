module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.VertexFiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.FiniteUnion
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.SerreSingularTransport
open StableAdams.ArithmeticFractureSquare.SingularCounitTriad StableAdams.ArithmeticFractureSquare.StrictFibreGluing

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

theorem singSub_preimage {E B : TopCat.{u}} (f : E ⟶ B) (A : Set B) :
    (singSub B A).preimage (TopCat.toSSet.map f) = singSub E (f ⁻¹' A) := by
  ext n s
  change (TopCat.toSSet.map f).app n s ∈ (singSub B A).obj n ↔
    s ∈ (singSub E (f ⁻¹' A)).obj n
  rw [mem_singSub_iff, mem_singSub_iff]
  constructor
  · intro h x hx
    obtain ⟨z, rfl⟩ := hx
    exact h ⟨z, rfl⟩
  · intro h x hx
    obtain ⟨z, rfl⟩ := hx
    exact h ⟨z, rfl⟩

theorem singularCarrier_preimage {E B : TopCat.{u}} (f : E ⟶ B) (A : Set B) :
    singularCarrier E (f ⁻¹' A) =
      SSet.toTop.map (TopCat.toSSet.map f) ⁻¹' singularCarrier B A := by
  change realizedCarrier (singSub E (f ⁻¹' A)) = _
  rw [← singSub_preimage]
  exact Serre.QuillenFibre.range_toTop_preimage _ _

variable {E B : TopCat.{u}} (p : E ⟶ B) (b : B)

def vertexCarrier (A : Set E) : Set (VertexFibre p b) :=
  {x | x.1 ∈ singularCarrier E A}

theorem pointFibreHomeo_carrier (A : Set E) :
    pointFibreHomeo p b ⁻¹' vertexCarrier p b A =
      singularCarrier (fiberTop p b) ((fiberTopι p b) ⁻¹' A) := by
  rw [singularCarrier_preimage]
  ext x
  change (pointFibreHomeo p b x).1 ∈ singularCarrier E A ↔ _
  rw [pointFibreHomeo_val]
  rfl

theorem pointFibreHomeo_finite_carrier {α : Type*} [DecidableEq α]
    (s : Finset α) (A : α → Set E) :
    pointFibreHomeo p b ⁻¹' s.sup (vertexCarrier p b ∘ A) =
      s.sup (fun a => singularCarrier (fiberTop p b) ((fiberTopι p b) ⁻¹' A a)) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert]
    change pointFibreHomeo p b ⁻¹' (vertexCarrier p b (A a) ∪
      s.sup (vertexCarrier p b ∘ A)) = _
    rw [Set.preimage_union, pointFibreHomeo_carrier, ih]

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
