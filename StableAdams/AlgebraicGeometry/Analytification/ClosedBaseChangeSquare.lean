/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.EvaluationTopology
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complex points of the closed base-change square

Let `R → B` be a map of complex algebras and `I` an ideal of `R`. Then:

* **`range_comap_quot_map`**: the points of `B ⧸ I·B` are exactly the points of `B` lying over the closed subset
  `V(I) = range (AffPt(R ⧸ I) → AffPt R)`.

With `S'_f ≃ P̃.Ring ⧸ I·P̃.Ring`, the points of an étale neighbourhood `S'_f` of the bad locus are the
points of the étale neighbourhood `P̃.Ring` of the base lying over the bad locus. This is the topological square
along which FA-B closed (finite) base change transports `i'_*`-classes.
-/

noncomputable section

open StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {R B : Type} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B] [Algebra R B] [IsScalarTower ℂ R B]
  (I : Ideal R)

/-- **The points of `B ⧸ I·B` are the points of `B` over `V(I)`.** -/
theorem range_comap_quot_map :
    Set.range (AffPt.comap (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap R B)))) =
      AffPt.comap (IsScalarTower.toAlgHom ℂ R B) ⁻¹' Set.range (AffPt.comap (Ideal.Quotient.mkₐ ℂ I)) := by
  rw [(AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).2,
    (AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).2]
  ext χ
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  have hkerB : ∀ b, b ∈ RingHom.ker (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap R B))).toRingHom ↔
      b ∈ I.map (algebraMap R B) := fun b => Ideal.Quotient.eq_zero_iff_mem
  have hkerR : ∀ r, r ∈ RingHom.ker (Ideal.Quotient.mkₐ ℂ I).toRingHom ↔ r ∈ I := fun r =>
    Ideal.Quotient.eq_zero_iff_mem
  constructor
  · intro h r hr
    exact h _ ((hkerB _).2 (Ideal.mem_map_of_mem _ ((hkerR r).1 hr)))
  · intro h b hb
    have hb' := (hkerB b).1 hb
    refine Submodule.span_induction (p := fun b _ => χ b = 0) ?_ (map_zero χ) ?_ ?_ hb'
    · rintro _ ⟨r, hr, rfl⟩
      exact h r ((hkerR r).2 hr)
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]

variable {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
