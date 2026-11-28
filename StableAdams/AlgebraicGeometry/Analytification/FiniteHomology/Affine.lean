module

public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.Basic
public import StableAdams.Geometry.RealAlgebraic.LocalContractibility.Realification
import StableAdams.AlgebraicGeometry.Analytification.FiniteHomology.RadialCompactification
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.RealAlgebraicSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Set CategoryTheory AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AnalyticFiniteHomology

theorem finiteHomology_rZero (k : Type) [Field k] [Finite k] {ι : Type} [Fintype ι]
    (S : Set (MvPolynomial ι ℝ)) :
    HasFiniteHomology k (TopCat.of (rZero S)) := by
  classical
  let N := Fintype.card ι
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let S' : Set (MvPolynomial (Fin N) ℝ) := MvPolynomial.rename e '' S
  obtain ⟨T, hT⟩ := exists_finset_rZero S'
  have hmem : ∀ y : ι → ℝ, y ∈ rZero S ↔ (fun i ↦ y (e.symm i)) ∈ rZero S' := by
    intro y
    constructor
    · rintro hy _ ⟨P, hP, rfl⟩
      rw [MvPolynomial.eval_rename]
      have he : ((fun i ↦ y (e.symm i)) ∘ e) = y := by funext j; simp
      rw [he]
      exact hy P hP
    · intro hy P hP
      have h := hy _ ⟨P, hP, rfl⟩
      rw [MvPolynomial.eval_rename] at h
      have he : ((fun i ↦ y (e.symm i)) ∘ e) = y := by funext j; simp
      rwa [he] at h
  let E : rZero S ≃ₜ rZero (T : Set (MvPolynomial (Fin N) ℝ)) :=
    { toFun := fun y ↦ ⟨fun i ↦ y.1 (e.symm i), hT ▸ (hmem y.1).1 y.2⟩
      invFun := fun z ↦ ⟨fun j ↦ z.1 (e j), (hmem _).2 (by
        have he : (fun i ↦ z.1 (e (e.symm i))) = z.1 := by funext i; simp
        rw [he, hT]
        exact z.2)⟩
      left_inv := fun y ↦ Subtype.ext (funext fun j ↦ by simp)
      right_inv := fun z ↦ Subtype.ext (funext fun i ↦ by simp)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact continuous_pi fun i ↦ (continuous_apply (e.symm i)).comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact continuous_pi fun j ↦ (continuous_apply (e j)).comp continuous_subtype_val }
  exact finiteHomology_of_homeomorph k E (finiteHomology_rZero_finset k T)

theorem finiteHomology_cZero (k : Type) [Field k] [Finite k] {n : ℕ}
    (S : Set (MvPolynomial (Fin n) ℂ)) :
    HasFiniteHomology k (TopCat.of (cZero S)) :=
  finiteHomology_of_homeomorph k (cZeroHomeo S) (finiteHomology_rZero k (realSystem S))

theorem exists_affinePtHomeomorph (Z : Over SpecC)
    [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    ∃ (n : ℕ) (S : Set (MvPolynomial (Fin n) ℂ)), Nonempty (Pt Z.hom ≃ₜ cZero S) := by
  let := secAlg Z.hom ⊤
  obtain ⟨n, q, _, _, _, ⟨e⟩⟩ :=
    analytic_chart_of_locallyOfFiniteType Z.hom (isAffineOpen_top Z.left)
  have hrange : Set.range (chart Z.hom (isAffineOpen_top Z.left)) = Set.univ := by
    ext x
    rw [mem_range_chart]
    simp
  let E : Pt Z.hom ≃ₜ AffPt.zeroLocus q :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr hrange.symm)).trans e
  exact ⟨n, RingHom.ker q, ⟨E⟩⟩

theorem finiteHomology_affinePt (k : Type) [Field k] [Finite k] (Z : Over SpecC)
    [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    HasFiniteHomology k (ptFunctor.obj Z) := by
  obtain ⟨n, S, ⟨E⟩⟩ := exists_affinePtHomeomorph Z
  change HasFiniteHomology k (TopCat.of (Pt Z.hom))
  exact finiteHomology_of_homeomorph k E (finiteHomology_cZero k S)

end StableAdams.AnalyticFiniteHomology
