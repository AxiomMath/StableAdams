module

public import StableAdams.Geometry.RealAlgebraic.LocalContractibility.ComplexAlgebraicSet
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Geometry.RealAlgebraic.LocalContractibility.RealAlgebraicSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Strong local contractibility of complex algebraic sets

* `complexAlgSLC`: complex algebraic sets are strongly locally contractible;
* `slc_AffPt`: the analytic points `AffPt A` of every finite-type complex algebra are strongly
  locally contractible (no domain, reducedness, normality or smoothness assumption).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- **Complex algebraic sets are strongly locally contractible.** -/
theorem complexAlgSLC : ComplexAlgSLC := complexAlgSLC_of_realAlgSLC realAlgSLC

/-- **Analytic points of a finite-type complex algebra are strongly locally contractible.** -/
theorem slc_AffPt (A : Type*) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] :
    StronglyLocallyContractibleSpace (AffPt A) := by
  obtain ⟨n, q, hq⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType ℂ A›
  obtain ⟨hce, hrange, -, -, -⟩ := AffPt.finite_type_affine_point_closed_locus q hq
  have : StronglyLocallyContractibleSpace (AffPt.zeroLocus q) := complexAlgSLC n (RingHom.ker q)
  exact StableAdams.EtaleHomotopyType.Artin.Homeomorph.stronglyLocallyContractibleSpace'
    (hce.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange))

end StableAdams.ConnectiveComplexKTheory.SingularLocal
