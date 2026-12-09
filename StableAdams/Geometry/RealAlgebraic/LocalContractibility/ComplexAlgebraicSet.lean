module

public import Mathlib.Topology.Homotopy.LocallyContractible
public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.DegreeOne.RiemannExistence
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.LocalAcyclicity
import StableAdams.Topology.Homotopy.StronglyLocallyContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular local topology: transport to the analytic H¹ predicate

The local input of contract 3 for an arbitrary (singular, reducible, nonreduced) locally
finite-type complex scheme is reduced here to one statement about polynomial zero loci:

* `ComplexAlgSLC`: every complex algebraic set `{z : Fin n → ℂ | ∀ p ∈ S, p(z) = 0}` is strongly
  locally contractible.

The reductions are:

* `analyticLocallyH1Trivial_of_slc`: strong local contractibility of `ptFunctor.obj Z` gives the
  exact predicate `StableAdams.EtaleHomotopyType.Artin.AnalyticLocallyH1Trivial k Z`;
* `slc_Pt_of_complexAlgSLC`: through the affine charts of the existing atlas and the finite-type
  closed-locus homeomorphism `analytic_chart_of_locallyOfFiniteType`, strong local
  contractibility of complex algebraic sets gives that of `Pt s` for every locally finite-type `s`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories Topology TopCat

namespace StableAdams.ConnectiveComplexKTheory.SingularLocal

/-- The zero locus of a set of complex polynomials in `n` variables. -/
def cZero {n : ℕ} (S : Set (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {z | ∀ p ∈ S, MvPolynomial.eval z p = 0}

/-- **Complex algebraic sets are strongly locally contractible** (the singular local input). -/
def ComplexAlgSLC : Prop :=
  ∀ (n : ℕ) (S : Set (MvPolynomial (Fin n) ℂ)), StronglyLocallyContractibleSpace (cZero S)

/-- Strong local contractibility of the analytic space gives the exact local `H¹` predicate. -/
theorem analyticLocallyH1Trivial_of_slc (k : Type) [Field k] (Z : Over SpecC)
    [StronglyLocallyContractibleSpace (ptFunctor.obj Z)] :
    StableAdams.EtaleHomotopyType.Artin.AnalyticLocallyH1Trivial k Z := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨N, hN, hc⟩ := (contractible_basis x).ex_mem
  refine ⟨N, hN, fun d => ?_⟩
  have : ContractibleSpace (TopCat.of N) := hc
  exact StableAdams.EtaleHomotopyType.Artin.H_succ_eq_zero_of_contractible k (TopCat.of N) (m := 0) d

section scheme

variable {X : Scheme.{0}} (s : X ⟶ SpecC)

/-- **Analytic points of a locally finite-type complex scheme are strongly locally contractible**,
given strong local contractibility of complex algebraic sets. -/
theorem slc_Pt_of_complexAlgSLC (h : ComplexAlgSLC) [LocallyOfFiniteType s] :
    StronglyLocallyContractibleSpace (Pt s) := by
  refine StableAdams.EtaleHomotopyType.Artin.slc_of_local fun x => ?_
  obtain ⟨U, hU, φ, rfl⟩ := exists_chart s x
  letI := secAlg s U
  obtain ⟨n, q, -, -, -, ⟨e⟩⟩ := analytic_chart_of_locallyOfFiniteType s hU
  have he := isOpenEmbedding_chart s hU
  haveI : StronglyLocallyContractibleSpace (AffPt.zeroLocus q) := h n (RingHom.ker q)
  exact ⟨Set.range (chart s hU), he.isOpen_range, ⟨φ, rfl⟩,
    StableAdams.EtaleHomotopyType.Artin.Homeomorph.stronglyLocallyContractibleSpace' e⟩

end scheme

/-- **The singular endpoint from complex algebraic local contractibility**, at the exact
existing predicate, for every affine finite-type complex scheme. -/
theorem analyticLocallyH1Trivial_of_complexAlgSLC (h : ComplexAlgSLC) (k : Type) [Field k]
    (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    StableAdams.EtaleHomotopyType.Artin.AnalyticLocallyH1Trivial k Z := by
  haveI : StronglyLocallyContractibleSpace (ptFunctor.obj Z) := slc_Pt_of_complexAlgSLC Z.hom h
  exact analyticLocallyH1Trivial_of_slc k Z

end StableAdams.ConnectiveComplexKTheory.SingularLocal
