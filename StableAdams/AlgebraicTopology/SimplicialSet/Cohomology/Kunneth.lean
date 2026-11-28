module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
public import TauCeti.Algebra.Homology.Monoidal.Homology.Kunneth.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.EilenbergZilber
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Algebra.Homology.PrincipalIdealRing

@[expose] public section

/-!
# The rational Künneth formula for simplicial sets

For simplicial sets `K` and `L` with finite-dimensional rational homology,
`dim H_n(K × L; ℚ) = ∑_{p + q = n} dim H_p(K; ℚ) · dim H_q(L; ℚ)`, from the Eilenberg–Zilber
homotopy equivalence for simplicial sets and the algebraic Künneth isomorphism over `ℚ`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable (K L : SSet.{0})

/-- The Künneth isomorphism for simplicial sets, with coefficients `ℚ ⊗ ℚ`. -/
def ssetKunnethIso (n : ℕ) :
    GradedObject.Monoidal.tensorObj (fun p ↦ (K.chainComplex ratCoeff).homology p)
        (fun q ↦ (L.chainComplex ratCoeff).homology q) n ≅
      ((K ⊗ L).chainComplex (ratCoeff ⊗ ratCoeff)).homology n :=
  asIso (HomologicalComplex.homologyKunneth (K.chainComplex ratCoeff) (L.chainComplex ratCoeff) n) ≪≫
    ((SSet.eilenbergZilberHomotopyEquiv K L ratCoeff ratCoeff).toHomologyIso n).symm

/-- Change of coefficients along the unitor `ℚ ⊗ ℚ ≅ ℚ`. -/
def ssetUnitorIso (X : SSet.{0}) (n : ℕ) :
    (X.chainComplex (ratCoeff ⊗ ratCoeff)).homology n ≅ ratH X n :=
  HomologicalComplex.homologyMapIso
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).mapIso (λ_ ratCoeff)).app X) n

/-- The Künneth isomorphism as a direct sum of tensor products. -/
def ssetKunnethDirectSumIso (n : ℕ) :
    ModuleCat.of ℚ (DirectSum ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) fun i ↦
      TensorProduct ℚ (ratH K i.1.1) (ratH L i.1.2)) ≅ ratH (K ⊗ L) n :=
  (ModuleCat.coprodIsoDirectSum fun i : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) ↦
    ratH K i.1.1 ⊗ ratH L i.1.2).symm ≪≫ ssetKunnethIso K L n ≪≫ ssetUnitorIso (K ⊗ L) n

variable [∀ p, Module.Finite ℚ (ratH K p)] [∀ q, Module.Finite ℚ (ratH L q)]

instance finite_ratH_tensor (n : ℕ) : Module.Finite ℚ (ratH (K ⊗ L) n) :=
  have : Finite ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) :=
    (Finset.antidiagonal n).finite_toSet.subset fun x hx ↦ by simpa using hx
  .equiv (ssetKunnethDirectSumIso K L n).toLinearEquiv

/-- **Rational Künneth formula for simplicial sets.** -/
theorem finrank_ratH_tensor (n : ℕ) :
    Module.finrank ℚ (ratH (K ⊗ L) n) =
      ∑ x ∈ Finset.antidiagonal n,
        Module.finrank ℚ (ratH K x.1) * Module.finrank ℚ (ratH L x.2) := by
  let e : ((fun x : ℕ × ℕ ↦ x.1 + x.2) ⁻¹' {n}) ≃ Finset.antidiagonal n :=
    Equiv.subtypeEquivRight fun x ↦ by simp
  have := Fintype.ofEquiv _ e.symm
  rw [← (ssetKunnethDirectSumIso K L n).toLinearEquiv.finrank_eq,
    Module.finrank_directSum, ← Finset.sum_coe_sort (Finset.antidiagonal n)]
  exact Fintype.sum_equiv e _ _ fun x ↦ Module.finrank_tensorProduct

end StableAdams.ConnectiveComplexKTheory
