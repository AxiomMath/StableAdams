module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.SpecField
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.Basic
public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.ContractibleSource
import StableAdams.AlgebraicTopology.Completion.ModPHomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The completed étale type of `Spec K` for the Bousfield–Kan completion

Let `p` be a prime and `C = completionFunctor₀ p`, the literal Bousfield–Kan completion
`resolutionFunctor (simplicialMonad (ZMod p)) ⋙ Tot` on `SSet.{0}`
(`StableAdams.ArithmeticFractureSquare.BKCoefficient`). It has Kan values
(`completion₀_kanComplex`, recorded as the instance `bkKanComplex`), preserves weak equivalences
(`completion₀_map_isWeakEquivalence`), and the completed point is weakly contractible
(`completion₀_point_isWeakEquivalence`). So for `K` algebraically closed, `Ω` a field and a
geometric point `K →+* Ω`:

* `etC_specField_contractible_bk`: `ét_p(Spec K) ⟶ *` is a weak equivalence
  (`etC_specField_contractible`).

This object lives in `SSet.{1}`: the index category of simplicial rigid covers is large.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open AlgebraicGeometry Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories

namespace StableAdams.EtaleHomotopyType

open StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCoefficient

/-- The BK completion has Kan values (`completion₀_kanComplex`). -/
instance bkKanComplex (p : ℕ) [Fact p.Prime] (A : SSet.{0}) :
    SSet.KanComplex ((completionFunctor₀ p).obj A) :=
  completion₀_kanComplex p A

variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] (Ω : Type) [Field Ω]

/-! ### Contractibility of the completed étale type of `Spec K` -/

/-- **`ét_p(Spec K)` is weakly contractible**, given a geometric point `K →+* Ω`. -/
theorem etC_specField_contractible_bk (h : Nonempty (K →+* Ω)) :
    SSetW.IsWeakEquivalence (toUnit (etC Ω (completionFunctor₀ p) (constSpec K))) :=
  etC_specField_contractible Ω (completionFunctor₀ p)
    (fun f hf => completion₀_map_isWeakEquivalence p f hf) (completion₀_point_isWeakEquivalence p) h

end StableAdams.EtaleHomotopyType
