module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Special
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.ArithmeticLocalization
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Specialness of the `𝒫_p`-localized block-sum Γ-space `KGeom`

For the actual `𝒫_p = StableAdams.ArithmeticFractureSquare.ModP.pUFunctor p`:

* **`weak_pU_map`**: `𝒫_p` preserves every weak equivalence (`RigidReedyU.PLoc.weq_pU_map`, no hypotheses);
* **`preservesPiS_pU`**: `𝒫_p` preserves finite levelwise products up to weak equivalence
  (`RigidReedyU.PLoc.weq_pU_piCmp`; its `piSSet`/`piCmp` are literally the `RigidificationGraphPushout.PiS`/`piCmp`);
* **`isSpecial_KLoc_pU`**: the componentwise `𝒫_p`-localization of the unitary `KGeom` is a special
  Γ-space (`isSpecial_KLoc`, `hZ_KGeom_pU`).
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.ModP
  StableAdams.ConnectiveComplexKTheory.HZ

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (p : ℕ) [Fact p.Prime]

/-- **`𝒫_p` preserves weak equivalences.** -/
theorem weak_pU_map {F G : SSet.{0}} (f : F ⟶ G) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence ((pUFunctor p).map f) :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pU_map p f hf

/-- **`𝒫_p` preserves finite levelwise products up to weak equivalence.** -/
theorem preservesPiS_pU : PreservesPiS (pUFunctor.{0} p) := fun n P =>
  StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc.weq_pU_piCmp p n P

/-- **The componentwise `𝒫_p`-localization of the unitary `KGeom` is special.** -/
theorem isSpecial_KLoc_pU : (KLoc (pUFunctor p)).IsSpecial :=
  isSpecial_KLoc (fun f hf => weak_pU_map p f hf) (preservesPiS_pU p) (hZ_KGeom_pU p)

end StableAdams.AlgebraicPermutativeCategories.RankLocal
