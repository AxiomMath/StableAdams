module

public import StableAdams.AlgebraicTopology.ProHomotopy.Cohomology.Isomorphism
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.AnalyticPoints
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.RowHypercover
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `ρ` of Friedlander's Theorem 8.4: cohomological reduction

Let `X` be a simplicial scheme over `Spec ℂ` with locally noetherian terms, and let `k` be a field.
On the pointed rigid hypercovers `V` of `X` there are the analytic augmentation
`τ_V : S_h(V) ⟶ diag Sing(X^{an})` and the component map `ρ_V : S_h(V) ⟶ π₀(diag V)`. Every `τ_V`
is a weak equivalence (`analyticDescentWE`). Hence:

* `analyticτh_Hmap_bijective`: every `τ_V` induces an isomorphism in cohomology with coefficients in
  `k`;
* `proCohIso_analyticρh_iff`: `ρ` induces a bijection
  `colim_V Hⁿ(π₀ diag V; k) ⟶ colim_V Hⁿ(S_h(V); k)` iff the span comparison
  `colim_V Hⁿ(π₀ diag V; k) ⟶ Hⁿ(diag Sing X^{an}; k)` is bijective (`ArtinComparisonHyp`).

`ArtinComparisonHyp k X n` is the comparison of étale and singular cohomology with coefficients `k`
in rigid-hypercover form (the classical comparison theorem of Artin and Grothendieck, together with
the identification of étale cohomology by hypercovers). It is not proved here.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver HoLim ConstCoh SimplicialRigidHypercover

variable (k : Type) [Field k] (X : SimplicialObject (Over SpecC))
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

/-- **The analytic augmentations are cohomology isomorphisms.** -/
theorem analyticτh_Hmap_bijective (V : SimplicialRigidHypercover ℂ (Xs X)) (n : ℕ) :
    Function.Bijective (Hmap k ((analyticτh ℂ X).app V) n) :=
  Hmap_bijective_of_isWeakEquivalence k _ (analyticDescentWE X V) n

/-- **The analytic/étale comparison in rigid-hypercover form**, degree `n`, coefficients `k`:
`colim_V Hⁿ(π₀ diag V; k) ⟶ Hⁿ(diag Sing X^{an}; k)` is bijective. -/
def ArtinComparisonHyp (n : ℕ) : Prop :=
  SpanCohIso k (analyticτh ℂ X) (analyticρh ℂ X) n

/-- **`ρ` is a pro-cohomology isomorphism iff the comparison holds**, degreewise. -/
theorem proCohIso_analyticρh_iff (n : ℕ) :
    ProCohIso k (analyticρh ℂ X) n ↔ ArtinComparisonHyp k X n :=
  proCohIso_iff_spanCohIso _ _ n fun V => analyticτh_Hmap_bijective k X V n

variable (p : ℕ) [Fact p.Prime]

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
