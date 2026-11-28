module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRowCospan
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The topological normalizer sections and the topological `τ̃`

* `WtopEN n I`: the diagram of topological normalizer sections of `𝒟¹` at `(𝐧, I)`; the rigid
  sections of `rowEN (singularAnalyticRealization 𝟭) e` are `GU (WtopEN n I)` definitionally
  (`topEN_sec`);
* `srcTop`: the map from the discrete to the topological points of the normalizer,
  `𝓝(ℂ, 𝒟¹(ℂ)) ⟶ 𝓝^{top}(ℂ, 𝒟^{top,1}(ℂ))`, on rigid sections;
* `tauTop`: the topological `τ̃ : 𝓝^{top}(ℂ, 𝒟^{top,1}) ⟶ GL^{top}(ℂ, 𝒟^{top})` on rigid sections.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.ModP
 StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP.Et

/-! ### The topological source -/

/-- The diagram of topological normalizer sections of `𝒟¹` at `(𝐧, I)`. -/
abbrev WtopEN (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{0} :=
  secC (P := fixedEN) lftC Wtop (lft_hR fixedEN goodFactors_EN) (basepointFixed_EN specC) n I

theorem topEN_sec (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    (rowEN (singularAnalyticRealization (𝟭 SSet.{0})) e).X.sec n I = GU (WtopEN n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) := rfl

/-- **The discrete-to-topological normalizer points** `𝓝(ℂ, 𝒟¹(ℂ)) ⟶ 𝓝^{top}(ℂ, 𝒟^{top,1}(ℂ))` on rigid sections. -/
abbrev srcTop (eU₁ : Vtx (ptsF (𝟭 SSet.{0}))) (eT₁ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    (ptUEN eU₁).X.sec n I ⟶ GU (WtopEN n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :=
  secNat (tEN cTop eU₁ eT₁) n I

/-- **The topological `τ̃`** `𝓝^{top}(ℂ, 𝒟^{top,1}) ⟶ GL^{top}(ℂ, 𝒟^{top})` on rigid sections. -/
abbrev tauTop (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (n : ℕ) (I : Vec n) :
    GU (WtopEN n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) ⟶ GU (WtopGL n I) (I = zv (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :=
  secNat (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃) n I

variable (p : ℕ) [Fact p.Prime]

end StableAdams.ArithmeticFractureSquare.ModP.Et
