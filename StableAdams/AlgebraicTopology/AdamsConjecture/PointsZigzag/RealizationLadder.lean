module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticZigzag
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeRigidSection
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FiniteFieldToRealization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Forward maps of the rows of the analytic-source ladder

In the paper's zigzag (`fracture-glued-zigzag`) the forward leg out of the completed finite-field
points `𝓑𝓝(F̄_q)^_p` is `ι̂ ≫ bridge ≫ η̃ ≫ α̃` (`finToEt`). The rows `SÉt`, `H`, `L` of the ladder
`ét ← SÉt → H ← L → R` have the forward maps

* `gS = ι̂ ≫ bridge ≫ η̃`, with `gS ≫ α̃ = finToEt` (`gS_alpha`);
* `gH = gS ≫ β_v`, with the evaluated `β` at the chosen point `v`;
* `gL = ι̂ ≫ bridge ≫ point`, with `gL ≫ tgt = gH` (`gL_tgt`, from the literal lifted square
  `row_lifted_square`) and `gL ≫ real = finToReal` (`gL_real`, from `finToReal_factor`).

On the `GL(𝒟)` rows, `α̃` is sectionwise a weak equivalence under `AlphaWeak` (`weq_alphaGL`), and
so is `tgt` (`weq_tgtGL`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 20000000

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (hpq : p ≠ q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

variable (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN)
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- The forward map of the `SÉt` row: `ι̂ ≫ bridge ≫ η̃`. -/
abbrev gS : rigSObjFCU p (Fqbar q) ⟶
    rowS (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
      ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))) eS :=
  teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫
    rowEta p goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) eP eS

/-- The forward map of the `H` row: `ι̂ ≫ bridge ≫ η̃ ≫ β_v` (the evaluation of `β` at the chosen point `v`). -/
abbrev gH : rigSObjFCU p (Fqbar q) ⟶ rowS (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eH :=
  gS p E eP eS ≫ rowBetaE p goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) v eS eH

/-- The forward map of the `L` row: `ι̂ ≫ bridge ≫ point`. -/
abbrev gL : rigSObjFCU p (Fqbar q) ⟶ rowS (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL :=
  teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫ tS (pointN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eP eL

theorem gS_alpha :
    gS p E eP eS ≫ tS (alphaTildeN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eS eE =
      finToEt p E eP eS eE := by
  simp only [Category.assoc]

theorem gL_tgt :
    gL p E eP eL ≫ tS (tgtN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL eH = gH p E eP eS v eH := by
  simp only [Category.assoc]
  rw [← row_lifted_square p goodFactors_SN (basepointFixed_SN specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_SN specC) v eP eS eH eL]

theorem gL_real :
    gL p E eP eL ≫ tS (realN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL eR = finToReal p eL eR E :=
  (by simp only [Category.assoc] : gL p E eP eL ≫ tS (realN _) eL eR =
      teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫
        (tS (pointN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eP eL ≫ tS (realN _) eL eR)).trans
    ((congrArg (fun x => teichRigSCU p E ≫ ptsBaseChangeRigS p eP ≫ x) (etRigHom_comp _ _ _ eP eL eR _ _).symm).trans
      (finToReal_factor p eP eL eR E).symm)

variable (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

variable (hαG : AlphaWeak p _ goodFactors_DGL)

include hαG in
theorem weq_alphaGL (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from
      tGL (alphaTildeN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eS₃ e₃).φ n I S) :=
  weq_rowAlpha p goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) hαG eS₃ e₃ n I S

theorem weq_tgtGL (n : ℕ) (I : Vec n) (S : RS n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from
      tGL (tgtN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL₃ eH₃).φ n I S) :=
  weq_rowTgtN p goodFactors_DGL (basepointFixed_DGL specC) (StableAdams.AlgebraicPermutativeCategories.constSymm_DGL specC) eL₃ eH₃ n I S

end StableAdams.ArithmeticFractureSquare.PointNerve
