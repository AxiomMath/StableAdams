module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.HomotopyCartesian
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.LocalizationZigzag
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Adams-equivariant `p`-local object on the topological route (statement `main`, up to the clauses of `GL^{top}`)

**`adams_main_top`**: the rigid Reedy replacement `B̃ = R(afsObj(kapAn))` of the actual fracture square of the paper's
topological `κ̂` carries the Adams operation `R(ψ̂)`. `η_R` is a `ψ`-equivariant equivalence, the projections of `B̃`
are Kan fibrations and its zero base is BF-fibrant (`adams_top_afs`), and `B̃` is weakly equivalent to
the componentwise `p`-localization `componentwisePLocalization(GL^{top})` ("firstly" of the paper). For every `(𝐧, I, S)`, every singleton
family and every pointed `d`, the sectioned clauses (2) and (3) of `B̃` hold iff they hold for `componentwisePLocalization(GL^{top})`.
-/

open CategoryTheory Limits Simplicial StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.ArithmeticFracture
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat Opposite
open StableAdams.GammaSpaceHomotopyTheory MonoidalCategory StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS₁ eS eS₃ : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (e₁ eE e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (v : 𝟙_ SSet.{1} ⟶ (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ)))
  (eH₁ eH eH₃ : Vtx (tgtF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eL₁ eL eL₃ : Vtx (liftF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

variable (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hαS : AlphaWeak p _ goodFactors_SN) (hαE : AlphaWeak p _ goodFactors_EN) (hαG : AlphaWeak p _ goodFactors_DGL)
  (hpq : p ≠ q)

  (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

/-- `B̃ = R(afsObj(kapAn))`. -/
abbrev tildeB : RigSObj.{1} :=
  StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.RF.obj (afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃))

include eS₁ eS₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₃ e0 eT hz hαS hαE hαG hpq hzR in
/-- **The paper's statement `main` on the topological route, up to the sectioned clauses of `componentwisePLocalization(GL^{top})`.** -/
theorem adams_main_top (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (hzT : ZWeak (singularAnalyticRealization (𝟭 SSet.{0}))) :
    RigSObj.IsEquiv (StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.ηR.app
        (afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃))) ∧
      StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.psiAFSTop p E eP eS eE e₁ e₃ ≫ StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.ηR.app
          (afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃)) =
        StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.ηR.app (afsObj (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃)) ≫
          StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr.RF.map (StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.psiAFSTop p E eP eS eE e₁ e₃) ∧
      (∀ (n : ℕ) (I : Vec n) (S : RS n), HomotopicalAlgebra.fibrations SSet.{1}
        (StableAdams.ArithmeticFractureSquare.RigidReedy.projZero (tildeB p E eP eS e₁ eE e₃) n I S)) ∧
      StableAdams.SectionedFibrationClassification.BFGamma.BFFib (Limits.terminal.from (tildeB p E eP eS e₁ eE e₃).X.zeroGamma) ∧
      RigSObj.WeaklyEquivalent (tildeB p E eP eS e₁ eE e₃) (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)) ∧
      (∀ {n k : ℕ} (I : Vec n) (S : RS n) (ds : Fin k → (FinPt.of n ⟶ FinPt.of 1)),
        SecU.Clause2HC (tildeB p E eP eS e₁ eE e₃).X I S ds ↔
          SecU.Clause2HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X I S ds) ∧
      (∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
        SecU.Clause3HC (tildeB p E eP eS e₁ eE e₃).X d I U ↔
          SecU.Clause3HC (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)).X d I U) := by
  obtain ⟨h1, h2, h3, h4⟩ := StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.adams_top_afs p E eP eS eE e₁ e₃
  have hW : RigSObj.WeaklyEquivalent (tildeB p E eP eS e₁ eE e₃) (componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)) :=
    .trans _ _ _ (.symm _ _ (.rel _ _ ⟨_, h1⟩))
      (weaklyEquivalent_afsKapAn_plTop p E eP eS₁ eS eS₃ e₁ eE e₃ v eH₁ eH eH₃ eL₁ eL eL₃ eR₁ eR eR₃ e0 eT
        hz hαS hαE hαG hpq hzR eT₁ eT₃ hzT)
  exact ⟨h1, h2, h3, h4, hW, fun I S ds => SecU.clause2HC_transfer I S ds hW,
    fun d I U => SecU.clause3HC_transfer d I U hW⟩

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
