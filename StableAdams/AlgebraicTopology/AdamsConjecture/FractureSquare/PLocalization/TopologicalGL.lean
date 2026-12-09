module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.TopologicalStraightening
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The fracture square of the topological normalizer arrow is the componentwise `𝒫_p` of the topological GL points

The positive-grade rigid sections of the discrete-points Γ-spaces `ptUGL` are bar constructions of the *discrete*
groups `GL_I(ℂ)^δ` (`ptDiscFunctor` is the discrete point simplicial set); they are not simply connected, so the
inputs of `isEquiv_cmpHom` (simply connected target sections of finite integral homology) cannot
hold there at positive grades. The paper's square uses the topological models. This module
instantiates that comparison on the topological models
(`singularAnalyticRealization 𝟭 = Sing |·^{an}|`, `Wtop`), where the inputs hold:

* `bGLtop`, `bGLtop_lift`, **`betaGLtop`**, `betaGLtop_unit`: the bridge `Ψ(GL^{top}_p) ⟶ Ψ(GL^{top}) ⋙ C_p` on the whole
  rigid-section category (the slice bridges `bAll` on `WtopGL`);
* **`pLocHomTop`**, **`isEquiv_pLocHomTop`**:
  `afsObj(τ̃^{top} ≫ η^{top}) ⟶ componentwisePLocalization(GL^{top})` is an equivalence of Γ-spaces
  with rigid sections, given a vertex of each topological normalizer section, the rational
  homology equivalence of the topological `τ̃` (`tauTop`), and simply connected topological GL
  sections of finite integral homology. These last two inputs hold at every section with a
  vertex, by `sc_topGL_all` and by `fin_topGL_all` (the latter under `MatrixFactorFin`).
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKRational StableAdams.ArithmeticFractureSquare.Totalization
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.ModP.Et
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc

variable (p : ℕ) [Fact p.Prime] (eT₁ eT₃ : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
  (eR₃ : Vtx (singularAnalyticRealization (completionFunctor₀ p)))

/-- The slice bridges of the topological GL points. -/
abbrev bGLtop (n : ℕ) (I : Vec n) :
    (glDiskRigidSections (singularAnalyticRealization (completionFunctor₀ p)) eR₃).X.sec n I ⟶
      (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.sec n I ⋙ completionFunctor.{1} p :=
  bAll p (WtopGL n I) (I = zv (FinPt.of n))

theorem bGLtop_lift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (glDiskRigidSections (singularAnalyticRealization (completionFunctor₀ p)) eR₃).X.lift d I U ≫
        (bGLtop p eT₃ eR₃ n (MonoidGamma.push d I)).app (imageRS d I U) =
      (bGLtop p eT₃ eR₃ m I).app U ≫ (completionFunctor.{1} p).map ((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃).X.lift d I U) :=
  brC_natural p (fun h => (congrArg (MonoidGamma.push d) h).trans (push_zv d))
    (Wtop.map (fdRigC lftC (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U))

/-- **The bridge** `Ψ(GL^{top}_p) ⟶ Ψ(GL^{top}) ⋙ C_p`. -/
abbrev betaGLtop : Psi (glDiskRigidSections (singularAnalyticRealization (completionFunctor₀ p)) eR₃) ⟶
    Psi (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃) ⋙ completionFunctor.{1} p :=
  betaGen p (bGLtop p eT₃ eR₃) (bGLtop_lift p eT₃ eR₃)

instance isIso_betaGLtop : IsIso (betaGLtop p eT₃ eR₃) :=
  isIso_betaGen p _ _ fun n I => isIso_bAll p (WtopGL n I) _

theorem betaGLtop_unit : PsiMap (tGL (unitTop p) eT₃ eR₃) ≫ betaGLtop p eT₃ eR₃ =
    Functor.whiskerLeft (Psi (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃)) (completionUnitNatTrans.{1} p) :=
  betaGen_unit p _ _ (tGL (unitTop p) eT₃ eR₃) fun n I => etaG_bAll p (WtopGL n I) _

/-- **The comparison** `afsObj(τ̃^{top} ≫ η^{top}) ⟶ 𝒫_p(GL^{top})`. -/
abbrev pLocHomTop :
    afsObj (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃ ≫ tGL (unitTop p) eT₃ eR₃) ⟶ componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT₃) :=
  cmpHom p (rigTau (singularAnalyticRealization (𝟭 SSet.{0})) eT₁ eT₃) (tGL (unitTop p) eT₃ eR₃) (betaGLtop p eT₃ eR₃)
    (betaGLtop_unit p eT₃ eR₃)

/-- **The fracture square of the topological normalizer arrow is equivalent to the componentwise `p`-localization
of the topological GL points.** -/
theorem isEquiv_pLocHomTop (x : ∀ n I S, (((rowEN (singularAnalyticRealization (𝟭 SSet.{0})) eT₁).X.sec n I).obj S) _⦋0⦌)
    (hRat : ∀ n I S, IsRatHomologyEquiv ((tauTop eT₁ eT₃ n I).app S))
    (hSC : ∀ n I S, SimplyConnectedSpace (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (FinPt.of n))).obj S)))
    (hH : ∀ n I S, ∀ k : ℕ, Module.Finite ℤ (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{1} ℤ)
      (TopCat.of (SSet.toTop.obj ((GU (WtopGL n I) (I = zv (FinPt.of n))).obj S))) k)) :
    RigSObj.IsEquiv (pLocHomTop p eT₁ eT₃ eR₃) :=
  isEquiv_cmpHom p _ _ _ _ x hRat hSC hH

end StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
