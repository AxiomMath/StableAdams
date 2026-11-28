module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.TwoStageLadder
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.RealizationLadder
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.UncompletedAnalyticSourceEquiv
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict rigid-model ladder between the paper's topological `κ̂` and `κ₂`

All maps are actual morphisms of Γ-spaces with rigid sections, every square an equality of morphisms (`hat2`/`kap2`
of `AdamsLadder`). For the paper's row with model `F` and forward map `g` the packaged `κ̂` is `kapF`; the étale
instance is `kapAn` (`kapF_et`, by `rfl`).

* model ladders (`hatModelF`, `hatModelF_kap`, `isEquiv_hatModelF`) and the four instances
  `ladSEt : SÉt → ét` (`α̃`), `ladSH : SÉt → H` (`β_v`), `ladLH : L → H` (`tgt`), `ladLR : L → R` (`real`);
* on the `R` row: **`ladCancel`** (cancellation of `ι^{top}`, `finToReal = ι^{top} ≫ anToReal`), **`ladSrc`** (from the
  one-backward-leg analytic row `hatA`), **`ladZig2`** (to `hatRow (unitTop p)`, the source of `κ₂`, along
  `anToRealU`, from `unit_anToReal`), with their `κ̂`-squares and equivalence lemmas.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eL : Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR₁ eR eR₃ : Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e0 : Vtx (diagF (𝟭 SSet.{0}))) (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

/-! ### The `R` row: cancellation, source comparison, and the step to `κ₂` -/

/-- The packaged `R` row `𝓑𝓝^{top} →η ⋯ ←ι^{top} 𝓑𝓝(F̄_q)^_p →finToReal R(𝒮) ←z R(𝒟¹) →τ̃ R(GL(𝒟))`. -/
abbrev hatR : RigSObj.{1} :=
  hat2 (unitAnU p) (iotaTopRigSCU p E) (finToReal p eL eR E) (rigZ (singularAnalyticRealization _) eR₁ eR) (fun n V => rowS_dsub_zero eR n V)

abbrev kapR : hatR p E eL eR₁ eR ⟶ glDiskRigidSections (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₃ :=
  kap2 (unitAnU p) (iotaTopRigSCU p E) (finToReal p eL eR E) (rigZ (singularAnalyticRealization _) eR₁ eR) (rigTau (singularAnalyticRealization _) eR₁ eR₃)
    (fun n V => rowS_dsub_zero eR n V) (fun _ V => glDiskRigidSections_dsub_zero eR₃ rfl V)

/-- The cancelled `R` row (first backward leg `𝟙`, forward map `anToReal`). -/
abbrev hatRc : RigSObj.{1} :=
  nObj (kap1c (unitAnU p) (fun n V => rowS_dsub_zero eR n V) (anToReal p eL eR)) (rigZ (singularAnalyticRealization _) eR₁ eR)

abbrev kapRc : hatRc p eL eR₁ eR ⟶ glDiskRigidSections (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₃ :=
  nKapHom (kap1c (unitAnU p) (fun n V => rowS_dsub_zero eR n V) (anToReal p eL eR)) (rigZ (singularAnalyticRealization _) eR₁ eR)
    (rigTau (singularAnalyticRealization _) eR₁ eR₃) (fun _ V => glDiskRigidSections_dsub_zero eR₃ rfl V)

/-- The one-stage straightening of the analytic row `𝓑𝓝^{top} →(η ≫ anToReal) R(𝒮) ←z ⋯ →τ̃ ⋯`. -/
abbrev hatA : RigSObj.{1} := nObj (unitAnU p ≫ anToReal p eL eR) (rigZ (singularAnalyticRealization _) eR₁ eR)

abbrev kapA : hatA p eL eR₁ eR ⟶ glDiskRigidSections (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₃ :=
  nKapHom (unitAnU p ≫ anToReal p eL eR) (rigZ (singularAnalyticRealization _) eR₁ eR) (rigTau (singularAnalyticRealization _) eR₁ eR₃)
    (fun _ V => glDiskRigidSections_dsub_zero eR₃ rfl V)

/-- **Cancellation of `ι^{top}`** `hatR ⟶ hatRc`. -/
abbrev ladCancel : hatR p E eL eR₁ eR ⟶ hatRc p eL eR₁ eR :=
  hatCancel (unitAnU p) (iotaTopRigSCU p E) (finToReal p eL eR E) (rigZ (singularAnalyticRealization _) eR₁ eR)
    (fun n V => rowS_dsub_zero eR n V) (anToReal p eL eR) rfl

theorem ladCancel_kap : ladCancel p E eL eR₁ eR ≫ kapRc p eL eR₁ eR eR₃ = kapR p E eL eR₁ eR eR₃ ≫ 𝟙 _ :=
  hatCancel_kap _ _ _ _ _ _ _ _ _

/-- **The source comparison** `hatA ⟶ hatRc`. -/
abbrev ladSrc : hatA p eL eR₁ eR ⟶ hatRc p eL eR₁ eR :=
  hatSrc (unitAnU p) (rigZ (singularAnalyticRealization _) eR₁ eR) (fun n V => rowS_dsub_zero eR n V) (anToReal p eL eR)

theorem ladSrc_kap : ladSrc p eL eR₁ eR ≫ kapRc p eL eR₁ eR eR₃ = kapA p eL eR₁ eR eR₃ ≫ 𝟙 _ :=
  hatSrc_kap _ _ _ _ _ _

theorem unitAnU_anToReal : anToRealU e0 eT ≫ tS (unitTop p) eT eR = (unitAnU p ≫ anToReal p eL eR) ≫ 𝟙 _ := by
  rw [Category.comp_id]
  exact (unit_anToReal p eL eR e0 eT).symm

/-- **The step to `κ₂`** `hatA ⟶ hatRow (unitTop p)`. -/
abbrev ladZig2 : hatA p eL eR₁ eR ⟶ hatRow (unitTop p) eT eR₁ eR :=
  hatSrcChange (rigZ (singularAnalyticRealization _) eR₁ eR) (unitAnU p ≫ anToReal p eL eR) (tS (unitTop p) eT eR) (anToRealU e0 eT)
    (unitAnU_anToReal p eL eR e0 eT)

theorem ladZig2_kap : ladZig2 p eL eR₁ eR e0 eT ≫ kapRow (unitTop p) eT eR₁ eR eR₃ = kapA p eL eR₁ eR eR₃ ≫ 𝟙 _ :=
  hatSrcChange_kap _ _ _ _ _ _ _

variable (hpq : p ≠ q) (hzR : RigSObj.IsEquiv (rigZ (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eR₁ eR))

include hpq hzR in
theorem isEquiv_ladCancel : RigSObj.IsEquiv (ladCancel p E eL eR₁ eR) :=
  isEquiv_hatCancel _ _ _ _ _ _ _ (isEquiv_iotaTopRigSCU p E hpq) hzR

include hzR in
theorem isEquiv_ladSrc : RigSObj.IsEquiv (ladSrc p eL eR₁ eR) :=
  isEquiv_hatSrc _ _ _ _ (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _) hzR

include hzR in
theorem isEquiv_ladZig2 : RigSObj.IsEquiv (ladZig2 p eL eR₁ eR e0 eT) :=
  isEquiv_hatSrcChange _ _ _ _ _ (isEquiv_anToRealU_SN e0 eT) hzR

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections AlgebraicGeometry MonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.EtGamma
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder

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

/-- The packaged two-stage straightening of the paper row with model `F`, forward map `g`. -/
abbrev hatF {F : LFTSimp ⥤ SSet.{1}} (e₁' e' : Vtx F) (g : rigSObjFCU p (Fqbar q) ⟶ rowS F e') : RigSObj.{1} :=
  hat2 (unitAnU p) (iotaTopRigSCU p E) g (rigZ F e₁' e') (fun n V => rowS_dsub_zero e' n V)

/-- The packaged `κ̂` of the paper row with model `F`. -/
abbrev kapF {F : LFTSimp ⥤ SSet.{1}} (e₁' e' e₃' : Vtx F) (g : rigSObjFCU p (Fqbar q) ⟶ rowS F e') :
    hatF p E e₁' e' g ⟶ glDiskRigidSections F e₃' :=
  kap2 (unitAnU p) (iotaTopRigSCU p E) g (rigZ F e₁' e') (rigTau F e₁' e₃')
    (fun n V => rowS_dsub_zero e' n V) (fun _ V => glDiskRigidSections_dsub_zero e₃' rfl V)

/-- **A transformation of models gives a strict ladder of packaged `κ̂`.** -/
abbrev hatModelF {F F' : LFTSimp ⥤ SSet.{1}} (c : F ⟶ F') (e₁' e' : Vtx F) (f₁ f : Vtx F')
    (g : rigSObjFCU p (Fqbar q) ⟶ rowS F e') (g' : rigSObjFCU p (Fqbar q) ⟶ rowS F' f) (h : g ≫ tS c e' f = g') :
    hatF p E e₁' e' g ⟶ hatF p E f₁ f g' :=
  hatModel (unitAnU p) (iotaTopRigSCU p E) g (rigZ F e₁' e') (fun n V => rowS_dsub_zero e' n V) g'
    (rigZ F' f₁ f) (fun n V => rowS_dsub_zero f n V) (tS c e' f) (tEN c e₁' f₁) h (z_square c e₁' e' f₁ f)

theorem hatModelF_kap {F F' : LFTSimp ⥤ SSet.{1}} (c : F ⟶ F') (e₁' e' e₃' : Vtx F) (f₁ f f₃ : Vtx F')
    (g : rigSObjFCU p (Fqbar q) ⟶ rowS F e') (g' : rigSObjFCU p (Fqbar q) ⟶ rowS F' f) (h : g ≫ tS c e' f = g') :
    hatModelF p E c e₁' e' f₁ f g g' h ≫ kapF p E f₁ f f₃ g' = kapF p E e₁' e' e₃' g ≫ tGL c e₃' f₃ :=
  hatModel_kap _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (tau_square c e₁' e₃' f₁ f₃).symm

theorem isEquiv_hatModelF {F F' : LFTSimp ⥤ SSet.{1}} (c : F ⟶ F') (e₁' e' : Vtx F) (f₁ f : Vtx F')
    (g : rigSObjFCU p (Fqbar q) ⟶ rowS F e') (g' : rigSObjFCU p (Fqbar q) ⟶ rowS F' f) (h : g ≫ tS c e' f = g')
    (hz : RigSObj.IsEquiv (rigZ F e₁' e')) (hz' : RigSObj.IsEquiv (rigZ F' f₁ f)) :
    RigSObj.IsEquiv (hatModelF p E c e₁' e' f₁ f g g' h) :=
  isEquiv_hatModel _ _ _ _ _ _ _ _ _ _ _ _ hz hz'

/-! ### The four model ladders of the paper row -/

/-- `SÉt → ét` (`α̃`). -/
abbrev ladSEt := hatModelF p E (alphaTildeN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eS₁ eS e₁ eE
  (gS p E eP eS) (finToEt p E eP eS eE) (gS_alpha p E eP eS eE)

/-- `SÉt → H` (`β_v`). -/
abbrev ladSH := hatModelF p E (betaEN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) v) eS₁ eS eH₁ eH
  (gS p E eP eS) (gH p E eP eS v eH) rfl

/-- `L → H` (`tgt`). -/
abbrev ladLH := hatModelF p E (tgtN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL₁ eL eH₁ eH
  (gL p E eP eL) (gH p E eP eS v eH) (gL_tgt p E eP eS v eH eL)

/-- `L → R` (`real`). -/
abbrev ladLR := hatModelF p E (realN (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) eL₁ eL eR₁ eR
  (gL p E eP eL) (finToReal p eL eR E) (gL_real p E eP eL eR)

/-- **The `ét` package is `hatAn`/`kapAn`.** -/
theorem kapF_et : kapF p E e₁ eE e₃ (finToEt p E eP eS eE) = StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop.kapAn p E eP eS eE e₁ e₃ :=
  rfl

end StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsLadder
