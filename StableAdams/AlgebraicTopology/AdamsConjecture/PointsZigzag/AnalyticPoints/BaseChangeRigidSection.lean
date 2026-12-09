module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeSquares
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.RealizationModel
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.BaseChange.RigidSection
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# From the completed finite-field points to the realization source of `κ₂`

* `anBridgeST p`: the analytic bridge `H (bcNerveIso)⁻¹`, completed and lifted, as a two-setting
  structurally natural family from `E0an ⋙ compU p` on `CT` to `diagF C_p` on `lftC`;
* `anBridgeRigS p e : rigSObjAnCU p ⟶ etRigObj fixedSN … (diagF C_p) e`: the induced Γ-level
  analytic bridge;
* `anRealRigS p e e'`: the rigid map of the realization comparison
  `cNat C_p : diagF C_p ⟶ singularAnalyticRealization C_p`;
* `RigGeom`: the explicit geometric input that the analytic simplicial spaces of the rigid nerves of
  the `ℂ`-form sphere system are CGWH and proper, the exact hypotheses of `isWeak_qZ`;
* `anToReal p e e' = anBridgeRigS ≫ anRealRigS`, from `rigSObjAnCU p` to
  `etRigObj fixedSN … (singularAnalyticRealization C_p) e'`;
* **`finToReal = ι^{top} ≫ anToReal`**, from the completed finite-field points `rigSObjFCU p (F̄_q)`
  of the `(S, N)` system to the completed realization Γ-space `𝓑𝓝^{top}(ℂ, 𝒮^{top})^_p` of
  `zigzag2`/`κ₂`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.AnalyticMiddle

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable (p : ℕ) [Fact p.Prime]

/-- **The completed, lifted analytic bridge as a two-setting structurally natural family.** -/
def anBridgeST : StructTransX CT lftC hDT (lft_hD fixedSN goodFactors_SN) hRT (lft_hR fixedSN goodFactors_SN)
    (basepointFixed_SN ZB) (basepointFixed_SN specC) (E0an ⋙ compU p) (IsLFT.ι ⋙ anH ⋙ compU p) :=
  StructTransX.ofComp E0an IsLFT.ι anH (compU p) anBridgeF anBridgeR anSq_piece anSq_rig anSq_ins anSq_fdRig

variable (e : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (e' : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- **The Γ-level analytic bridge.** -/
def anBridgeRigS :
    rigSObjAnCU p ⟶ StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC)
      (constSymm_SN specC) (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e :=
  structRigSHomX (anBridgeST p) hTT lft_hT (eAnCU p) e (constSymm_SN ZB) (constSymm_SN specC)

/-- **The realization comparison** `diag Sing (−)^{an} ⟶ Sing |(−)^{an}|` on the sphere-system Γ-spaces. -/
abbrev anRealRigS :
    StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC)
        (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e ⟶
      StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC)
        (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e' :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.etRigHom goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC)
    (cNat (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e e'

/-- The geometric input: the analytic simplicial spaces of the rigid nerves of the `ℂ`-form sphere system are CGWH
and proper (the hypotheses of `isWeak_qZ`). -/
def RigGeom : Prop :=
  ∀ {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n)),
    StableAdams.SimplicialSpaceRealization.IsCGWHSimplicial (Zan (rigN fixedSN J S)) ∧
      StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (Zan (rigN fixedSN J S))

/-- The completed analytic points to the completed realization Γ-space. -/
abbrev anToReal :
    rigSObjAnCU p ⟶ StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC)
      (constSymm_SN specC) (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e' :=
  anBridgeRigS p e ≫ anRealRigS p e e'

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)

/-- **The completed finite-field points to the completed realization Γ-space**: `ι^{top} ≫ anToReal`. -/
abbrev finToReal :
    rigSObjFCU p (Fqbar q) ⟶ StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC)
      (constSymm_SN specC) (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)) e' :=
  iotaTopRigSCU p E ≫ anToReal p e e'

end StableAdams.ArithmeticFractureSquare.PointNerve
