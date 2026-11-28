module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RealizationRowCospan
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.AnalyticPoints.BaseChangeRigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.CompletedZigzag
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag

/-!
# The uncompleted analytic source and the completion unit

* the uncompleted universe-`1` analytic source `rigSObjAnU` with its completion unit `unitAnU : rigSObjAnU ⟶
  rigSObjAnCU p` (`normRigSHom` of `completionUnit₀`);
* the uncompleted analytic bridge `anBridgeRigSU` (an isomorphism on every section, `isEquiv_anBridgeRigSU`) and
  `anToRealU = anBridgeRigSU ≫ cNat 𝟭 : rigSObjAnU ⟶ 𝓑𝓝^{top}(ℂ, 𝒮^{top})`, an equivalence under `RigGeom`
  (`isEquiv_anToRealU`);
* **`unit_anToReal`**: `unitAnU ≫ anToReal = anToRealU ≫ unitTop` in `RigSObj.{1}` — the completion unit kept
  before the cancellation of `ι^{top}`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.GammaSpaceHomotopyTheory
  StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.EtaleHomotopyType.AnalyticMiddle

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve


variable (p : ℕ) [Fact p.Prime]
  (eL : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eR : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))

/-- The universe lift, as the post-functor of the uncompleted models. -/
abbrev idU : SSet.{0} ⥤ SSet.{1} := 𝟭 SSet.{0} ⋙ SSet.uliftFunctor.{1, 0}

/-- The vertex of the lifted analytic singular complex of the terminal nerve. -/
def eAnU : ((E0an ⋙ idU).obj (termC CT hTT)).obj (op (SimplexCategory.mk 0)) := ULift.up eAn

/-- **The uncompleted analytic Γ-space with rigid sections, in universe `1`.** -/
abbrev rigSObjAnU : RigSObj.{1} :=
  ⟨normGraded PZ CT hDT (E0an ⋙ idU) hTT eAnU,
    normRigS CT hDT (E0an ⋙ idU) hTT eAnU hRT (basepointFixed_SN ZB) (constSymm_SN ZB)⟩

/-- The completion unit `idU ⟶ compU p`. -/
abbrev unitU : idU ⟶ compU p := Functor.whiskerRight (unitNat p) SSet.uliftFunctor.{1, 0}

/-- **The completion unit of the analytic Γ-space with rigid sections, in universe `1`.** -/
def unitAnU : rigSObjAnU ⟶ rigSObjAnCU p :=
  normRigSHom CT hDT hRT (basepointFixed_SN ZB) (Functor.whiskerLeft E0an (unitU p)) hTT eAnU (eAnCU p)
    (constSymm_SN ZB)

/-- **The uncompleted analytic bridge** as a two-setting structurally natural family. -/
def anBridgeSTU : StructTransX CT lftC hDT (lft_hD fixedSN goodFactors_SN) hRT (lft_hR fixedSN goodFactors_SN)
    (basepointFixed_SN ZB) (basepointFixed_SN specC) (E0an ⋙ idU) (IsLFT.ι ⋙ anH ⋙ idU) :=
  StructTransX.ofComp E0an IsLFT.ι anH idU anBridgeF anBridgeR anSq_piece anSq_rig anSq_ins anSq_fdRig

variable (e0 : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (diagF (𝟭 SSet.{0}))) (eT : StableAdams.ArithmeticFractureSquare.ModP.Et.Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

/-- **The Γ-level uncompleted analytic bridge.** -/
def anBridgeRigSU :
    rigSObjAnU ⟶ StableAdams.ArithmeticFractureSquare.ModP.Et.etRigObj fixedSN goodFactors_SN (basepointFixed_SN specC)
      (constSymm_SN specC) (diagF (𝟭 SSet.{0})) e0 :=
  structRigSHomX anBridgeSTU hTT lft_hT eAnU e0 (constSymm_SN ZB) (constSymm_SN specC)

theorem isIso_anBridgeRigSU_φ (n : ℕ) (I : Vec n) (S : RS n) :
    IsIso ((show RigSHom _ _ from anBridgeRigSU e0).φ n I S) :=
  isIso_structRigSHomX_φ anBridgeSTU hTT lft_hT eAnU e0 (constSymm_SN ZB) (constSymm_SN specC)
    (fun J S => Functor.map_isIso idU (anH.map (bcNerveIso J S).inv)) n I S

theorem isEquiv_anBridgeRigSU : RigSObj.IsEquiv (anBridgeRigSU e0) := fun n I S => by
  have := isIso_anBridgeRigSU_φ e0 n I S
  exact SSetW.isWeakEquivalence_of_isIso _

/-- **The uncompleted analytic points to the topological source** `𝓑𝓝^{top}(ℂ, 𝒮^{top})`. -/
abbrev anToRealU :
    rigSObjAnU ⟶ StableAdams.ArithmeticFractureSquare.ModP.Et.rowS (singularAnalyticRealization (𝟭 SSet.{0})) eT :=
  anBridgeRigSU e0 ≫ StableAdams.ArithmeticFractureSquare.ModP.Et.tS (cNat (𝟭 SSet.{0})) e0 eT

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
/-- The uncompleted lifted comparison is a weak equivalence for a CGWH proper analytic simplicial space. -/
theorem weq_cNatId_app (A : LFTSimp) (hZ : StableAdams.SimplicialSpaceRealization.IsCGWHSimplicial (Zan A.obj))
    (hP : StableAdams.SimplicialSpaceRealization.IsProperSimplicialSpace (Zan A.obj)) :
    SSetW.IsWeakEquivalence ((cNat (𝟭 SSet.{0})).app A) :=
  StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (weq_cMap A.obj hZ hP)

/-- **The uncompleted realization comparison is an equivalence** under the geometric input. -/
theorem isEquiv_anRealU (hg : RigGeom) : RigSObj.IsEquiv (StableAdams.ArithmeticFractureSquare.ModP.Et.tS (cNat (𝟭 SSet.{0})) e0 eT) :=
  StableAdams.ArithmeticFractureSquare.ModP.Et.weq_etRigHom_φ goodFactors_SN (basepointFixed_SN specC) (constSymm_SN specC) e0 eT _
    (fun J S => weq_cNatId_app (rigC fixedSN lftC (lft_hR fixedSN goodFactors_SN) J S) (hg J S).1 (hg J S).2)

theorem isEquiv_anToRealU (hg : RigGeom) : RigSObj.IsEquiv (anToRealU e0 eT) :=
  isEquiv_comp (isEquiv_anBridgeRigSU e0) (isEquiv_anRealU e0 eT hg)

/-- The completion unit on the analytic models `diagF`. -/
abbrev unitD : diagF (𝟭 SSet.{0}) ⟶ diagF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) :=
  Functor.whiskerLeft (IsLFT.ι ⋙ anH) (unitU p)

/-- The analytic bridge commutes with the completion unit on the unnormalized Γ-diagrams. -/
theorem unit_anBridge_preGamma :
    preGammaMap PZ CT hDT (Functor.whiskerLeft E0an (unitU p)) ≫ structPreGammaMapX (anBridgeST p) =
      structPreGammaMapX anBridgeSTU ≫ preGammaMap fixedSN lftC (lft_hD fixedSN goodFactors_SN) (unitD p) :=
  NatTrans.ext (funext fun _ => NatTrans.ext (funext fun s => ConcreteCategory.hom_ext _ _ fun r => by
    obtain ⟨a, x⟩ := r
    exact congrArg (Sigma.mk a) (congrFun (congrArg (fun φ => (ConcreteCategory.hom (NatTrans.app φ s) : _ → _))
      ((unitU p).naturality (anBridgeF (vecI a))).symm) x)))

/-- **The analytic bridge commutes with the completion unit**: `unit ≫ anBridge = anBridge⁰ ≫ unit`. -/
theorem unit_anBridge :
    unitAnU p ≫ anBridgeRigS p eL = anBridgeRigSU e0 ≫ StableAdams.ArithmeticFractureSquare.ModP.Et.tS (unitD p) e0 eL :=
  RigSHom.ext (GradedHom.ext (ObjectProperty.hom_ext _
    ((EtGamma.normMap_comp _ _ _ _ _).symm.trans ((congrArg (EtGamma.normMap _ _) (unit_anBridge_preGamma p)).trans
      (EtGamma.normMap_comp _ _ _ _ _)))))

attribute [local semireducible] StableAdams.AlgebraicPermutativeCategories.bisimplicialDiag in
/-- **The completion unit commutes with the realization comparison**: `unit ≫ cNat_{C_p} = cNat_𝟭 ≫ unitTop`. -/
theorem unitD_cNat :
    unitD p ≫ cNat (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) = cNat (𝟭 SSet.{0}) ≫ StableAdams.ArithmeticFractureSquare.ModP.Et.unitTop p :=
  NatTrans.ext (funext fun A => (SSet.uliftFunctor.{1, 0}.map_comp _ _).symm.trans
    ((congrArg SSet.uliftFunctor.{1, 0}.map ((unitNat p).naturality (cMap A.obj)).symm).trans
      (SSet.uliftFunctor.{1, 0}.map_comp _ _)))

/-- **The completion unit before the cancellation**: `unit ≫ anToReal = anToReal⁰ ≫ unitTop` in `RigSObj.{1}`. -/
theorem unit_anToReal :
    unitAnU p ≫ anToReal p eL eR =
      anToRealU e0 eT ≫ StableAdams.ArithmeticFractureSquare.ModP.Et.tS (StableAdams.ArithmeticFractureSquare.ModP.Et.unitTop p) eT eR := by
  rw [anToReal, ← Category.assoc, unit_anBridge p eL e0, Category.assoc, anToRealU, Category.assoc,
    ← StableAdams.ArithmeticFractureSquare.ModP.Et.etRigHom_comp, ← StableAdams.ArithmeticFractureSquare.ModP.Et.etRigHom_comp]
  exact congrArg (anBridgeRigSU e0 ≫ ·) (StableAdams.ArithmeticFractureSquare.ModP.Et.etRigHom_congr _ _ _ _ _ (unitD_cNat p))

end StableAdams.ArithmeticFractureSquare.PointNerve
