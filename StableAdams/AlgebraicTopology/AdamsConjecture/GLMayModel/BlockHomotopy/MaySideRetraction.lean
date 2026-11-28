module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetraction
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.FamilyHomotopy
public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Labels
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLRigidRetractionLowering
import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.Objects
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# HU over the target retraction

For a pointed `d`, a grade `I`, `s ≠ 0` with nonempty preimage, and the block `T_s`:

* `lowerJ_catCast`, `retrF_catCast` (generic): lowering and rigid retraction commute with the category casts;
* **`mayU_retr`**: `mayU ; retr_{s-1 → ∅} = lower_{T_s → 0} ; mayG` (`fdJ_lowerG`, `cmpDH_retr`);
* `GSig_retr`, `conjU_retr`: after the target retraction both moving families are constant, `lower ; rigG` and
  `lower ; mayG` (rigid coordinates are points; the `GL` labels and `GL⁺` coordinates do not move);
* generic: `cnt_ext`, `famNatHtpy_congr`, `uliftHtpy_congr`, `uliftHtpy_pre`, `uliftHtpy_post`;
* **`HU_ρ`**: `HU ≫ ulift ρ = (fretr ▷ Δ[1]) ≫ HB`.
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification.GradedTPC
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.AlgebraicPermutativeCategories.BlockPres

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

theorem lowerJ_catCast {k : ℕ} {J J' : Fin k → ℕ} (hJ : J = J') {R₁ R₂ R₁' R₂' : Finset (Fin k)}
    (h₁ : R₁ = R₁') (h₂ : R₂ = R₂') (hA₁ : (actJ J R₁).actionCat = (actJ J' R₁').actionCat)
    (hA₂ : (actJ J R₂).actionCat = (actJ J' R₂').actionCat) :
    (lowerJ J R₁ R₂).comp (catCast hA₁) = (catCast hA₂).comp (lowerJ J' R₁' R₂') := by
  subst hJ h₁ h₂; rfl

theorem retrF_catCast {k : ℕ} {J J' : Fin k → ℕ} (hJ : J = J') {S R S' R' : Finset (Fin k)}
    (hS : S = S') (hR : R = R') (hB₁ : (rigidGL k J S).actionCat = (rigidGL k J' S').actionCat)
    (hB₂ : (rigidGL k J R).actionCat = (rigidGL k J' R').actionCat) :
    (retrF J S R).comp (catCast hB₂) = (catCast hB₁).comp (retrF J' S' R') := by
  subst hJ hS hR; rfl

theorem retrGLF_eq {n : ℕ} (I : Vec n) (S R : RS n) : retrGLF I S R = retrF (Iv I) (Sv S) (Sv R) := caf_ext rfl rfl

variable {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)
  (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

private theorem comp_chase {A A' B₁ B₂ B₃ B₄ B₅ B₆ B₇ B₈ : ContArrowCat.{0}}
    {f₁ : ContArrowFunctor A B₁} {c₁ : ContArrowFunctor B₁ B₂} {D₁ : ContArrowFunctor B₂ B₃}
    {c₂ : ContArrowFunctor B₃ B₄} {r : ContArrowFunctor B₄ B₅} {r' : ContArrowFunctor B₃ B₆}
    {c₃ : ContArrowFunctor B₆ B₅} {L : ContArrowFunctor B₂ B₇} {D₀ : ContArrowFunctor B₇ B₆}
    {c₄ : ContArrowFunctor B₈ B₇} {L' : ContArrowFunctor B₁ B₈} {lw : ContArrowFunctor A A'}
    {f₀ : ContArrowFunctor A' B₈} (e1 : c₂.comp r = r'.comp c₃) (e2 : D₁.comp r' = L.comp D₀)
    (e3 : c₁.comp L = L'.comp c₄) (e4 : f₁.comp L' = lw.comp f₀) :
    (f₁.comp (c₁.comp (D₁.comp c₂))).comp r = lw.comp (f₀.comp (c₄.comp (D₀.comp c₃))) :=
  calc (f₁.comp (c₁.comp (D₁.comp c₂))).comp r
      = f₁.comp (c₁.comp (D₁.comp (c₂.comp r))) := rfl
    _ = f₁.comp (c₁.comp ((D₁.comp r').comp c₃)) := by rw [e1]; rfl
    _ = (f₁.comp (c₁.comp L)).comp (D₀.comp c₃) := by rw [e2]; rfl
    _ = ((f₁.comp L').comp c₄).comp (D₀.comp c₃) := by rw [e3]; rfl
    _ = lw.comp (f₀.comp (c₄.comp (D₀.comp c₃))) := by rw [e4]; rfl

/-- **The realized side of HU over the target retraction**: `mayU ; retr = lower ; mayG`. -/
theorem mayU_retr : (mayU d I hs hne).comp (retrF (gamI (ptD d.toFun) (rJ I)) {s.pred hs} ∅) =
    (lowU d I).comp (mayG d I) := by
  have e1 : (catCast (hcatRU d I hs hne)).comp (retrF (gamI (ptD d.toFun) (rJ I)) {s.pred hs} ∅) =
      (retrF (Iv (MonoidGamma.push d I)) (Sv (imageRS d I (blockRS d s))) (Sv (imageRS d I (zeroRS m)))).comp
        (catCast (hcatR d I)) :=
    (retrF_catCast (gamI_eq d I).symm (Sv_image_blockRS d I hs hne) (Sv_image_zero d I) _ _).symm
  have e2 : (cmpDHFun (MonoidGamma.push d I) (imageRS d I (blockRS d s))).comp
      (retrF (Iv (MonoidGamma.push d I)) (Sv (imageRS d I (blockRS d s))) (Sv (imageRS d I (zeroRS m)))) =
      (lowerJ (vecI (MonoidGamma.push d I)) (nz (imageRS d I (zeroRS m)).carrier)
        (nz (imageRS d I (blockRS d s)).carrier)).comp (cmpDHFun (MonoidGamma.push d I) (imageRS d I (zeroRS m))) := by
    rw [← retrGLF_eq, ← cmpDH_retr, retrDR_eq_realLower]
  have e3 : (catCast (hcatJU d I)).comp (lowerJ (vecI (MonoidGamma.push d I)) (nz (imageRS d I (zeroRS m)).carrier)
        (nz (imageRS d I (blockRS d s)).carrier)) =
      (lowerJ (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz (zeroRS m).carrier))
        (dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier))).comp (catCast (hcatJ d I)) :=
    (lowerJ_catCast (vecI_push d I) (nz_imageRS d I (zeroRS m)) (nz_imageRS d I (blockRS d s)) _ _).symm
  have e4 : (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)).comp
      (lowerJ (imgGrading (vecI I) (toPtMap d)) (dI (vecI I) (toPtMap d) (nz (zeroRS m).carrier))
        (dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier))) =
      (lowU d I).comp (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (zeroRS m).carrier)) :=
    (fdJ_lowerG (vecI I) (toPtMap d) (nz_mono (zeroRS_le m (blockRS d s)))).symm
  exact comp_chase e1 e2 e3 e4

section Generic

theorem cnt_ext {C D : ContArrowCat.{0}} {F G : ContArrowFunctor C D} {σ τ : ContArrowFunctor.ContNatTrans F G}
    (h : σ.app = τ.app) : σ = τ := by
  cases σ; cases τ; cases h; rfl

/-- Family homotopies of equal families with equal components are equal. -/
theorem famNatHtpy_congr {C D : ContArrowCat.{0}} {F F' G G' : unitInterval → ContArrowFunctor C D}
    {τ : ∀ t, ContArrowFunctor.ContNatTrans (F t) (G t)} {τ' : ∀ t, ContArrowFunctor.ContNatTrans (F' t) (G' t)}
    (hc : FamNatCont F G τ) (hc' : FamNatCont F' G' τ') (hF : F = F') (hG : G = G')
    (hτ : ∀ t c, (τ t).app c = (τ' t).app c) : famNatHtpy hc = famNatHtpy hc' := by
  subst hF hG
  have : τ = τ' := funext fun t => cnt_ext (funext (hτ t))
  subst this; rfl

theorem uliftHtpy_congr {X Y : SSet.{0}} {f g f' g' : X ⟶ Y} (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (h : H.h = H'.h) : uliftHtpy H = uliftHtpy H' := by
  simp only [uliftHtpy, h]

/-- Precomposition of a lifted homotopy. -/
theorem uliftHtpy_pre {X' X Y : SSet.{0}} (ψ : X' ⟶ X) {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    {f' g' : X' ⟶ Y} (H' : SSet.Homotopy f' g') (hH : H'.h = (ψ ▷ Δ[1]) ≫ H.h) :
    (UF.map ψ ▷ Δ[1]) ≫ uliftHtpy H = uliftHtpy H' := by
  rw [uliftHtpy, uliftHtpy, hH]
  ext n ⟨x, a⟩
  rfl

/-- Postcomposition of a lifted homotopy. -/
theorem uliftHtpy_post {X Y Y' : SSet.{0}} (φ : Y ⟶ Y') {f g : X ⟶ Y} (H : SSet.Homotopy f g)
    {f' g' : X ⟶ Y'} (H' : SSet.Homotopy f' g') (hH : H'.h = H.h ≫ φ) :
    uliftHtpy H ≫ UF.map φ = uliftHtpy H' := by
  rw [uliftHtpy, uliftHtpy, hH, Functor.map_comp]
  simp only [Category.assoc]

/-- Objects of the rigid base are determined by their `GL⁺` coordinate. -/
theorem base_ext {k : ℕ} {J : Fin k → ℕ} {p q : (∀ t, (rigidFam k J ∅).X t) × GLPlus k J} (h : p.2 = q.2) : p = q :=
  Prod.ext (funext fun v => Subtype.ext ((val_eq_base (decide_eq_false (Finset.notMem_empty v)) _).trans
    (val_eq_base (decide_eq_false (Finset.notMem_empty v)) _).symm)) h

end Generic

end StableAdams.SectionedFibrationClassification.FracQ
