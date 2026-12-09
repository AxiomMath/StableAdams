module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.SectionMap
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.OfSectionMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.GammaNaturality
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidLiftNormalized
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.TopologicalSection.RigidLiftMayMap
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

attribute [local irreducible] StableAdams.SectionedFibrationClassification.ContArrowCat.internalNerve TopCat.toSSet

/-!
# The section maps of the `GL` bridge commute with the rigid lifts

* `ptLift_toPtMap`: the pointed lift of the algebraic pointed map of `d` is `d` (`toPtMap`, `ptLift`);
* `frCastF_obMap_val`, …, `frCast2_morMap_val`: the transports do not change underlying May objects and arrows;
* **`fwd_lift_cast`**, `fwd_lift_cast_nerve`: the `mayRigS` lift (forward reindexing along `d`, grade
  `toNG I`), followed by the transports into the `glPsi` sections, equals the transports followed by the forward
  reindexing along `ptLift (toPtMap d)` of `psiSec_fdS` and its transports (by values, `kfext`);
* `psiSec_cast`: transport of `psiSec` along equalities of grading and support;
* **`glPsi_lift`**: `X.lift d I U ≫ glPsi = glPsi ≫ Sing N(fdJ) ≫ cast` (`psiSec_fdS`, `vecI_push`,
  `nz_imageRS`);
* **`glSec_lift`**: the `hlift` hypothesis of `rigSHomOfSec` for the `GL` bridge (`glMayToTop_lift`,
  `glDiskRigidSections_lift_eq`, collapse compatibility `collπ_collapseMap`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.SectionedFibrationClassification.InversePair
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset
  StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
  StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

/-- The pointed lift of the algebraic pointed map of `d` is `d`. -/
theorem ptLift_toPtMap {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) :
    ptLift (toPtMap d) = d.toFun := by
  funext x
  refine Fin.cases ?_ (fun t => ?_) x
  · rw [ptLift_zero]; exact d.map_zero.symm
  · rw [ptLift_succ]
    unfold toPtMap
    split_ifs with h
    · exact h.symm
    · exact Fin.succ_pred _ h

section Vals

variable {Q : GradedTPC.{0}} (hC : Q.ConstantSymmetry) (hpt : PointedLabels Q) {n : ℕ}

theorem frCastF_obMap_val {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (a : (fwdRigidK (toFixedSmash hC hpt) G S).Ob) : ((frCastF hC hpt e S).obMap a).1.1 = a.1.1 := by
  subst e; rfl

theorem frCastF_morMap_val {G G' : NatGrade (Fin (n + 1)) 0} (e : G = G') (S : RigidSubset (Fin (n + 1)) 0)
    (f : (fwdRigidK (toFixedSmash hC hpt) G S).Mor) : ((frCastF hC hpt e S).morMap f).1.1 = f.1.1 := by
  subst e; rfl

theorem frCast2_obMap_val {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S')
    (a : (FR hC hpt J S).Ob) : ((frCast2 hC hpt hJ hS).obMap a).1.1 = a.1.1 := by
  subst hJ hS; rfl

theorem frCast2_morMap_val {J J' : JJ n → ℕ} {S S' : RigidSubset (Fin (n + 1)) 0} (hJ : J = J') (hS : S = S')
    (f : (FR hC hpt J S).Mor) : ((frCast2 hC hpt hJ hS).morMap f).1.1 = f.1.1 := by
  subst hJ hS; rfl

end Vals

section FwdLift

variable {Q : GradedTPC.{0}} (hC : Q.ConstantSymmetry) (hpt : PointedLabels Q) {m n : ℕ}
  (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m)

/-- **The `mayRigS` lift against the lift of `psiSec_fdS`, through the transports** (as functors). -/
theorem fwd_lift_cast :
    compK (reindexFwdK (toFixedSmash hC hpt) (toNG I) d.toFun 0 U)
      (compK (frCastF hC hpt (toNG_eq_extGrade (MonoidGamma.push d I)) (imageRS d I U))
        (frCast2 hC hpt (rfl : gradeOf (vecI (MonoidGamma.push d I)) = _) (up_nz (imageRS d I U)).symm)) =
    compK (frCastF hC hpt (toNG_eq_extGrade I) U)
      (compK (frCast2 hC hpt (rfl : gradeOf (vecI I) = _) (up_nz U).symm)
        (compK (reindexFwdK (toFixedSmash hC hpt) (extGrade (gradeOf (vecI I))) (ptLift (toPtMap d)) 0 (up (nz U.carrier)))
          (compK (frCastF hC hpt (extGrade_pushRank (ptLift (toPtMap d)) (gradeOf (vecI I))).symm
              (imageR (ptLift (toPtMap d)) (gradeOf (vecI I)) (up (nz U.carrier))))
            (compK (frCast2 hC hpt (gradeOf_imgGrading (vecI I) (toPtMap d)).symm
                (up_dI (vecI I) (toPtMap d) (nz U.carrier)).symm)
              (frCast2 hC hpt (congrArg gradeOf (vecI_push d I)) (congrArg up (nz_imageRS d I U))))))) := by
  refine kfext (fun a => Subtype.ext (Subtype.ext ?_)) (fun f => Subtype.ext (Subtype.ext ?_))
  · refine (frCast2_obMap_val hC hpt _ _ _).trans ((frCastF_obMap_val hC hpt _ _ _).trans ?_)
    refine Eq.trans ?_ ((frCast2_obMap_val hC hpt _ _ _).trans ((frCast2_obMap_val hC hpt _ _ _).trans
      (frCastF_obMap_val hC hpt _ _ _))).symm
    change MayObj.reindexObj d.toFun 0 a.1.1 = MayObj.reindexObj (ptLift (toPtMap d)) 0 _
    rw [frCast2_obMap_val, frCastF_obMap_val, ptLift_toPtMap]
  · refine (frCast2_morMap_val hC hpt _ _ _).trans ((frCastF_morMap_val hC hpt _ _ _).trans ?_)
    refine Eq.trans ?_ ((frCast2_morMap_val hC hpt _ _ _).trans ((frCast2_morMap_val hC hpt _ _ _).trans
      (frCastF_morMap_val hC hpt _ _ _))).symm
    change MayArr.reindex d.toFun 0 f.1.1 = MayArr.reindex (ptLift (toPtMap d)) 0 _
    rw [frCast2_morMap_val, frCastF_morMap_val, ptLift_toPtMap]

/-- **The same on internal nerves.** -/
theorem fwd_lift_cast_nerve :
    (reindexFwdK (toFixedSmash hC hpt) (toNG I) d.toFun 0 U).nerveMap ≫
        (frCastF hC hpt (toNG_eq_extGrade (MonoidGamma.push d I)) (imageRS d I U)).nerveMap ≫
          (frCast2 hC hpt (rfl : gradeOf (vecI (MonoidGamma.push d I)) = _) (up_nz (imageRS d I U)).symm).nerveMap =
      (frCastF hC hpt (toNG_eq_extGrade I) U).nerveMap ≫
        (frCast2 hC hpt (rfl : gradeOf (vecI I) = _) (up_nz U).symm).nerveMap ≫
          (reindexFwdK (toFixedSmash hC hpt) (extGrade (gradeOf (vecI I))) (ptLift (toPtMap d)) 0
            (up (nz U.carrier))).nerveMap ≫
            (frCastF hC hpt (extGrade_pushRank (ptLift (toPtMap d)) (gradeOf (vecI I))).symm
              (imageR (ptLift (toPtMap d)) (gradeOf (vecI I)) (up (nz U.carrier)))).nerveMap ≫
              (frCast2 hC hpt (gradeOf_imgGrading (vecI I) (toPtMap d)).symm
                (up_dI (vecI I) (toPtMap d) (nz U.carrier)).symm).nerveMap ≫
                (frCast2 hC hpt (congrArg gradeOf (vecI_push d I)) (congrArg up (nz_imageRS d I U))).nerveMap :=
  congrArg KBar.KArrowFunctor.nerveMap (fwd_lift_cast hC hpt d I U)

end FwdLift

section Generic

variable {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟)

theorem map_comp3 {X₀ X₁ X₂ X₃ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) :
    F.map (a ≫ b ≫ c) = F.map a ≫ F.map b ≫ F.map c := by simp

theorem map_comp6 {X₀ X₁ X₂ X₃ X₄ X₅ X₆ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (e : X₃ ⟶ X₄)
    (f : X₄ ⟶ X₅) (g : X₅ ⟶ X₆) :
    F.map (a ≫ b ≫ c ≫ e ≫ f ≫ g) = F.map a ≫ F.map b ≫ F.map c ≫ F.map e ≫ F.map f ≫ F.map g := by simp

theorem assoc3' {X₀ X₁ X₂ X₃ X₄ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (x : X₃ ⟶ X₄) :
    a ≫ b ≫ c ≫ x = (a ≫ b ≫ c) ≫ x := by simp

private theorem comp4_congr {X₀ X₁ X₂ X₃ X₄ X₅ : 𝒞} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (e : X₃ ⟶ X₄)
    (x : X₄ ⟶ X₅) {r : X₀ ⟶ X₄} (h : a ≫ b ≫ c ≫ e = r) : a ≫ b ≫ c ≫ e ≫ x = r ≫ x := by
  subst h; simp

end Generic

/-- Transport of `psiSec` along equalities of grading and support. -/
theorem psiSec_cast {n : ℕ} {J J' : Fin n → ℕ} (hJ : J = J') {R R' : Finset (Fin n)} (hR : R = R')
    (E : diag.obj (StableAdams.SimplicialSpaceRealization.singBis (realActS dglBlock dglGroupConds J (fun _ _ => realizedDGL_vui _)
        realizedDGL_pointedLabels (up R) (whY_realizedDGL n _) (whM_realizedDGL n _)).actionCat.internalNerve) =
      diag.obj (StableAdams.SimplicialSpaceRealization.singBis (realActS dglBlock dglGroupConds J' (fun _ _ => realizedDGL_vui _)
        realizedDGL_pointedLabels (up R') (whY_realizedDGL n _) (whM_realizedDGL n _)).actionCat.internalNerve)) :
    psiSec dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels J (fun _ _ => realizedDGL_vui _)
        (up R) (whY_realizedDGL n _) (whM_realizedDGL n _) ≫ eqToHom E =
      sdiag.map (frCast2 realizedDGL_constSym realizedDGL_pointedLabels (congrArg gradeOf hJ)
          (congrArg up hR)).nerveMap ≫
        psiSec dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels J' (fun _ _ => realizedDGL_vui _)
          (up R') (whY_realizedDGL n _) (whM_realizedDGL n _) := by
  subst hJ hR
  exact (Category.comp_id _).trans (Eq.trans (Category.id_comp _).symm (congrArg (· ≫ _) (sdiag.map_id _).symm))

/-- **The May side of the `GL` bridge commutes with the rigid lifts.** -/
theorem glPsi_lift {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m) :
    (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.lift d I U ≫
        glPsi n (MonoidGamma.push d I) (imageRS d I U) =
      glPsi m I U ≫ diag.map (StableAdams.SimplicialSpaceRealization.singMap (fdJ (vecI I) (toPtMap d) (nz U.carrier)).nerveMap) ≫
        eqToHom (by rw [vecI_push d I, nz_imageRS d I U]) := by
  have h0 : ∀ x : realizedDGL.X 0, x = realizedDGL.pt 0 := fun x =>
    @Subsingleton.elim _ realizedDGL.subsingleton_X_zero x _
  let RE := (reindexFwdK (toFixedSmash realizedDGL_constSym realizedDGL_pointedLabels) (toNG I) d.toFun 0 U).nerveMap
  let cF' := (frCastF realizedDGL_constSym realizedDGL_pointedLabels (toNG_eq_extGrade (MonoidGamma.push d I))
    (imageRS d I U)).nerveMap
  let c2' := (frCast2 realizedDGL_constSym realizedDGL_pointedLabels (rfl : gradeOf (vecI (MonoidGamma.push d I)) = _)
    (up_nz (imageRS d I U)).symm).nerveMap
  let cF := (frCastF realizedDGL_constSym realizedDGL_pointedLabels (toNG_eq_extGrade I) U).nerveMap
  let c2 := (frCast2 realizedDGL_constSym realizedDGL_pointedLabels (rfl : gradeOf (vecI I) = _) (up_nz U).symm).nerveMap
  let RE2 := (reindexFwdK (toFixedSmash realizedDGL_constSym realizedDGL_pointedLabels) (extGrade (gradeOf (vecI I)))
    (ptLift (toPtMap d)) 0 (up (nz U.carrier))).nerveMap
  let cF'' := (frCastF realizedDGL_constSym realizedDGL_pointedLabels
    (extGrade_pushRank (ptLift (toPtMap d)) (gradeOf (vecI I))).symm
    (imageR (ptLift (toPtMap d)) (gradeOf (vecI I)) (up (nz U.carrier)))).nerveMap
  let c2'' := (frCast2 realizedDGL_constSym realizedDGL_pointedLabels (gradeOf_imgGrading (vecI I) (toPtMap d)).symm
    (up_dI (vecI I) (toPtMap d) (nz U.carrier)).symm).nerveMap
  let cx := (frCast2 realizedDGL_constSym realizedDGL_pointedLabels (congrArg gradeOf (vecI_push d I))
    (congrArg up (nz_imageRS d I U))).nerveMap
  have N0 : sdiag.map (RE ≫ cF' ≫ c2') = sdiag.map (cF ≫ c2 ≫ RE2 ≫ cF'' ≫ c2'' ≫ cx) :=
    congrArg sdiag.map (fwd_lift_cast_nerve realizedDGL_constSym realizedDGL_pointedLabels d I U)
  have N : sdiag.map RE ≫ sdiag.map cF' ≫ sdiag.map c2' =
      sdiag.map cF ≫ sdiag.map c2 ≫ sdiag.map RE2 ≫ sdiag.map cF'' ≫ sdiag.map c2'' ≫ sdiag.map cx :=
    (map_comp3 sdiag RE cF' c2').symm.trans (N0.trans (map_comp6 sdiag cF c2 RE2 cF'' c2'' cx))
  let ψ := psiSec dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels (vecI I)
    (fun _ _ => realizedDGL_vui _) (up (nz U.carrier)) (whY_realizedDGL m _) (whM_realizedDGL m _)
  let ψ' := psiSec dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels (vecI (MonoidGamma.push d I))
    (fun _ _ => realizedDGL_vui _) (up (nz (imageRS d I U).carrier)) (whY_realizedDGL n _) (whM_realizedDGL n _)
  let ψ'' := psiSec dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels
    (imgGrading (vecI I) (toPtMap d)) (fun _ _ => realizedDGL_vui _) (up (dI (vecI I) (toPtMap d) (nz U.carrier)))
    (whY_realizedDGL n _) (whM_realizedDGL n _)
  let D := (fdJ (vecI I) (toPtMap d) (nz U.carrier)).singNerveMap
  have P : sdiag.map RE2 ≫ sdiag.map cF'' ≫ sdiag.map c2'' ≫ ψ'' = ψ ≫ D :=
    psiSec_fdS dglBlock dglGroupConds realizedDGL_constSym realizedDGL_pointedLabels (vecI I) (toPtMap d)
      (fun _ _ => realizedDGL_vui _) (fun _ _ => realizedDGL_vui _) (whY_realizedDGL m _) (whM_realizedDGL m _)
      (whY_realizedDGL n _) (whM_realizedDGL n _) h0 (nz U.carrier)
  have E : diag.obj (StableAdams.SimplicialSpaceRealization.singBis (realActS dglBlock dglGroupConds (imgGrading (vecI I) (toPtMap d))
        (fun _ _ => realizedDGL_vui _) realizedDGL_pointedLabels (up (dI (vecI I) (toPtMap d) (nz U.carrier)))
        (whY_realizedDGL n _) (whM_realizedDGL n _)).actionCat.internalNerve) =
      diag.obj (StableAdams.SimplicialSpaceRealization.singBis (glNerve n (MonoidGamma.push d I) (imageRS d I U))) := by
    rw [vecI_push d I, nz_imageRS d I U]
  have C : ψ'' ≫ eqToHom E = sdiag.map cx ≫ ψ' := psiSec_cast (vecI_push d I) (nz_imageRS d I U) E
  show sdiag.map RE ≫ sdiag.map cF' ≫ sdiag.map c2' ≫ ψ' = (sdiag.map cF ≫ sdiag.map c2 ≫ ψ) ≫ D ≫ eqToHom E
  have h1 : sdiag.map RE ≫ sdiag.map cF' ≫ sdiag.map c2' ≫ ψ' =
      sdiag.map cF ≫ sdiag.map c2 ≫ sdiag.map RE2 ≫ sdiag.map cF'' ≫ sdiag.map c2'' ≫ sdiag.map cx ≫ ψ' :=
    (reassoc_of% N) ψ'
  have h2 : sdiag.map RE2 ≫ sdiag.map cF'' ≫ sdiag.map c2'' ≫ sdiag.map cx ≫ ψ' = ψ ≫ D ≫ eqToHom E :=
    (congrArg (fun z => sdiag.map RE2 ≫ sdiag.map cF'' ≫ sdiag.map c2'' ≫ z) C.symm).trans
      ((comp4_congr (sdiag.map RE2) (sdiag.map cF'') (sdiag.map c2'') ψ'' (eqToHom E) P).trans
        (Category.assoc ψ D (eqToHom E)))
  exact h1.trans ((congrArg (fun z => sdiag.map cF ≫ sdiag.map c2 ≫ z) h2).trans
    (assoc3' (sdiag.map cF) (sdiag.map c2) ψ (D ≫ eqToHom E)))

/-- The collapse projections commute with collapse maps. -/
theorem collπ_collapseMap {c c' : Prop} (h : c → c') {X Y : SSet.{1}} (f : X ⟶ Y) :
    f ≫ collπ c' Y = collπ c X ≫ collapseMap h f := rfl

variable (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))

/-- **The `GL` bridge section maps commute with the rigid lifts** (`hlift` of `rigSHomOfSec`). -/
theorem glSec_lift {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) (U : RS m) :
    (rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels)).X.lift d I U ≫
        glSec eT n (MonoidGamma.push d I) (imageRS d I U) =
      glSec eT m I U ≫ (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.lift d I U := by
  have k : (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels).X.lift d I U ≫
      glPsi n (MonoidGamma.push d I) (imageRS d I U) ≫ glMayToTop n (MonoidGamma.push d I) (imageRS d I U) =
      (glPsi m I U ≫ glMayToTop m I U) ≫
        liftP lftC Wtop (lft_hR fixedDGL goodFactors_DGL) (basepointFixed_DGL specC) d I U :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ glMayToTop n (MonoidGamma.push d I) (imageRS d I U))
      (glPsi_lift d I U)).trans ((Category.assoc _ _ _).trans ((congrArg (glPsi m I U ≫ ·)
        ((Category.assoc _ _ _).trans (glMayToTop_lift d I U).symm)).trans (Category.assoc _ _ _).symm)))
  rw [glDiskRigidSections_lift_eq]
  show SSet.uliftFunctor.{1, 0}.map _ ≫ SSet.uliftFunctor.{1, 0}.map _ ≫ collπ _ _ = _
  rw [← Category.assoc, ← Functor.map_comp, k, Functor.map_comp, Category.assoc]
  exact (congrArg (SSet.uliftFunctor.{1, 0}.map (glPsi m I U ≫ glMayToTop m I U) ≫ ·)
    (collπ_collapseMap _ _)).trans (Category.assoc _ _ _).symm

/-- **The `GL` bridge**: the actual morphism of Γ-spaces with rigid sections from the universe lift of the realized May
model of `(𝒟, GL)` to the topological row `glDiskRigidSections (singularAnalyticRealization 𝟭) eT`, with section maps `glSec` (`rigSHomOfSec`). -/
def betaGL : rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels) ⟶ glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT :=
  rigSHomOfSec (rigULF.obj (mayRigSObj realizedDGL_constSym realizedDGL_pointedLabels)).X
    (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X (glSec eT) (fun _ I _ _ g => glSec_natural I eT g)
    (fun d I U => glSec_lift eT d I U)

theorem betaGL_φ (n : ℕ) (I : Vec n) (S : RS n) :
    (show RigSHom _ _ from betaGL eT).φ n I S = glSec eT n I S := rfl

end StableAdams.ArithmeticFractureSquare.Coherent
