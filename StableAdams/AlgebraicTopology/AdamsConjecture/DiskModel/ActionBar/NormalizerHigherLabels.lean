module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLHigherLabels
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.ActionBarSquare
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The E-side comparison into `rigidN` and the strict `τ̃` square against `rigidMap`

* `mjHom_tau_snd`: on higher labels realized label map of `τ̃` is `Units.map (fGHom τ̃)` (`compHomeo_map`);
* `castMN`, `castMN_val`, **`labPlusE`** (continuous): the higher labels `N_I^+(ℂ)^{an} → N_I^+` through `nG`;
  `labPlusD_tau`, `labPlusD_map`: `labPlusD ∘ Units.map τ̃ = plusIncl ∘ labPlusE`;
* `obEH`, `labEH`, `obEH_gAct`, `obEHR`, `obEHR_act`, **`cmpEHFun I S`**: the functor from the action category of the
  actual `enNerve n I S` to `rigidN n (Iv I) (Sv S)` (objects through `h_E = h_D ∘ τ̃`, labels `nG`,
  `labPlusE`);
* `rigidNGLFun`, `rigidMap_eq`: `rigidMap` is the singular nerve map of the inclusion functor;
* **`obDHR_oIRealS`**, **`tau_cmpH_square`**, **`tau_rigidMap_square`**: the literal `τ̃` square
  `(tauFun).singNerveMap ≫ (cmpDHFun).singNerveMap = (cmpEHFun).singNerveMap ≫ rigidMap n (Iv I) (Sv S)`.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- On higher labels the realized label map of `τ̃` is `Units.map (fGHom τ̃)` (`compHomeo_map`). -/
theorem mjHom_tau_snd (m : MPE I) (T : HigherSubsets n) :
    (show ∀ T : HigherSubsets n, UnitsV (PD.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from
      (show _ × _ from mjHom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := vecI I) m).2) T =
      Units.map (fGHom (sphereTauHom SpecC) _ : PEN.GP _ →* PDGL.GP _)
        ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from
          (show _ × _ from m).2) T) := by
  obtain ⟨g, rfl⟩ := (ptLabHomeo enBlock enGroupConds (vecI I)).surjective m
  rw [mjHom_ptLab, ptLabHomeo_apply, ptLabHomeo_apply, kiPt_kiHomPt]
  exact Zigzag.compHomeo_map (sphereTauHom SpecC) enGroupConds dglGroupConds _ T

/-- Transport of the monomial group along an equality of ranks. -/
def castMN {a b : ℕ} (h : a = b) : monomial (Fin a) ≃* monomial (Fin b) := by
  subst h; exact MulEquiv.refl _

theorem continuous_castMN {a b : ℕ} (h : a = b) : Continuous (castMN h) := by
  subst h; exact continuous_id

lemma castMN_val {a b : ℕ} (h : a = b) (x : monomial (Fin a)) :
    ((castMN h x : monomial (Fin b)) : MatrixUnits b) = castMU h (x : MatrixUnits a) := by
  subst h; rfl

lemma gradeSum_symm_eqE (T : HIdx n) :
    gradeSum (extGrade (gradeOf (vecI I))) (higherEquiv.symm T).1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) T :=
  gradeSum_symm_eq I T

/-- **The E-side higher labels** `N_I^+(ℂ)^{an} → N_I^+`, `h ↦ (nG (h_{up T}))_T`. -/
def labPlusE : GPlus PE.G (extGrade (gradeOf (vecI I))) →* NPlus n (Iv I) where
  toFun h T := castMN (gradeSum_symm_eqE I T)
    (nG _ (unitsVValHom _ ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1))
      from h) (higherEquiv.symm T))))
  map_one' := funext fun _ =>
    (congrArg (castMN _) ((congrArg (nG _) (map_one (unitsVValHom _))).trans (map_one (nG _)))).trans
      (map_one (castMN _))
  map_mul' _ _ := funext fun _ =>
    (congrArg (castMN _) ((congrArg (nG _) (map_mul (unitsVValHom _) _ _)).trans (map_mul (nG _) _ _))).trans
      (map_mul (castMN _) _ _)

theorem continuous_labPlusE : Continuous (labPlusE I) :=
  continuous_pi fun T => (continuous_castMN _).comp ((continuous_nG _).comp
    ((continuous_val_unitsV (M := PE.G (gradeSum (extGrade (gradeOf (vecI I))) (higherEquiv.symm T).1))).comp
      (continuous_kpi_apply (higherEquiv.symm T))))

/-- **The higher-label `τ̃` square**: `labPlusD ∘ (Units.map τ̃) = (N ⊂ GL) ∘ labPlusE`. -/
theorem labPlusD_tau (m : MPE I) :
    labPlusD I (show _ × _ from mjHom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds
      (I := vecI I) m).2 = plusIncl n (Iv I) (labPlusE I (show _ × _ from m).2) := by
  funext T
  exact (congrArg (fun u => castMU (gradeSum_symm_eq I T) (glG _ (unitsVValHom _ u)))
    (mjHom_tau_snd I m (higherEquiv.symm T))).trans (castMN_val (gradeSum_symm_eqE I T)
      (nG _ (unitsVValHom _ ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1))
        from (show _ × _ from m).2) (higherEquiv.symm T))))).symm

/-- Generic form of the higher square: `labPlusD ∘ (Units.map τ̃)^T = (N ⊂ GL) ∘ labPlusE`. -/
theorem labPlusD_map (h : GPlus PE.G (extGrade (gradeOf (vecI I)))) :
    labPlusD I (show GPlus PD.G (extGrade (gradeOf (vecI I))) from fun T =>
      Units.map (fGHom (sphereTauHom SpecC) _ : PEN.GP _ →* PDGL.GP _)
        ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1)) from h) T)) =
      plusIncl n (Iv I) (labPlusE I h) := by
  funext T
  exact (castMN_val (gradeSum_symm_eqE I T)
      (nG _ (unitsVValHom _ ((show ∀ T : HigherSubsets n, UnitsV (PE.G (gradeSum (extGrade (gradeOf (vecI I))) T.1))
        from h) (higherEquiv.symm T))))).symm

/-- **The E-side objects with higher coordinates** into `rigidN`. -/
def obEH (y : YSE I S) : (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × NPlus n (Iv I) :=
  (obE I S y, labPlusE I (show _ × _ from (show {y // RigidY PE n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).1).2)

/-- **The E-side labels with higher coordinates.** -/
def labEH : MPE I →* (∀ t, (rigidFam n (Iv I) (Sv S)).H t) × NPlus n (Iv I) :=
  (labE I S).prod ((labPlusE I).comp ⟨⟨fun m => (show _ × _ from m).2, rfl⟩, fun _ _ => rfl⟩)

theorem continuous_obEH : Continuous (obEH I S) := by
  unfold obEH
  exact (continuous_obE I S).prodMk ((continuous_labPlusE I).comp
    (continuous_kprod_snd.comp (continuous_subtype_val.comp continuous_kspace_val)))

theorem continuous_labEH : Continuous (labEH I S) :=
  (continuous_labE I S).prodMk ((continuous_labPlusE I).comp continuous_kprod_snd)

theorem obEH_gAct (y : YSE I S) (m : MPE I) :
    obEH I S (gAct PE n (gradeOf (vecI I)) (up (nz S.carrier))
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedEN_pointedLabels y m) =
      (rigidN n (Iv I) (Sv S)).act (obEH I S y) (labEH I S m) :=
  Prod.ext (funext fun _ => Subtype.ext (sphE_actR _ _ _)) (map_mul (labPlusE I) _ _)

/-- The E-side objects with higher coordinates on the realized rigid locus. -/
def obEHR (y : OIQS enBlock enGroupConds (vecI I) (up (nz S.carrier))) :
    (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × NPlus n (Iv I) :=
  obEH I S (fibSHomeo enBlock enGroupConds (vecI I) (up (nz S.carrier)) y)

theorem obEHR_act (y : OIQS enBlock enGroupConds (vecI I) (up (nz S.carrier))) (m : MPE I) :
    obEHR I S ((actER I S).act y m) = (rigidN n (Iv I) (Sv S)).act (obEHR I S y) (labEH I S m) := by
  have h := fib_actS enBlock enGroupConds (vecI I)
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedEN_pointedLabels (up (nz S.carrier)) y m
  exact (congrArg (obEH I S) h).trans (obEH_gAct I S _ m)

/-- **The E-side comparison functor with higher labels**, out of the action category of the actual `enNerve`. -/
def cmpEHFun : ContArrowFunctor (actER I S).actionCat (rigidN n (Iv I) (Sv S)).actionCat :=
  actHomFunctorM (actER I S) (rigidN n (Iv I) (Sv S)) (obEHR I S)
    ((continuous_obEH I S).comp (fibSHomeo enBlock enGroupConds (vecI I) (up (nz S.carrier))).continuous)
    (labEH I S) (continuous_labEH I S) (obEHR_act I S)

/-- inclusion functor `E_I^S(N) ⟶ E_I^S(GL)` (whose singular nerve map is `rigidMap`). -/
abbrev rigidNGLFun : ContArrowFunctor (rigidN n (Iv I) (Sv S)).actionCat (rigidGL n (Iv I) (Sv S)).actionCat :=
  actHomFunctor (rigidN n (Iv I) (Sv S)) (rigidGL n (Iv I) (Sv S)) (Prod.map id (plusIncl n (Iv I)))
    (continuous_id.prodMap (continuous_plusIncl n (Iv I)))
    ((rigidFam n (Iv I) (Sv S)).piHom.prodMap (plusIncl n (Iv I)))
    ((rigidFam n (Iv I) (Sv S)).continuous_piHom.prodMap (continuous_plusIncl n (Iv I))) (rigid_equiv n (Iv I) (Sv S))

theorem rigidMap_eq : rigidMap n (Iv I) (Sv S) = (rigidNGLFun I S).singNerveMap := rfl

/-- **The object square with higher coordinates**: `obDHR ∘ oIRealS τ̃ = (N ⊂ GL) ∘ obEHR`. -/
theorem obDHR_oIRealS (y : OIQS enBlock enGroupConds (vecI I) (up (nz S.carrier))) :
    obDHR I S (oIRealS (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (up (nz S.carrier)) y) =
      Prod.map id (plusIncl n (Iv I)) (obEHR I S y) := by
  refine Prod.ext (obDR_oIRealS I S y) ?_
  show labPlusD I (dglBlock.oIFiber dglGroupConds (vecI I) (Zigzag.oIReal (sphereTauHom SpecC)
    (show OIS0 enBlock enGroupConds (vecI I) (up (nz S.carrier)) from y).1)).2 = _
  rw [Zigzag.oIFiber_oIHom_all]
  exact labPlusD_map I _

/-- **The full `τ̃` square of comparison functors**: `τ̃ ≫ cmpDH = cmpEH ≫ (N ⊂ GL)` (`rigidMap` functor). -/
theorem tau_cmpH_square : (tauFun I S).comp (cmpDHFun I S) = (cmpEHFun I S).comp (rigidNGLFun I S) := by
  refine contArrowFunctor_ext (funext fun y => obDHR_oIRealS I S y) (funext fun p => ?_)
  show (show _ × _ from (obDHR I S (oIRealS (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds
      (up (nz S.carrier)) (show _ × _ from p).1),
    labDH I S (mjHom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := vecI I)
      (show _ × _ from p).2))) = (show _ × _ from (Prod.map id (plusIncl n (Iv I)) (obEHR I S (show _ × _ from p).1),
        ((rigidFam n (Iv I) (Sv S)).piHom.prodMap (plusIncl n (Iv I))) (labEH I S (show _ × _ from p).2)))
  rw [obDHR_oIRealS]
  exact congrArg _ (Prod.ext (labD_mjHom I S _) (labPlusD_tau I _))

/-- **The `τ̃` square of singular action bars against `rigidMap`.** -/
theorem tau_rigidMap_square :
    (tauFun I S).singNerveMap ≫ (cmpDHFun I S).singNerveMap = (cmpEHFun I S).singNerveMap ≫ rigidMap n (Iv I) (Sv S) := by
  rw [rigidMap_eq, ← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp, tau_cmpH_square]

end StableAdams.ArithmeticFractureSquare.DiskSphere
