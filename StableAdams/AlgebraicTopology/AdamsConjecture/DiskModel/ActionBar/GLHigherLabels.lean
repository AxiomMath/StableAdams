module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.ComparisonFunctor
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The D-side comparison into `rigidGL`, keeping the higher labels

* `erase_up`, `deg_up`, `card_down`, **`higherEquiv`**: `HigherSubsets n ≃ HIdx n` (`T ↦ down T`, `U ↦ up U`);
  **`gradeSum_eq_muI`**, `gradeSum_symm_eq`: the higher grades agree, `Σ_{t ∈ T} I_t = μ_{Iv I}(down T)`;
* `castMU` (generic), `unitsVValHom` (generic), **`labPlusD`** (continuous, `continuous_labPlusD`): the higher labels
  `G_I^+ → GL_I^+`, `h ↦ (glG (h_{up T}))_T`;
* `obDH`, `labDH`, **`obDH_gAct`**, `obDHR`, **`obDHR_act`**: objects `(x, h) ↦ ((sphD x_t)_t, labPlusD h)` and labels
  `(g, k) ↦ ((glG g_t)_t, labPlusD k)`, equivariant for `gAct` / the actual realized rigid action against
  the `rigidGL` action;
* **`cmpDHFun I S`**: the continuous internal functor from the action category of the actual `glNerve n I S` to
  `rigidGL n (Iv I) (Sv S)` (levelwise: the singleton coordinates through `sphD`, the labels through the
  group isomorphisms `glG` / `labPlusD`).

Not here: the E side with higher labels, the τ̃ square into `rigidMap`, the levelwise homotopy
equivalences / rational comparison, endpoints 1–3.
-/

open CategoryTheory Opposite StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ}

lemma erase_up (U : Finset (Fin n)) : (up U).carrier.erase 0 = U.map (Fin.succEmb n) := by
  show (insert 0 (U.map (Fin.succEmb n))).erase 0 = _
  rw [Finset.erase_insert]
  simp [Fin.succ_ne_zero]

lemma deg_up (U : Finset (Fin n)) : (up U).deg = U.card := by
  rw [deg, erase_up, Finset.card_map]

lemma card_down (T : RigidSubset (Fin (n + 1)) 0) : (down T).card = T.deg := by
  conv_rhs => rw [← up_down T]
  rw [deg_up]

/-- **The higher index sets**: pointed subsets of `{0, …, n}` with `≥ 2` nonzero elements ↔ subsets of `Fin n` with
`≥ 2` elements (`T ↦ down T`, `U ↦ up U`). -/
def higherEquiv : HigherSubsets n ≃ HIdx n where
  toFun T := ⟨down T.1, (card_down T.1).symm ▸ T.2⟩
  invFun U := ⟨up U.1, (deg_up U.1).symm ▸ U.2⟩
  left_inv T := Subtype.ext (up_down T.1)
  right_inv U := Subtype.ext (down_up U.1)

/-- **The higher grades agree**: `μ_I(T) = Σ_{t ∈ T} I_t` in both conventions. -/
theorem gradeSum_eq_muI (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (T : HigherSubsets n) :
    gradeSum (extGrade (gradeOf (vecI I))) T.1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) (higherEquiv T) := by
  show ∑ t ∈ T.1.carrier, extGrade (gradeOf (vecI I)) t = ∑ t ∈ down T.1, Iv I t
  conv_lhs => rw [← up_down T.1]
  show ∑ t ∈ insert 0 ((down T.1).map (Fin.succEmb n)), extGrade (gradeOf (vecI I)) t = _
  rw [Finset.sum_insert (by simp [Fin.succ_ne_zero]), Finset.sum_map]
  have h0 : extGrade (gradeOf (vecI I)) 0 = 0 := by simp [extGrade]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun t _ => ?_
  show extGrade (gradeOf (vecI I)) t.succ = _
  rw [show t.succ = ((⟨t.succ, Fin.succ_ne_zero t⟩ : {t : Fin (n + 1) // t ≠ 0}) : Fin (n + 1)) from rfl, extGrade_coe]
  rfl

/-- Transport of `GL` along an equality of ranks. -/
def castMU {a b : ℕ} (h : a = b) : MatrixUnits a ≃* MatrixUnits b := by
  subst h; exact MulEquiv.refl _

theorem continuous_castMU {a b : ℕ} (h : a = b) : Continuous (castMU h) := by
  subst h; exact continuous_id

lemma gradeSum_symm_eq (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (T : HIdx n) :
    gradeSum (extGrade (gradeOf (vecI I))) (higherEquiv.symm T).1 = StableAdams.ConnectiveComplexKTheory.muI (Iv I) T := by
  rw [gradeSum_eq_muI, Equiv.apply_symm_apply]

/-- `UnitsV.val` as a monoid hom (generic). -/
def unitsVValHom (M : Type) [Monoid M] [TopologicalSpace M] : UnitsV M →* M where
  toFun := UnitsV.val M
  map_one' := rfl
  map_mul' _ _ := rfl

/-- **The higher labels** `G_I^+ → GL_I^+`, `h ↦ (glG (h_{up T}))_T` (reindexed by `higherEquiv`, ranks matched by
`gradeSum_eq_muI`). -/
def labPlusD (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) :
    GPlus PD.G (extGrade (gradeOf (vecI I))) →* GLPlus n (Iv I) where
  toFun h T := castMU (gradeSum_symm_eq I T)
    (glG _ (unitsVValHom _ ((show ∀ T : HigherSubsets n, UnitsV (PD.G (gradeSum (extGrade (gradeOf (vecI I))) T.1))
      from h) (higherEquiv.symm T))))
  map_one' := funext fun _ =>
    (congrArg (castMU _) ((congrArg (glG _) (map_one (unitsVValHom _))).trans (map_one (glG _)))).trans
      (map_one (castMU _))
  map_mul' _ _ := funext fun _ =>
    (congrArg (castMU _) ((congrArg (glG _) (map_mul (unitsVValHom _) _ _)).trans (map_mul (glG _) _ _))).trans
      (map_mul (castMU _) _ _)

theorem continuous_labPlusD (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) : Continuous (labPlusD I) :=
  continuous_pi fun T => (continuous_castMU _).comp ((continuous_glG _).comp
    ((continuous_val_unitsV (M := PD.G (gradeSum (extGrade (gradeOf (vecI I))) (higherEquiv.symm T).1))).comp
      (continuous_kpi_apply (higherEquiv.symm T))))

variable (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- **The D-side objects with higher coordinates**: `(x, h) ↦ ((sphD x_t)_t, labPlusD h)` into `rigidGL`. -/
def obDH (y : YSD I S) : (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × GLPlus n (Iv I) :=
  (obD I S y, labPlusD I (show _ × _ from (show {y // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).1).2)

/-- **The D-side labels with higher coordinates** `(g, k) ↦ ((glG g_t)_t, labPlusD k)`. -/
def labDH : MPD I →* (∀ t, (rigidFam n (Iv I) (Sv S)).G t) × GLPlus n (Iv I) :=
  (labD I S).prod ((labPlusD I).comp ⟨⟨fun m => (show _ × _ from m).2, rfl⟩, fun _ _ => rfl⟩)

theorem continuous_obDH : Continuous (obDH I S) := by
  unfold obDH
  exact (continuous_obD I S).prodMk ((continuous_labPlusD I).comp
    (continuous_kprod_snd.comp (continuous_subtype_val.comp continuous_kspace_val)))

theorem continuous_labDH : Continuous (labDH I S) :=
  (continuous_labD I S).prodMk ((continuous_labPlusD I).comp continuous_kprod_snd)

/-- **Equivariance with higher coordinates**, against the `rigidGL` action. -/
theorem obDH_gAct (y : YSD I S) (m : MPD I) :
    obDH I S (gAct PD n (gradeOf (vecI I)) (up (nz S.carrier))
      StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels y m) =
      (rigidGL n (Iv I) (Sv S)).act (obDH I S y) (labDH I S m) :=
  Prod.ext (funext fun t => Subtype.ext (obD_gAct I S y m t)) (map_mul (labPlusD I) _ _)

/-- The D-side objects with higher coordinates on the realized rigid locus. -/
def obDHR (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) :
    (∀ t, (rigidFam n (Iv I) (Sv S)).X t) × GLPlus n (Iv I) :=
  obDH I S (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) y)

theorem obDHR_act (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) (m : MPD I) :
    obDHR I S ((actDR I S).act y m) = (rigidGL n (Iv I) (Sv S)).act (obDHR I S y) (labDH I S m) := by
  have h := fib_actS dglBlock dglGroupConds (vecI I)
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels (up (nz S.carrier)) y m
  exact (congrArg (obDH I S) h).trans (obDH_gAct I S _ m)

/-- **The D-side comparison functor with higher labels** `|O_I|_S ⋊ GL_J(ℂ) ⟶ (X_S^I × GL_I^+) ⋊ (GL^I × GL_I^+)`
(`rigidGL`), out of the action category of the actual `glNerve`. -/
def cmpDHFun : ContArrowFunctor (actDR I S).actionCat (rigidGL n (Iv I) (Sv S)).actionCat :=
  actHomFunctorM (actDR I S) (rigidGL n (Iv I) (Sv S)) (obDHR I S)
    ((continuous_obDH I S).comp (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier))).continuous)
    (labDH I S) (continuous_labDH I S) (obDHR_act I S)

end StableAdams.ArithmeticFractureSquare.DiskSphere
