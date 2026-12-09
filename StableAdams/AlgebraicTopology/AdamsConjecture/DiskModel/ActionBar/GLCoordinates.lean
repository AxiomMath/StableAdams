module

public import StableAdams.AlgebraicTopology.AdamsConjecture.EtaleGammaSpace.RigidSection
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.MayCoordinates.LocallyCompactHausdorff
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ActionBar.GLFactor
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.RigidInternalFunctor
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.RationalComparison
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.SphereCoordinates
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The D-side rigid action against the singleton action bar: coordinates, equivariance, continuity

For a section `(I, S)` of the `(D, GL)` system (the action whose internal nerve is `glNerve`):

* `obD`, `obDR`: the coordinate objects `(x, h) ↦ (sphD (x_t))_t ∈ ∏_t sphSet (Iv I t) (t ∈ Sv S)` on the
  coordinate rigid locus `YS`, resp. on the realized rigid locus `|O_I|_S` through `fibSHomeo`
  (rigidity outside `S` ↦ the basepoint, `memD`); `labD`: the labels `(g, k) ↦ (glG (g_t))_t` (a monoid hom);
* **`obD_gAct`**: equivariance for the coordinate action `gAct`, against the factorwise action
  `(rigidFam n (Iv I) (Sv S)).piβ`;
* `affPtCoordHomeomorphIdx_apply` (the analogue of `affPtCoordHomeomorph_apply`), `glPt_val_apply`,
  **`continuous_glPtMulEquiv`**: the analytic identification `GL_k(ℂ)^{an} ≅ GL_k(ℂ)` is continuous;
  `continuous_glTI`, `continuous_glG`, `continuous_obD`, `continuous_labD`.

Not here: the induced map of action bars (an `actMap`), its rational comparison, and the higher labels.
-/

open CategoryTheory Opposite AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories GradedPermCat StableAdams.ConnectiveComplexKTheory StableAdams.PolarDeformationRetraction StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.ConnectiveComplexKTheory.GammaBar
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ} (I : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n) (S : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.RS n)

/-- The realized `(D, GL)` data. -/
abbrev PD : StableAdams.SectionedFibrationClassification.GradedTPC.{0} := dglBlock.RR dglGroupConds

/-- The coordinate rigid locus of the D-side section `(I, S)`. -/
abbrev YSD : Type := YS PD n (gradeOf (vecI I)) (up (nz S.carrier))

/-- The coordinate labels of the D-side section. -/
abbrev MPD : Type := MP PD n (gradeOf (vecI I))

lemma memD (y : YSD I S) (t : Fin n) :
    sphD (Iv I t) (yx PD n _ (show {y // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).1 (eSucc n t)) ∈
      sphSet (Iv I t) (decide (t ∈ Sv S)) := by
  by_cases h : t ∈ Sv S
  · rw [decide_eq_true h]; exact Set.mem_univ _
  · rw [decide_eq_false h]
    have hy := (show {y // RigidY PD n (gradeOf (vecI I)) (up (nz S.carrier)) y} from y).2 (eSucc n t)
      (fun h' => h (succ_mem_up.1 h'))
    rw [hy]
    exact sphD_ptR _

/-- **The D-side coordinate objects** `(x, h) ↦ (sphD (x_t))_t` (higher coordinates forgotten). -/
def obD (y : YSD I S) : ∀ t, (rigidFam n (Iv I) (Sv S)).X t :=
  fun t => ⟨_, memD I S y t⟩

/-- **The D-side coordinate labels** `(g, k) ↦ (glG (g_t))_t`. -/
def labD : MPD I →* ∀ t, (rigidFam n (Iv I) (Sv S)).G t where
  toFun m t := glG (Iv I t) ((show ∀ s, PD.G (gradeOf (vecI I) s) from (show _ × _ from m).1) (eSucc n t))
  map_one' := funext fun t => map_one (glG (Iv I t))
  map_mul' _ _ := funext fun t => map_mul (glG (Iv I t)) _ _

theorem continuous_obD : Continuous (obD I S) :=
  continuous_pi fun t => ((sphD (Iv I t)).continuous.comp ((continuous_kpi_apply (eSucc n t)).comp
    (continuous_kprod_fst.comp (continuous_subtype_val.comp continuous_kspace_val)))).subtype_mk _

/-- **Equivariance on coordinates**: `obD (y · m) = obD y · labD m` (the factorwise `GL` action). -/
theorem obD_gAct {realizedDGL_pointedLabels : PointedLabels PD}
    (y : YSD I S) (m : MPD I) (t : Fin n) :
    (obD I S (gAct PD n (gradeOf (vecI I)) (up (nz S.carrier)) realizedDGL_pointedLabels y m) t).1 =
      (sphGL (Iv I t)).act (obD I S y t).1 (labD I S m t) :=
  sphD_actR _ _ _

/-- The D-side objects on the realized rigid locus `|O_I|_S` (through `fibSHomeo`). -/
def obDR (y : OIQS dglBlock dglGroupConds (vecI I) (up (nz S.carrier))) : ∀ t, (rigidFam n (Iv I) (Sv S)).X t :=
  obD I S (fibSHomeo dglBlock dglGroupConds (vecI I) (up (nz S.carrier)) y)

/-! ### Continuity of the analytic `GL` labels -/

/-- The `σ`-indexed analytic coordinates are the original coordinate functions (the analogue of
`affPtCoordHomeomorph_apply` for `affPtCoordHomeomorphIdx`). -/
lemma affPtCoordHomeomorphIdx_apply {σ : Type} (x : Pt (affStrIdx σ)) (r : σ) :
    affPtCoordHomeomorphIdx σ x r = (Scheme.ΓSpecIso (.of ℂ)).hom (x.1.appTop (AffineSpace.coord SpecC r)) := by
  let y : SpecC ⟶ Spec (.of (MvPolynomial σ ℂ)) := x.1 ≫ (AffineSpace.SpecIso σ (.of ℂ)).hom
  obtain ⟨ψ, hψ⟩ := Spec.map_surjective y
  have hx : x.1 = Spec.map ψ ≫ (AffineSpace.SpecIso σ (.of ℂ)).inv := by
    rw [hψ]; simp [y]
  change (Spec.preimage y).hom (MvPolynomial.X r) = _
  rw [← hψ, Spec.preimage_map]
  rw [hx, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
  simp

lemma glPt_val_apply (k : ℕ) (g : Pt (glStr SpecC k)) (i j : Fin k) :
    ((glPtMulEquiv k g : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) i j = glPtEmb k g (i, j) := by
  show _ = affPtCoordHomeomorphIdx (Fin k × Fin k) (Pt.incl (affStrIdx (Fin k × Fin k)) (glOpens SpecC k) g) (i, j)
  rw [affPtCoordHomeomorphIdx_apply]
  rfl

theorem continuous_glPtMulEquiv (k : ℕ) : Continuous fun g : Pt (glStr SpecC k) => (glPtMulEquiv k g : GL (Fin k) ℂ) := by
  have hval : Continuous fun g : Pt (glStr SpecC k) =>
      ((glPtMulEquiv k g : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ) :=
    continuous_pi fun i => continuous_pi fun j => by
      simp only [glPt_val_apply]
      exact (continuous_apply (i, j)).comp (isOpenEmbedding_glPtEmb k).continuous
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  have : (fun g : Pt (glStr SpecC k) => ((glPtMulEquiv k g : GL (Fin k) ℂ)⁻¹ : GL (Fin k) ℂ).val) =
      (fun g : Pt (glStr SpecC k) => ((glPtMulEquiv k g : GL (Fin k) ℂ) : Matrix (Fin k) (Fin k) ℂ)) ∘
        fun g => g⁻¹ := by
    funext g; simp [map_inv]
  rw [this]
  exact hval.comp continuous_inv

theorem continuous_glTI (k : ℕ) : Continuous (glTI k) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · exact Continuous.matrix_transpose (Units.continuous_val.comp continuous_inv)
  · have : (fun M : GL (Fin k) ℂ => ((glTI k M)⁻¹ : GL (Fin k) ℂ).val) = fun M => (M.val).transpose := by
      funext M; exact glTI_inv_val M
    rw [this]
    exact Continuous.matrix_transpose Units.continuous_val

theorem continuous_glG : ∀ i, Continuous (glG i)
  | 0 => continuous_const
  | m + 1 => (continuous_glTI (m + 1)).comp (continuous_glPtMulEquiv (m + 1))

theorem continuous_labD : Continuous (labD I S) :=
  continuous_pi fun t => (continuous_glG (Iv I t)).comp ((continuous_kpi_apply (eSucc n t)).comp continuous_kprod_fst)

end StableAdams.ArithmeticFractureSquare.DiskSphere
