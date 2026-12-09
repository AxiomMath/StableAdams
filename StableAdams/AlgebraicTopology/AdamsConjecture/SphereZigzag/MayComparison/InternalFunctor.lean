module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.ActionCategory
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.WeakHausdorff
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized fixed-index action category

For a block presentation `B` with group conditions `hG` (the realized `(S, N)`, `(E, N)`, `(D, GL)`
systems) and value-unit inversion `hV`, with `R = B.RR hG`, `J = gradeOf I`:

* `actM`: the realized action of the label monoid `G_J = MP R n J` on `|O_I|`, through the
  coordinate homeomorphism `oIFiber` and target `tgtC`; `actQ y k = actM y (labC k)`
  (`actQ_eq_actM`), so `KC I = (∏ₜ G_{i_t}(ℂ)) × H_I(ℂ)` acts through `labC`;
* `realAct`: this action as a continuous right action of a CGWH monoid (weak Hausdorffness from
  `whYP`, `whMP`); `realActCat := realAct.actionCat` is `|O_I| ⋊ G_J`, in which the composite of
  `(y, m₁)` and `(y m₁, m₂)` is `(y, m₁ m₂)` (`realActCat_comp`);
* `oIArrM y m`: the realized May arrow with coordinates `(x, c; m)` for `m ∈ G_J`, with
  `oIArr y k = oIArrM y (labC k)` on `KC I` (`oIArr_eq_oIArrM`).

No `PointedLabels` hypothesis is used.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} {I : Fin n → ℕ}
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

variable (I) in
/-- The label monoid `G_J = G^J ×_k G_J^+`, `J = gradeOf I`. -/
abbrev MJ : Type := MP (B.RR hG) n (gradeOf I)

/-- **The realized action** of `G_J` on `|O_I|`. -/
def actM (y : OIQ P I) (m : MJ B hG I) : OIQ P I :=
  (B.oIFiber hG I).symm ((B.RR hG).tgtC (gradeOf I)
    (show (B.RR hG).MorPiece (gradeOf I) from (B.oIFiber hG I y, m)))

/-- `KC I` acts through the label coordinates. -/
theorem actQ_eq_actM (y : OIQ P I) (k : KC P I) : actQ B hG y k = actM B hG y (labC hG k) := rfl

theorem oIFiber_actM (y : OIQ P I) (m : MJ B hG I) :
    B.oIFiber hG I (actM B hG y m) = (B.RR hG).tgtC (gradeOf I)
      (show (B.RR hG).MorPiece (gradeOf I) from (B.oIFiber hG I y, m)) :=
  Homeomorph.apply_symm_apply _ _

/-- The pair `(oIFiber y, m)` depends continuously on `(y, m)` in the k-product. -/
theorem continuous_fiberPair :
    Continuous fun p : KSpace (OIQ P I × MJ B hG I) =>
      (show (B.RR hG).MorPiece (gradeOf I) from
        (B.oIFiber hG I (show OIQ P I × MJ B hG I from p).1, (show OIQ P I × MJ B hG I from p).2)) := by
  have hval : Continuous fun p : KSpace (OIQ P I × MJ B hG I) => (show OIQ P I × MJ B hG I from p) :=
    continuous_kspace_val
  refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff _
    (YP (B.RR hG) n (gradeOf I) × MP (B.RR hG) n (gradeOf I)) _).1 ?_
  exact ((B.oIFiber hG I).continuous.comp (continuous_fst.comp hval)).prodMk (continuous_snd.comp hval)

variable (I) in
include hV in
/-- **The realized action as a continuous action of a CGWH monoid.** -/
def realAct : ContRightAction (OIQ P I) (MJ B hG I) where
  act := actM B hG
  act_one y := by
    apply (B.oIFiber hG I).injective
    rw [oIFiber_actM]
    exact Prod.ext (funext fun t => (B.RR hG).act_one _ _) (funext fun T => mul_one _)
  act_mul y g h := by
    apply (B.oIFiber hG I).injective
    rw [oIFiber_actM, oIFiber_actM, oIFiber_actM]
    exact Prod.ext (funext fun t => (B.RR hG).act_mul _ _ _ _) (funext fun T => (mul_assoc _ _ _).symm)
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_injective (whYP (B.RR hG) n (gradeOf I) hV) (B.oIFiber hG I).continuous
    (B.oIFiber hG I).injective
  whG := whMP (B.RR hG) n (gradeOf I) hV
  continuous_mul := kContinuous_mul_kprod
    (kContinuous_mul_kpi fun t => (B.RR hG).continuous_mul (gradeOf I t))
    (kContinuous_mul_kpi fun T => kContinuous_mul_unitsV _ ((B.RR hG).continuous_mul _))
  continuous_act := (B.oIFiber hG I).symm.continuous.comp
    (((B.RR hG).continuous_tgtC (gradeOf I)).comp (continuous_fiberPair B hG))

variable (I) in
/-- `|O_I| ⋊ G_J`. -/
abbrev realActCat : ContArrowCat.{0} := (realAct B hG I hV).actionCat

variable (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I))) (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))

/-! ### The realized May arrows -/

/-- The realized May arrow with coordinates `(x, c; m)` for `m ∈ G_J`. -/
def oIArrM (y : OIQ P I) (m : MJ B hG I) : MayArr (B.RR hG).toPermCat (Fin (n + 1)) 0 :=
  ((B.RR hG).gradedMorHomeomorph n hV).symm ⟨gradeOf I, (B.oIFiber hG I y, m)⟩

theorem oIArr_eq_oIArrM (y : OIQ P I) (k : KC P I) : oIArr B hG hV y k = oIArrM B hG hV y (labC hG k) := rfl

/-- In `|O_I| ⋊ G_J` the composite of `(y, m₁)` and `(y m₁, m₂)` is `(y, m₁ m₂)`. -/
theorem realActCat_comp (y : OIQ P I) (m₁ m₂ : MJ B hG I) :
    (realActCat B hG I hV).comp (show OIQ P I × MJ B hG I from (y, m₁))
      (show OIQ P I × MJ B hG I from (actM B hG y m₁, m₂)) rfl = show OIQ P I × MJ B hG I from (y, m₁ * m₂) :=
  rfl

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
