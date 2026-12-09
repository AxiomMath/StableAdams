module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLiftRetraction
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ForwardRigidObjects
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized rigid sections and the Graded coordinate reset

For a block presentation `B` with group conditions, value-unit inversion and pointed labels:

* **`oIFiber_lowerQS`**: the coordinates of the realized lowering `ins_R ∘ retr_R` are the coordinate reset
  `resetX (up R)` of the coordinates (`oIFiber_insQ_retrQ`, `insQ_rigid`);
* **`fibSHomeo_lowerQS`**: on rigid loci, `fibSHomeo ∘ lowerQS = yRetr ∘ fibSHomeo`;
* **`fibSHomeo_inclQS`**: the realized inclusion has the same coordinates.
-/

open CategoryTheory StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.AlgebraMay
  StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

/-- **The coordinates of the realized lowering are the coordinate reset.** -/
theorem oIFiber_lowerQS (R : Finset (Fin n)) (y : OIQ P I) :
    B.oIFiber hG I (insQ I R (retrQ I R y)) = resetX n (gradeOf I) (B.RR hG) (up R) (B.oIFiber hG I y) := by
  obtain ⟨h1, h2⟩ := oIFiber_insQ_retrQ B hG I R y
  refine oIFiber_ext B hG I (fun t => ?_) h1
  by_cases ht : t.1 ∈ (up R).carrier
  · refine (h2 t ht).trans ?_
    change _ = if t.1 ∈ (up R).carrier then _ else _
    simp only [ht, ↓reduceIte]
  · refine (insQ_rigid B hG I R _ t ht).trans ?_
    change _ = if t.1 ∈ (up R).carrier then _ else _
    simp only [ht, ↓reduceIte]

/-- **On rigid loci the realized lowering is the coordinate retraction.** -/
theorem fibSHomeo_lowerQS (R : Finset (Fin n)) {S : RigidSubset (Fin (n + 1)) 0} (y : OIQS B hG I S) :
    fibSHomeo B hG I (up R) (lowerQS B hG I R y) =
      yRetr n (gradeOf I) (B.RR hG) S (up R) (fibSHomeo B hG I S y) :=
  Subtype.ext (oIFiber_lowerQS B hG I R _)

/-- The realized inclusion keeps the coordinates. -/
theorem fibSHomeo_inclQS {R R' : Finset (Fin n)} (h : R ⊆ R') (y : OIQS B hG I (up R)) :
    (show YS0 B hG I (up R') from fibSHomeo B hG I (up R') (inclQS B hG I h y)).1 =
      (show YS0 B hG I (up R) from fibSHomeo B hG I (up R) y).1 := rfl

/-! ### Functor-level squares -/

theorem caf_ext {A B : ContArrowCat.{0}} {F G : ContArrowFunctor A B} (ho : F.obMap = G.obMap)
    (hm : F.morMap = G.morMap) : F = G := by
  cases F; cases G; cases ho; cases hm; rfl

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG)) (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I)))
  (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))

/-- **`realRigidK` intertwines the realized lowering with the Graded coordinate reset.** -/
theorem realRigidK_comp_lower (R R' : Finset (Fin n)) :
    (realLower B hG I hV hpt hWY hWM R R').comp (realRigidK B hG I hV hpt (up R) hWY hWM) =
      (realRigidK B hG I hV hpt (up R') hWY hWM).comp
        (resetMayF (B.RR hG) (gradeOf I) hV hpt hWY hWM (up R') (up R)) := by
  refine caf_ext (funext fun y => ?_) (funext fun p => ?_)
  · change (obHomeo hV).symm (fibSHomeo B hG I (up R) (lowerQS B hG I R y)) =
      (obHomeo hV).symm (yRetr n (gradeOf I) (B.RR hG) (up R') (up R)
        ((obHomeo hV) ((obHomeo hV).symm (fibSHomeo B hG I (up R') y))))
    rw [Homeomorph.apply_symm_apply]
    exact congrArg (obHomeo hV).symm (fibSHomeo_lowerQS B hG I R y)
  · change (morHomeo hV hpt).symm (fibSMor B hG I (up R) (show OIQS B hG I (up R) × MJ B hG I from
        (lowerQS B hG I R (show OIQS B hG I (up R') × MJ B hG I from p).1,
          (show OIQS B hG I (up R') × MJ B hG I from p).2))) =
      (morHomeo hV hpt).symm ((cRetrF n (gradeOf I) (B.RR hG) hpt hWY hWM (up R') (up R)).morMap
        ((morHomeo hV hpt) ((morHomeo hV hpt).symm (fibSMor B hG I (up R') p))))
    rw [Homeomorph.apply_symm_apply]
    congr 1
    change (show YS (B.RR hG) n (gradeOf I) (up R) × MJ B hG I from
      (fibSHomeo B hG I (up R) (lowerQS B hG I R (show OIQS B hG I (up R') × MJ B hG I from p).1),
        (show OIQS B hG I (up R') × MJ B hG I from p).2)) =
      (show YS (B.RR hG) n (gradeOf I) (up R) × MJ B hG I from
        (yRetr n (gradeOf I) (B.RR hG) (up R') (up R)
          (fibSHomeo B hG I (up R') (show OIQS B hG I (up R') × MJ B hG I from p).1),
          (show OIQS B hG I (up R') × MJ B hG I from p).2))
    exact congrArg (fun z => (show YS (B.RR hG) n (gradeOf I) (up R) × MJ B hG I from
      (z, (show OIQS B hG I (up R') × MJ B hG I from p).2))) (fibSHomeo_lowerQS B hG I R _)

/-- The realized inclusion is the coordinate retraction onto the larger support. -/
theorem fibSHomeo_inclQS_yRetr {R R' : Finset (Fin n)} (h : R ⊆ R') (y : OIQS B hG I (up R)) :
    fibSHomeo B hG I (up R') (inclQS B hG I h y) =
      yRetr n (gradeOf I) (B.RR hG) (up R) (up R') (fibSHomeo B hG I (up R) y) :=
  Subtype.ext (resetX_of_rigidY (P := B.RR hG) (gradeOf I) (up R') _
    (fibSHomeo B hG I (up R') (inclQS B hG I h y)).2).symm

/-- **`realRigidK` intertwines the realized inclusion with the Graded coordinate reset.** -/
theorem realRigidK_comp_raise {R R' : Finset (Fin n)} (h : R ⊆ R') :
    (realRaise B hG I hV hpt hWY hWM h).comp (realRigidK B hG I hV hpt (up R') hWY hWM) =
      (realRigidK B hG I hV hpt (up R) hWY hWM).comp
        (resetMayF (B.RR hG) (gradeOf I) hV hpt hWY hWM (up R) (up R')) := by
  refine caf_ext (funext fun y => ?_) (funext fun p => ?_)
  · change (obHomeo hV).symm (fibSHomeo B hG I (up R') (inclQS B hG I h y)) =
      (obHomeo hV).symm (yRetr n (gradeOf I) (B.RR hG) (up R) (up R')
        ((obHomeo hV) ((obHomeo hV).symm (fibSHomeo B hG I (up R) y))))
    rw [Homeomorph.apply_symm_apply]
    exact congrArg (obHomeo hV).symm (fibSHomeo_inclQS_yRetr B hG I h y)
  · change (morHomeo hV hpt).symm (fibSMor B hG I (up R') (show OIQS B hG I (up R') × MJ B hG I from
        (inclQS B hG I h (show OIQS B hG I (up R) × MJ B hG I from p).1,
          (show OIQS B hG I (up R) × MJ B hG I from p).2))) =
      (morHomeo hV hpt).symm ((cRetrF n (gradeOf I) (B.RR hG) hpt hWY hWM (up R) (up R')).morMap
        ((morHomeo hV hpt) ((morHomeo hV hpt).symm (fibSMor B hG I (up R) p))))
    rw [Homeomorph.apply_symm_apply]
    congr 1
    exact congrArg (fun z => (show YS (B.RR hG) n (gradeOf I) (up R') × MJ B hG I from
      (z, (show OIQS B hG I (up R) × MJ B hG I from p).2))) (fibSHomeo_inclQS_yRetr B hG I h _)

end StableAdams.ArithmeticFractureSquare.Coherent
