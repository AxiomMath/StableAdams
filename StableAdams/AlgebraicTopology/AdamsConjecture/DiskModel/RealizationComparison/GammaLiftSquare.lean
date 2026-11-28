module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Naturality
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.ActionCategoryPointedMaps
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLift
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ObjectMapGammaNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.ArrowMapGammaNaturality
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized Γ-lift square on rigid sections

For a pointed map `d : m → n`, a grading `I` and a support `U`:

* **`gradeOf_imgGrading`**, **`up_dI`**: the algebraic image grading and retained support `d_I(U)` are the Graded
  pushed rank `pushRank (ptLift d)` and rigid image `imageR (ptLift d)` (`NatGrade.push`, `rigidImage`);
* `rigidY_of_rigidOb`, **`rigidY_fdQ`**: `|F_d|` carries the `U`-rigid locus into the `d_I(U)`-rigid locus
  (`rigidOb_reindex`, `oIToMay_fdQ`);
* **`realRigidK_fdS_obMap`**, **`realRigidK_fdS_morMap`**: the realized rigid section intertwines the realized
  pointed May functor `realFdS` with May reindexing along `ptLift d` (`insQ_retrQ`, `realRigidK_obMap`,
  `realRigidK_morMap`, `hdS_eq`, `oIArrM_fdQ`).
-/

open CategoryTheory StableAdams.SectionedFibrationClassification StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Opposite Topology
  StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay StableAdams.SectionedFibrationClassification.RigidSubset
  StableAdams.ConnectiveComplexKTheory.Graded

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

section Index

variable {m n : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)

theorem ptLift_succ_eq_succ (u : Fin m) (v : Fin n) : ptLift d u.succ = v.succ ↔ d u = some v := by
  rw [ptLift_succ]
  cases h : d u with
  | none =>
    simp only [Option.elim, reduceCtorEq, iff_false]
    exact fun h => Fin.succ_ne_zero v h.symm
  | some w => simp [Fin.succ_inj]

theorem extGrade_gradeOf_succ (u : Fin m) : extGrade (gradeOf I) u.succ = I u := by
  simp [extGrade, Fin.succ_ne_zero, gradeOf, slotEquiv]

/-- **The image grading is the pushed rank.** -/
theorem gradeOf_imgGrading : gradeOf (imgGrading I d) = pushRank (ptLift d) (gradeOf I) := by
  funext t
  obtain ⟨t, ht⟩ := t
  obtain ⟨v, rfl⟩ := Fin.exists_succ_eq.2 ht
  show imgGrading I d ((slotEquiv n).symm ⟨v.succ, ht⟩) = NatGrade.push (ptLift d) 0 (extGrade (gradeOf I)) v.succ
  rw [NatGrade.push_apply_of_ne _ _ ht, Finset.sum_filter, Fin.sum_univ_succ]
  have hv : (slotEquiv n).symm ⟨v.succ, ht⟩ = v := Fin.pred_succ (h := Fin.succ_ne_zero v) v
  rw [hv, imgGrading, muI, PtMap.pre, Finset.sum_filter]
  simp only [ptLift_zero, (Fin.succ_ne_zero v).symm, ite_false, zero_add]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hu : d u = some v
  · rw [ite_eq_left ⟨v, Finset.mem_singleton_self v, hu⟩, ite_eq_left ((ptLift_succ_eq_succ d u v).2 hu), extGrade_gradeOf_succ]
  · rw [ite_eq_right (by rintro ⟨x, hx, hux⟩; rw [Finset.mem_singleton] at hx; subst hx; exact hu hux),
      ite_eq_right (fun h => hu ((ptLift_succ_eq_succ d u v).1 h))]

/-- **The retained support is the rigid image.** -/
theorem up_dI (U : Finset (Fin m)) :
    up (dI I d U) = RigidSubset.image (ptLift d) 0 (extGrade (gradeOf I)) (up U) := by
  refine RigidSubset.ext (Finset.ext fun x => ?_)
  refine Fin.cases ?_ (fun v => ?_) x
  · exact ⟨fun _ => (RigidSubset.image (ptLift d) 0 (extGrade (gradeOf I)) (up U)).base_mem,
      fun _ => (up (dI I d U)).base_mem⟩
  · rw [succ_mem_up]
    show v ∈ dI I d U ↔ v.succ ∈ rigidImage (ptLift d) 0 (extGrade (gradeOf I)) (up U).carrier
    rw [mem_rigidImage]
    simp only [dI, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨u, hu, hdu⟩, hall⟩
      refine Or.inr ⟨Fin.succ_ne_zero v, ⟨u.succ, succ_mem_up.2 hu, (ptLift_succ_eq_succ d u v).2 hdu⟩, ?_⟩
      intro a ha
      refine Fin.cases (fun h0 => ?_) (fun w hw => ?_) a ha
      · exact absurd (h0.symm.trans (ptLift_zero d)) (Fin.succ_ne_zero v)
      · rcases hall w ((ptLift_succ_eq_succ d w v).1 hw) with h | h
        · exact Or.inl (succ_mem_up.2 h)
        · exact Or.inr (by rw [extGrade_gradeOf_succ]; exact h)
    · rintro (h | ⟨-, ⟨a, ha, hda⟩, hall⟩)
      · exact absurd h (Fin.succ_ne_zero v)
      · refine ⟨?_, fun w hw => ?_⟩
        · revert ha hda
          refine Fin.cases (fun _ h0 => ?_) (fun u hu hdu => ?_) a
          · exact absurd (h0.symm.trans (ptLift_zero d)) (Fin.succ_ne_zero v)
          · exact ⟨u, succ_mem_up.1 hu, (ptLift_succ_eq_succ d u v).1 hdu⟩
        · rcases hall w.succ ((ptLift_succ_eq_succ d w v).2 hw) with h | h
          · exact Or.inl (succ_mem_up.1 h)
          · exact Or.inr (by rw [extGrade_gradeOf_succ] at h; exact h)

end Index

variable {P : GradedPermCat (Over SpecC)} [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] (B : BlockPres P) (hG : GroupConds P)

/-- `RigidOb` of the realized May object of `z` is `RigidY` of its coordinates. -/
theorem rigidY_of_rigidOb {k : ℕ} {J : Fin k → ℕ} (hV : ∀ (f : {t : Fin (k + 1) // t ≠ 0} → ℕ)
    (T : HigherSubsets k), ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
    (S : RigidSubset (Fin (k + 1)) 0) (z : OIQ P J)
    (h : StableAdams.ConnectiveComplexKTheory.Graded.RigidOb (B.RR hG) k (gradeOf J) S (B.oIToMay hG J hV z)) :
    RigidY (B.RR hG) k (gradeOf J) S (B.oIFiber hG J z) := by
  have e : Sigma.fib ((B.RR hG).gradedObHomeomorph k hV (B.oIToMay hG J hV z)) (oc_rank hV _ h) =
      B.oIFiber hG J z :=
    (fib_congr (((B.RR hG).gradedObHomeomorph k hV).apply_symm_apply _) _ rfl).trans (fib_mk _ _)
  exact e ▸ rigidY_fib hV _ h

section Square

variable {m n : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (hVm : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG))

include hpt hVm hVn in
/-- **`|F_d|` carries the `U`-rigid locus into the `d_I(U)`-rigid locus.** -/
theorem rigidY_fdQ (U : Finset (Fin m)) (y : OIQ P I)
    (hy : RigidY (B.RR hG) m (gradeOf I) (up U) (B.oIFiber hG I y)) :
    RigidY (B.RR hG) n (gradeOf (imgGrading I d)) (up (dI I d U)) (B.oIFiber hG (imgGrading I d) (fdQ I d y)) := by
  apply rigidY_of_rigidOb B hG hVn
  have h1 : StableAdams.ConnectiveComplexKTheory.Graded.RigidOb (B.RR hG) m (gradeOf I) (up U) (B.oIToMay hG I hVm y) := rigidOb_symm hVm ⟨B.oIFiber hG I y, hy⟩
  have h0 : ∀ x : (B.RR hG).X 0, x = (B.RR hG).pt 0 := fun x =>
    @Subsingleton.elim _ (B.RR hG).subsingleton_X_zero x _
  have h2 := rigidOb_reindex h0 hpt (ptLift d) _ h1
  have e : (B.oIToMay hG (imgGrading I d) hVn (fdQ I d y) : MayTop (B.RR hG).toContPermCat (Fin (n + 1)) 0) =
      MayObj.reindexObj (ptLift d) 0 (B.oIToMay hG I hVm y) := oIToMay_fdQ B hG I d hVm hVn y
  rw [gradeOf_imgGrading, up_dI, e]
  exact h2

variable (hWYm : IsWeakHausdorff (YP (B.RR hG) m (gradeOf I))) (hWMm : IsWeakHausdorff (MP (B.RR hG) m (gradeOf I)))
  (hWYn : IsWeakHausdorff (YP (B.RR hG) n (gradeOf (imgGrading I d))))
  (hWMn : IsWeakHausdorff (MP (B.RR hG) n (gradeOf (imgGrading I d))))

/-- **The realized rigid section intertwines `realFdS` with May reindexing, on objects.** -/
theorem realRigidK_fdS_obMap (U : Finset (Fin m)) (y : OIQS B hG I (up U)) :
    (show rigidSet (B.RR hG) n (gradeOf (imgGrading I d)) (up (dI I d U)) from
        (realRigidK B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).obMap
          ((realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).obMap y)).1 =
      MayObj.reindexObj (ptLift d) 0 (show rigidSet (B.RR hG) m (gradeOf I) (up U) from
        (realRigidK B hG I hVm hpt (up U) hWYm hWMm).obMap y).1 := by
  rw [realRigidK_obMap]
  refine (realRigidK_obMap B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn _).trans ?_
  show B.oIToMay hG (imgGrading I d) hVn (insQ (imgGrading I d) (dI I d U)
    (retrQ (imgGrading I d) (dI I d U) (fdQ I d (show OIS0 B hG I (up U) from y).1))) = _
  rw [insQ_retrQ B hG (imgGrading I d) (dI I d U) _
    (rigidY_fdQ B hG I d hVm hVn hpt U _ (show OIS0 B hG I (up U) from y).2)]
  exact oIToMay_fdQ B hG I d hVm hVn _

set_option maxRecDepth 8000 in
/-- **The realized rigid section intertwines `realFdS` with May reindexing, on arrows.** -/
theorem realRigidK_fdS_morMap (U : Finset (Fin m)) (p : KSpace (OIQS B hG I (up U) × MJ B hG I)) :
    (show subMor (mayCat (B.RR hG) n) (rigidSet (B.RR hG) n (gradeOf (imgGrading I d)) (up (dI I d U))) from
        (realRigidK B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).morMap
          ((realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).morMap p)).1 =
      MayArr.reindex (ptLift d) 0 (show subMor (mayCat (B.RR hG) m) (rigidSet (B.RR hG) m (gradeOf I) (up U)) from
        (realRigidK B hG I hVm hpt (up U) hWYm hWMm).morMap p).1 := by
  rw [realRigidK_morMap]
  refine (realRigidK_morMap B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn _).trans ?_
  set y : OIS0 B hG I (up U) := (show OIQS B hG I (up U) × MJ B hG I from p).1
  set g : MJ B hG I := (show OIQS B hG I (up U) × MJ B hG I from p).2
  show oIArrM B hG hVn (insQ (imgGrading I d) (dI I d U) (retrQ (imgGrading I d) (dI I d U) (fdQ I d y.1)))
    (hdS B hG I d y g) = MayArr.reindex (ptLift d) 0 (oIArrM B hG hVm y.1 g)
  rw [insQ_retrQ B hG (imgGrading I d) (dI I d U) _ (rigidY_fdQ B hG I d hVm hVn hpt U _ y.2), hdS_eq]
  have e := oIArrM_fdQ B hG I d hVm hVn y.1 ((ptLabHomeo B hG I).symm g)
  rwa [Homeomorph.apply_symm_apply] at e

end Square

end StableAdams.ArithmeticFractureSquare.Coherent
