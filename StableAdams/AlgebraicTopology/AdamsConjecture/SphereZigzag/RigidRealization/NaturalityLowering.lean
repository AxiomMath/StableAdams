module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the analytic rigid realization leg for lowering

For `R ⊆ R'`:

* `lowerQS`: the realized lowering `|O_I|_{S} → |O_I|_{up R}`, `y ↦ ins_R (retr_R y)`;
* `actM_lower`: it commutes with the realized action. This uses `PointedLabels`, because labels
  fix basepoints;
* `realLower`: the realized lowering functor of rigid action categories;
* `rigidRowReal_lower`, `rigidRowLevel_lower`;
* **`rigidRealLeg_lower`**: the leg is natural for the retraction `retrSimpCoord R ⊆ R'`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded Opposite

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hpb : P.BasepointFixed)
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG)) (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I)))
  (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))
  (hu : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ B hG I)))

/-- **The realized lowering** onto `|O_I|_{up R}`: `y ↦ ins_R (retr_R y)`. -/
def lowerQS (R : Finset (Fin n)) {S : RigidSubset (Fin (n + 1)) 0} (y : OIQS B hG I S) : OIQS B hG I (up R) :=
  (⟨insQ I R (retrQ I R (show OIS0 B hG I S from y).1), insQ_rigid B hG I R _⟩ : OIS0 B hG I (up R))

theorem continuous_lowerQS (R : Finset (Fin n)) {S : RigidSubset (Fin (n + 1)) 0} :
    Continuous (lowerQS B hG I R (S := S)) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun y : OIS0 B hG I S => (⟨insQ I R (retrQ I R y.1), insQ_rigid B hG I R _⟩ : OIS0 B hG I (up R)),
      ((insQ I R).continuous.comp ((retrQ I R).continuous.comp continuous_subtype_val)).subtype_mk _⟩

include hpt in
/-- **Lowering commutes with the realized action** (labels fix basepoints). -/
theorem actM_lower (R : Finset (Fin n)) (y : OIQ P I) (m : MJ B hG I) :
    insQ I R (retrQ I R (actM B hG y m)) = actM B hG (insQ I R (retrQ I R y)) m := by
  apply (B.oIFiber hG I).injective
  apply oIFiber_ext B hG I
  · intro t'
    rw [oIFiber_actM B hG (insQ I R (retrQ I R y)) m]
    by_cases ht : t'.1 ∈ (up R).carrier
    · rw [(oIFiber_insQ_retrQ B hG I R _).2 t' ht, oIFiber_actM]
      change (B.RR hG).act _ (yx (B.RR hG) n (gradeOf I) (B.oIFiber hG I y) t') _ =
        (B.RR hG).act _ (yx (B.RR hG) n (gradeOf I) (B.oIFiber hG I (insQ I R (retrQ I R y))) t') _
      rw [(oIFiber_insQ_retrQ B hG I R y).2 t' ht]
    · rw [insQ_rigid B hG I R _ t' ht]
      change _ = (B.RR hG).act _ (yx (B.RR hG) n (gradeOf I) (B.oIFiber hG I (insQ I R (retrQ I R y))) t') _
      rw [insQ_rigid B hG I R _ t' ht, hpt]
  · rw [(oIFiber_insQ_retrQ B hG I R _).1, oIFiber_actM, oIFiber_actM]
    funext T
    change yh (B.RR hG) n (gradeOf I) (B.oIFiber hG I y) T * _ =
      yh (B.RR hG) n (gradeOf I) (B.oIFiber hG I (insQ I R (retrQ I R y))) T * _
    rw [(oIFiber_insQ_retrQ B hG I R y).1]

/-- **The realized lowering functor** `|O_I|_{up R'} ⋊ G_J → |O_I|_{up R} ⋊ G_J`. -/
def realLower (R R' : Finset (Fin n)) :
    ContArrowFunctor (realActS B hG I hV hpt (up R') hWY hWM).actionCat (realActS B hG I hV hpt (up R) hWY hWM).actionCat :=
  actFunctorM (realActS B hG I hV hpt (up R') hWY hWM) (realActS B hG I hV hpt (up R) hWY hWM) (lowerQS B hG I R)
    (continuous_lowerQS B hG I R) (MonoidHom.id _) continuous_id fun y g => by
      apply Subtype.ext
      change insQ I R (retrQ I R (show OIS0 B hG I (up R') from actS B hG I hpt (up R') y g).1) =
        (show OIS0 B hG I (up R) from actS B hG I hpt (up R) (lowerQS B hG I R y) g).1
      rw [actS_val, actS_val]
      exact actM_lower B hG I hpt R _ g

theorem ofLevel_levelMap_realLower (R R' : Finset (Fin n)) {r : ℕ}
    (F : (realActS B hG I hV hpt (up R') hWY hWM).actionCat.Level r) :
    (realActS B hG I hV hpt (up R) hWY hWM).ofLevel ((realLower B hG I hV hpt hWY hWM R R').levelMap r F) =
      (lowerQS B hG I R ((realActS B hG I hV hpt (up R') hWY hWM).ofLevel F).1,
        ((realActS B hG I hV hpt (up R') hWY hWM).ofLevel F).2) := rfl

/-- The lowering row map. -/
abbrev lowerRow {R R' : Finset (Fin n)} (h : R ⊆ R') (r : ℕ) : rigRow P I R' r ⟶ rigRow P I R r :=
  rowOf I (retrSimpCoord P I h) r

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem levelPt_lowerRow {R R' : Finset (Fin n)} (h : R ⊆ R') {r : ℕ} {s : SimplexCategoryᵒᵖ}
    (p : (anSO (rigRow P I R' r)).obj s) :
    levelPtHomeo _ _ r (ptFunctor.map ((lowerRow I h r).app s) p) =
      ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.retr I s h), (levelPtHomeo _ _ r p).2) :=
  levelPtHomeo_ofEquivariant (A := P.actIS I s R') (A' := P.actIS I s R) (P.retr I s h)
    (fun x g => by rw [Category.comp_id]; exact retr_act s I h x g) p

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- `retr_R ∘ ins_{R'}` is the retraction `R ⊆ R'` on realized generators (`retr_comp`, `ins_retr`). -/
theorem retrQ_insQ_mk {R R' : Finset (Fin n)} (h : R ⊆ R') (s : SimplexCategory)
    (o : Pt (P.OIS I (op s) R').hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    retrQ I R (insQ I R' (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t))) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I R)) s
        ((ptE _).symm (ptE _ o ≫ P.retr I (op s) h)) t) := by
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I R)) s
      (ptFunctor.map ((retrSimp P I (Finset.subset_univ R)).app (op s))
        (ptFunctor.map ((insSimp P I R' Finset.univ).app (op s)) o)) t) = _
  congr 2
  apply (ptE _).injective
  rw [Equiv.apply_symm_apply]
  change (ptE _ o ≫ P.ins I (op s) R' Finset.univ) ≫ P.retr I (op s) (Finset.subset_univ R) = _
  rw [← P.retr_comp I (op s) h (Finset.subset_univ R'), Category.assoc, ← Category.assoc (P.ins I (op s) R' Finset.univ),
    P.ins_retr I (op s), Category.id_comp]
  rfl

theorem rigidRowReal_lower {R R' : Finset (Fin n)} (h : R ⊆ R') {r : ℕ}
    (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R' r))) :
    rigidRowReal B hG I hpb R r (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (lowerRow I h r) ptFunctor) z) =
      (lowerQS B hG I R (rigidRowReal B hG I hpb R' r z).1, (rigidRowReal B hG I hpb R' r z).2) := by
  induction z using TopReal.qk_induction with
  | h s p t =>
  have e0 : StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (lowerRow I h r) ptFunctor)
      ((WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigRow P I R' r)) s p t)) =
      (WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigRow P I R r)) s
        (ptFunctor.map ((lowerRow I h r).app (op s)) p) t) := rfl
  have hR := rowReal_rowInsQ B I hpb R r s (ptFunctor.map ((lowerRow I h r).app (op s)) p) t
  have hR' := rowReal_rowInsQ B I hpb R' r s p t
  rw [levelPt_lowerRow] at hR
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change (rowReal B I r (rowInsQ I hpb R r _)).1 = insQ I R (retrQ I R (rowReal B I r (rowInsQ I hpb R' r _)).1)
    rw [e0, hR, hR']
    exact congrArg (insQ I R) (retrQ_insQ_mk I h s _ t).symm
  · change (rowReal B I r (rowInsQ I hpb R r _)).2 = (rowReal B I r (rowInsQ I hpb R' r _)).2
    rw [e0, hR, hR']

/-- **Rows are natural for lowering.** -/
theorem rigidRowLevel_lower {R R' : Finset (Fin n)} (h : R ⊆ R') (r : ℕ)
    (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R' r))) :
    rigidRowLevel B hG I hpb R r hV hpt hWY hWM
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (lowerRow I h r) ptFunctor) z) =
      (realLower B hG I hV hpt hWY hWM R R').levelMap r (rigidRowLevel B hG I hpb R' r hV hpt hWY hWM z) := by
  have key : (realActS B hG I hV hpt (up R) hWY hWM).ofLevel (rigidRowLevel B hG I hpb R r hV hpt hWY hWM
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (lowerRow I h r) ptFunctor) z)) =
      (realActS B hG I hV hpt (up R) hWY hWM).ofLevel
        ((realLower B hG I hV hpt hWY hWM R R').levelMap r (rigidRowLevel B hG I hpb R' r hV hpt hWY hWM z)) := by
    rw [ofLevel_levelMap_realLower, ofLevel_rigidRowLevel, ofLevel_rigidRowLevel, rigidRowReal_lower B hG I hpb h]
  have e := congrArg (realActS B hG I hV hpt (up R) hWY hWM).toLevel key
  rwa [ContRightAction.toLevel_ofLevel, ContRightAction.toLevel_ofLevel] at e

/-- **The leg is natural for lowering** `R ⊆ R'`: `Qk(anSO(rigN))` of the retraction corresponds to the
realized lowering of bar realizations. -/
theorem rigidRealLeg_lower {R R' : Finset (Fin n)} (h : R ⊆ R') (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I R'))) :
    rigidRealLeg B hG I hpb R hV hpt hWY hWM hu
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (retrSimpCoord P I h).diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map (realLower B hG I hV hpt hWY hWM R R').nerveMap
        (rigidRealLeg B hG I hpb R' hV hpt hWY hWM hu x) :=
  rigidRealLeg_natural B hG I hpb hV hpt hWY hWM hu (retrSimpCoord P I h) (realLower B hG I hV hpt hWY hWM R R')
    (rigidRowLevel_lower B hG I hpb hV hpt hWY hWM h) x

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
