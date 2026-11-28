module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsModelMaps
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.PermutativeModel.ZigzagToDGL
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NerveHomeomorph
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategoryNaturality
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the analytic rigid realization leg for maps of graded models

For a map `F : P ⟶ Q` of block-presented graded models over `ℂ` (the sphere legs `E → S`, `E → D`):

* `castX_fX`, **`OIShom_ins`**: the model map commutes with basepoint insertion. This uses the
  basepoint field `F.pt`.
* **`oIReal_actQ`**: the realized object map `|O_I(F)|` is equivariant,
  `|O_I(F)|(y · k) = |O_I(F)|(y) · F(k)`. It follows from the May functoriality
  `realMay_oIToMay`, `realMay_oIArr` and `oIArr_tgt`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded Opposite

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay

variable {B : Scheme.{0}} {P Q : GradedPermCat (Over B)} (F : GradedPermCat.Hom P Q) {s : SimplexCategoryᵒᵖ}
  {n : ℕ} {I : Fin n → ℕ}

theorem castX_fX {t t' : Fin n} (e : t = t') :
    (F.fX (I t)).app s ≫ Q.castX I s e = P.castX I s e ≫ (F.fX (I t')).app s := by
  subst e; simp [castX]

/-- **Model maps commute with basepoint insertion.** -/
theorem OIShom_ins (R S : Finset (Fin n)) :
    OIShom F I s R ≫ Q.ins I s R S = P.ins I s R S ≫ OIShom F I s S := by
  refine Q.OIS_ext I (fun k => ?_) ?_
  · rw [Category.assoc, Category.assoc, OIShom_xc]
    by_cases h : sEnum S k ∈ R
    · rw [Q.ins_xc_mem I s R S k h, ← Category.assoc, OIShom_xc, Category.assoc, castX_fX,
        ← Category.assoc, ← Category.assoc, P.ins_xc_mem I s R S k h, Category.assoc]
    · rw [Q.ins_xc_not_mem I s R S k h, ← Category.assoc (P.ins I s R S), P.ins_xc_not_mem I s R S k h,
        ← Category.assoc, CartesianMonoidalCategory.comp_toUnit, Category.assoc, F.pt]
  · rw [Category.assoc, Q.ins_cc', OIShom_cc, Category.assoc, OIShom_cc, ← Category.assoc, P.ins_cc']

end StableAdams.ConnectiveComplexKTheory.AlgebraMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P Q : GradedPermCat (Over SpecC)} (F : GradedPermCat.Hom P Q) (BP : BlockPres P) (BQ : BlockPres Q)
  (hP : GroupConds P) (hQ : GroupConds Q) {n : ℕ} {I : Fin n → ℕ}
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)]
  (hVP : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((BP.RR hP).G (gradeSum (extGrade f) T.1)))
  (hVQ : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((BQ.RR hQ).G (gradeSum (extGrade f) T.1)))

include hVP hVQ in
/-- **`|O_I(F)|` is equivariant**: `|O_I(F)|(y · k) = |O_I(F)|(y) · F(k)`. -/
theorem oIReal_actQ (y : OIQ P I) (k : KC P I) :
    Zigzag.oIReal F (actQ BP hP y k) = actQ BQ hQ (Zigzag.oIReal F y) (Zigzag.kcMap F k) := by
  apply oIToMay_injective BQ hQ hVQ
  rw [← Zigzag.realMay_oIToMay F BP BQ hP hQ hVP hVQ, ← oIArr_tgt BP hP hVP, ← oIArr_tgt BQ hQ hVQ,
    ← Zigzag.realMay_oIArr F BP BQ hP hQ hVP hVQ]
  rfl

/-- The analytic label map `K_I^P(ℂ) → K_I^Q(ℂ)`. -/
def kiHomPt (g : Pt (P.KI I).hom) : Pt (Q.KI I).hom := ptFunctor.map (KIhom F I) g

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem ptE_kiHomPt (g : Pt (P.KI I).hom) : ptE _ (kiHomPt F g) = ptE _ g ≫ KIhom F I := rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
/-- **Label naturality**: `kiPt (F g) = F (kiPt g)`. -/
theorem kiPt_kiHomPt (g : Pt (P.KI I).hom) : kiPt I (kiHomPt F g) = Zigzag.kcMap F (kiPt I g) := by
  refine Prod.ext (funext fun t => ?_) (funext fun k => ?_)
  · change (kiPt I (kiHomPt F g)).1 t = fGAn F ((kiPt I g).1 t)
    rw [kiPt_fst, kiPt_fst, fGAn]
    congr 1
    rw [Equiv.apply_symm_apply, ptE_kiHomPt, Category.assoc, KIhom_gc]
    simp only [Category.assoc]
  · change (kiPt I (kiHomPt F g)).2 k = fGAn F ((kiPt I g).2 k)
    rw [kiPt_snd, kiPt_snd, fGAn]
    congr 1
    rw [Equiv.apply_symm_apply, ptE_kiHomPt, Category.assoc, ← Category.assoc (KIhom F I),
      KIhom_hc, Category.assoc, HIhom_finπ, Category.assoc, Category.assoc]

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem kiHomPt_mul (g h : Pt (P.KI I).hom) : kiHomPt F (g * h) = kiHomPt F g * kiHomPt F h := by
  apply (ptE _).injective
  rw [ptE_kiHomPt, ptHomEquiv_mul, ptHomEquiv_mul, mul_KIhom, ptE_kiHomPt, ptE_kiHomPt]

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem kiHomPt_one : kiHomPt F (1 : Pt (P.KI I).hom) = 1 := by
  apply (ptE _).injective
  rw [ptE_kiHomPt, ptHomEquiv_one, one_KIhom, ptHomEquiv_one]

include hVP hVQ in
/-- **Equivariance for the realized nerve actions.** -/
theorem oIReal_realNerveAct (y : OIQ P I) (g : Pt (P.KI I).hom) :
    Zigzag.oIReal F ((realNerveAct BP hP I hVP).act y g) =
      (realNerveAct BQ hQ I hVQ).act (Zigzag.oIReal F y) (kiHomPt F g) := by
  change Zigzag.oIReal F (actQ BP hP y (kiPt I g)) = actQ BQ hQ (Zigzag.oIReal F y) (kiPt I (kiHomPt F g))
  rw [kiPt_kiHomPt, oIReal_actQ F BP BQ hP hQ hVP hVQ]

/-- `|O_I(F)|` preserves the rigid loci. -/
theorem rigidY_oIReal (S : RigidSubset (Fin (n + 1)) 0) (y : OIQ P I)
    (hy : RigidY (BP.RR hP) n (gradeOf I) S (BP.oIFiber hP I y)) :
    RigidY (BQ.RR hQ) n (gradeOf I) S (BQ.oIFiber hQ I (Zigzag.oIReal F y)) := by
  intro t ht
  rw [Zigzag.oIFiber_oIHom_all F BP BQ hP hQ y]
  change fXr F BP BQ _ (yx (BP.RR hP) n (gradeOf I) (BP.oIFiber hP I y) t) = BQ.ptR _
  rw [hy t ht]
  exact fXr_ptR F _

/-- The realized model map on rigid loci. -/
def oIRealS (S : RigidSubset (Fin (n + 1)) 0) (y : OIQS BP hP I S) : OIQS BQ hQ I S :=
  (⟨Zigzag.oIReal F (show OIS0 BP hP I S from y).1,
    rigidY_oIReal F BP BQ hP hQ S _ (show OIS0 BP hP I S from y).2⟩ : OIS0 BQ hQ I S)

theorem continuous_oIRealS (S : RigidSubset (Fin (n + 1)) 0) : Continuous (oIRealS F BP BQ hP hQ (I := I) S) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun y : OIS0 BP hP I S => (⟨Zigzag.oIReal F y.1, rigidY_oIReal F BP BQ hP hQ S _ y.2⟩ : OIS0 BQ hQ I S),
      ((StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (oIHomSO F I) ptFunctor)).continuous.comp
        continuous_subtype_val).subtype_mk _⟩

/-- The realized label homomorphism `G_J^P → G_J^Q`. -/
def mjHom : MJ BP hP I →* MJ BQ hQ I where
  toFun m := ptLabHomeo BQ hQ I (kiHomPt F ((ptLabHomeo BP hP I).symm m))
  map_one' := by
    rw [show (ptLabHomeo BP hP I).symm 1 = 1 from (ptLabMulEquiv BP hP I).symm.map_one, kiHomPt_one, ptLabHomeo_one]
  map_mul' m m' := by
    rw [show (ptLabHomeo BP hP I).symm (m * m') = (ptLabHomeo BP hP I).symm m * (ptLabHomeo BP hP I).symm m' from
      (ptLabMulEquiv BP hP I).symm.map_mul m m', kiHomPt_mul, ptLabHomeo_mul]

theorem continuous_mjHom : Continuous (mjHom F BP BQ hP hQ (I := I)) :=
  (ptLabHomeo BQ hQ I).continuous.comp ((ptFunctor.map (KIhom F I)).hom.continuous.comp (ptLabHomeo BP hP I).symm.continuous)

theorem mjHom_ptLab (g : Pt (P.KI I).hom) : mjHom F BP BQ hP hQ (ptLabHomeo BP hP I g) = ptLabHomeo BQ hQ I (kiHomPt F g) := by
  change ptLabHomeo BQ hQ I (kiHomPt F ((ptLabHomeo BP hP I).symm (ptLabHomeo BP hP I g))) = _
  rw [Homeomorph.symm_apply_apply]

variable (hptP : PointedLabels (BP.RR hP)) (hptQ : PointedLabels (BQ.RR hQ))
  (hWYP : IsWeakHausdorff (YP (BP.RR hP) n (gradeOf I))) (hWMP : IsWeakHausdorff (MP (BP.RR hP) n (gradeOf I)))
  (hWYQ : IsWeakHausdorff (YP (BQ.RR hQ) n (gradeOf I))) (hWMQ : IsWeakHausdorff (MP (BQ.RR hQ) n (gradeOf I)))

/-- **The realized functor of a model map on rigid action categories.** -/
def realHomS (S : RigidSubset (Fin (n + 1)) 0) :
    ContArrowFunctor (realActS BP hP I hVP hptP S hWYP hWMP).actionCat (realActS BQ hQ I hVQ hptQ S hWYQ hWMQ).actionCat :=
  actFunctorM (realActS BP hP I hVP hptP S hWYP hWMP) (realActS BQ hQ I hVQ hptQ S hWYQ hWMQ) (oIRealS F BP BQ hP hQ S)
    (continuous_oIRealS F BP BQ hP hQ S) (mjHom F BP BQ hP hQ) (continuous_mjHom F BP BQ hP hQ) fun y m => by
      apply Subtype.ext
      change Zigzag.oIReal F (show OIS0 BP hP I S from actS BP hP I hptP S y m).1 =
        (show OIS0 BQ hQ I S from actS BQ hQ I hptQ S (oIRealS F BP BQ hP hQ S y) (mjHom F BP BQ hP hQ m)).1
      rw [actS_val, actS_val]
      have h := oIReal_realNerveAct F BP BQ hP hQ hVP hVQ (show OIS0 BP hP I S from y).1 ((ptLabHomeo BP hP I).symm m)
      rw [realNerveAct_act, realNerveAct_act, Homeomorph.apply_symm_apply] at h
      exact h

theorem ofLevel_levelMap_realHomS (S : RigidSubset (Fin (n + 1)) 0) {r : ℕ}
    (G : (realActS BP hP I hVP hptP S hWYP hWMP).actionCat.Level r) :
    (realActS BQ hQ I hVQ hptQ S hWYQ hWMQ).ofLevel
        ((realHomS F BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ S).levelMap r G) =
      (oIRealS F BP BQ hP hQ S ((realActS BP hP I hVP hptP S hWYP hWMP).ofLevel G).1,
        fun k => mjHom F BP BQ hP hQ (((realActS BP hP I hVP hptP S hWYP hWMP).ofLevel G).2 k)) := rfl

/-- The degree-`r` row map of a coordinate functor between two models. -/
def rowOf₂ {R R' : Finset (Fin n)} (Ψ : SimplicialCoordFunctor (actSimp P I R) (actSimp Q I R')) (r : ℕ) :
    rigRow P I R r ⟶ rigRow Q I R' r where
  app s := (Ψ.Φ s).nerveFun r
  naturality _ _ α := (Ψ.nerveFun_natural α r).symm

variable (hpbP : P.BasepointFixed) (hpbQ : Q.BasepointFixed)
  (huP : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ BP hP I)))
  (huQ : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ BQ hQ I)))

set_option maxHeartbeats 2000000 in
/-- **Naturality of the leg between two models**: rowwise agreement of a scheme coordinate functor and a realized
functor gives agreement on the whole leg. -/
theorem rigidRealLeg_natural₂ {R R' : Finset (Fin n)} (Ψ : SimplicialCoordFunctor (actSimp P I R) (actSimp Q I R'))
    (Φ : ContArrowFunctor (realActS BP hP I hVP hptP (up R) hWYP hWMP).actionCat
      (realActS BQ hQ I hVQ hptQ (up R') hWYQ hWMQ).actionCat)
    (hrow : ∀ (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))),
      rigidRowLevel BQ hQ I hpbQ R' r hVQ hptQ hWYQ hWMQ
          (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowOf₂ Ψ r) ptFunctor) z) =
        Φ.levelMap r (rigidRowLevel BP hP I hpbP R r hVP hptP hWYP hWMP z))
    (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I R))) :
    rigidRealLeg BQ hQ I hpbQ R' hVQ hptQ hWYQ hWMQ huQ
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight Ψ.diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map Φ.nerveMap (rigidRealLeg BP hP I hpbP R hVP hptP hWYP hWMP huP x) := by
  induction x using TopReal.qk_induction with
  | h m p t =>
  have e0 : StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight Ψ.diagHom ptFunctor)
      ((WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigN P I R)) m p t)) =
      (WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigN Q I R')) m
        (ptFunctor.map ((rowOf₂ Ψ m.len).app (op m)) p) t) := rfl
  rw [e0, rigidRealLeg_mk]
  refine (rigidRealLeg_mk BQ hQ I hpbQ R' hVQ hptQ hWYQ hWMQ huQ m (ptFunctor.map ((rowOf₂ Ψ m.len).app (op m)) p) t).trans ?_
  exact congrArg (fun G => StableAdams.SimplicialSpaceRealization.mk (Z := (realActS BQ hQ I hVQ hptQ (up R') hWYQ hWMQ).actionCat.internalNerve) m G t)
    (hrow m.len (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk m p t)))

/-- The model-map row. -/
abbrev homRow (R : Finset (Fin n)) (r : ℕ) : rigRow P I R r ⟶ rigRow Q I R r := rowOf₂ (homSimpCoord F (I := I) R) r

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
theorem levelPt_homRow (R : Finset (Fin n)) {r : ℕ} {s : SimplexCategoryᵒᵖ} (p : (anSO (rigRow P I R r)).obj s) :
    levelPtHomeo _ _ r (ptFunctor.map ((homRow F (I := I) R r).app s) p) =
      ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ OIShom F I s R),
        fun k => (ptE _).symm (ptE _ ((levelPtHomeo _ _ r p).2 k) ≫ KIhom F I)) := by
  refine (levelPtHomeo_coord (homCoord F s R) p).trans (Prod.ext rfl (funext fun k => ?_))
  change (ptE _).symm (lift _ _ ≫ snd _ _ ≫ KIhom F I) = _
  rw [lift_snd_assoc]
  rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  [∀ i s, LocallyCompactSpace (Q.XP i s)] [∀ i s, T2Space (Q.XP i s)]
  [∀ i, LocallyCompactSpace (Q.GP i)] [∀ i, T2Space (Q.GP i)] in
/-- Model maps commute with the realized insertion of rows (`OIShom_ins`). -/
theorem rowInsQ_homRow (R : Finset (Fin n)) {r : ℕ} (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rowInsQ I hpbQ R r (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (homRow F R r) ptFunctor) z) =
      rowHomQ F I r (rowInsQ I hpbP R r z) := by
  induction z using TopReal.qk_induction with
  | h s p t =>
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp Q I r)) s
      (ptFunctor.map ((insRow Q I hpbQ R r).app (op s)) (ptFunctor.map ((homRow F (I := I) R r).app (op s)) p)) t) =
    WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp Q I r)) s
      (ptFunctor.map ((rowHom F I r).app (op s)) (ptFunctor.map ((insRow P I hpbP R r).app (op s)) p)) t)
  congr 2
  apply (levelPtHomeo _ _ r).injective
  rw [levelPt_insRow, levelPt_homRow, levelPt_rowHom, levelPt_insRow]
  refine Prod.ext ?_ rfl
  change (ptE _).symm (ptE _ ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ OIShom F I (op s) R)) ≫ Q.ins I (op s) R Finset.univ) =
    (ptE _).symm (ptE _ ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.ins I (op s) R Finset.univ)) ≫ OIShom F I (op s) Finset.univ)
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have key : ∀ a : 𝟙_ (Over SpecC) ⟶ P.OIS I (op s) R, (a ≫ OIShom F I (op s) R) ≫ Q.ins I (op s) R Finset.univ =
      (a ≫ P.ins I (op s) R Finset.univ) ≫ OIShom F I (op s) Finset.univ := fun a => by
    rw [Category.assoc, Category.assoc, OIShom_ins]
  exact congrArg (ptE _).symm (key _)

theorem rigidRowReal_homRow (R : Finset (Fin n)) {r : ℕ} (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rigidRowReal BQ hQ I hpbQ R r (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (homRow F R r) ptFunctor) z) =
      (oIRealS F BP BQ hP hQ (up R) (rigidRowReal BP hP I hpbP R r z).1,
        fun k => kiHomPt F ((rigidRowReal BP hP I hpbP R r z).2 k)) := by
  have h := rowReal_rowHomQ F BP BQ I r (rowInsQ I hpbP R r z)
  rw [← rowInsQ_homRow F hpbP hpbQ R z] at h
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (rowReal BQ I r (rowInsQ I hpbQ R r _)).1 = Zigzag.oIReal F (rowReal BP I r (rowInsQ I hpbP R r z)).1
    exact congrArg Prod.fst h
  · change (rowReal BQ I r (rowInsQ I hpbQ R r _)).2 =
      fun k => (ptE _).symm (ptE _ ((rowReal BP I r (rowInsQ I hpbP R r z)).2 k) ≫ KIhom F I)
    exact congrArg Prod.snd h

/-- **Rows are natural for model maps.** -/
theorem rigidRowLevel_homRow (R : Finset (Fin n)) (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rigidRowLevel BQ hQ I hpbQ R r hVQ hptQ hWYQ hWMQ
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (homRow F R r) ptFunctor) z) =
      (realHomS F BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ (up R)).levelMap r
        (rigidRowLevel BP hP I hpbP R r hVP hptP hWYP hWMP z) := by
  have key : (realActS BQ hQ I hVQ hptQ (up R) hWYQ hWMQ).ofLevel (rigidRowLevel BQ hQ I hpbQ R r hVQ hptQ hWYQ hWMQ
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (homRow F R r) ptFunctor) z)) =
      (realActS BQ hQ I hVQ hptQ (up R) hWYQ hWMQ).ofLevel
        ((realHomS F BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ (up R)).levelMap r
          (rigidRowLevel BP hP I hpbP R r hVP hptP hWYP hWMP z)) := by
    rw [ofLevel_levelMap_realHomS, ofLevel_rigidRowLevel, ofLevel_rigidRowLevel,
      rigidRowReal_homRow F BP BQ hP hQ hpbP hpbQ R z]
    exact Prod.ext rfl (funext fun k => (mjHom_ptLab F BP BQ hP hQ _).symm)
  have e := congrArg (realActS BQ hQ I hVQ hptQ (up R) hWYQ hWMQ).toLevel key
  rwa [ContRightAction.toLevel_ofLevel, ContRightAction.toLevel_ofLevel] at e

/-- **The leg is natural for maps of graded models** (`E → S`, `E → D`, …): `Qk(anSO(rigN))` of the model
coordinate functor `homSimpCoord F R` corresponds to the realized model functor on bar realizations. -/
theorem rigidRealLeg_hom (R : Finset (Fin n)) (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I R))) :
    rigidRealLeg BQ hQ I hpbQ R hVQ hptQ hWYQ hWMQ huQ
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (homSimpCoord F (I := I) R).diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map (realHomS F BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ (up R)).nerveMap
        (rigidRealLeg BP hP I hpbP R hVP hptP hWYP hWMP huP x) :=
  rigidRealLeg_natural₂ BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ hpbP hpbQ huP huQ (homSimpCoord F R)
    (realHomS F BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ (up R))
    (rigidRowLevel_homRow F BP BQ hP hQ hVP hVQ hptP hptQ hWYP hWMP hWYQ hWMQ hpbP hpbQ R) x

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed

open RealizedMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedReset

variable {n : ℕ} (I : Fin n → ℕ) (R : Finset (Fin n))

/-- **`E → D` on the analytic rigid realization leg** (labels through `N_n → GL_n`). -/
theorem realizedTau_rigidRealLeg :
    type_of% (rigidRealLeg_hom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := I)
      (fun _ _ => realizedEN_vui _) (fun _ _ => realizedDGL_vui _) realizedEN_pointedLabels realizedDGL_pointedLabels
      (whY_realizedEN n _) (whM_realizedEN n _) (whY_realizedDGL n _) (whM_realizedDGL n _)
      (basepointFixed_EN SpecC) (basepointFixed_DGL SpecC) (isClosedHEP_one_MJ enBlock enGroupConds I euclid_EN)
      (isClosedHEP_one_MJ dglBlock dglGroupConds I euclid_DGL) R) :=
  rigidRealLeg_hom (sphereTauHom SpecC) enBlock dglBlock enGroupConds dglGroupConds (I := I)
    (fun _ _ => realizedEN_vui _) (fun _ _ => realizedDGL_vui _) realizedEN_pointedLabels realizedDGL_pointedLabels
    (whY_realizedEN n _) (whM_realizedEN n _) (whY_realizedDGL n _) (whM_realizedDGL n _)
    (basepointFixed_EN SpecC) (basepointFixed_DGL SpecC) (isClosedHEP_one_MJ enBlock enGroupConds I euclid_EN)
    (isClosedHEP_one_MJ dglBlock dglGroupConds I euclid_DGL) R

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed
