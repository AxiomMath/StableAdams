module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NerveHomeomorph
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.ActionCategoryNaturality
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the analytic rigid realization leg

* `continuous_hdQ`, `hdQC`: the realized label map `|H_d|` of a pointed May map is jointly
  continuous on `|O_I| × K_I(ℂ)`.
* `rowOf Ψ r`: the degree-`r` row map of a simplicial coordinate functor of rigid action nerves.
* **`rigidRealLeg_natural`**: for every simplicial coordinate functor `Ψ` (scheme level) and every
  continuous functor `Φ` of realized rigid action categories that agree on every row, the leg
  intertwines `Qk(anSO(Ψ.diagHom))` with `Q(Φ.nerveMap)`.
* Raising `R ⊆ R'`:
  - `realRaise`, the realized rigid inclusion `|O_I|_{up R} ⋊ G_J → |O_I|_{up R'} ⋊ G_J`;
  - `rowInsQ_raise`, `rigidRowReal_raise`, `rigidRowLevel_raise`;
  - **`rigidRealLeg_raise`**: the leg is natural for the basepoint insertion
    `insSimpCoord R R'`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded Opposite

namespace StableAdams.ConnectiveComplexKTheory.TopReal

/-- Induction on generators of a kified coend, without unfolding the level types. -/
theorem qk_induction {Z : SimplexCategoryᵒᵖ ⥤ TopCat.{0}} {M : StableAdams.SimplicialSpaceRealization.Qk Z → Prop}
    (h : ∀ n z t, M (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk n z t))) (x : StableAdams.SimplicialSpaceRealization.Qk Z) : M x :=
  Quot.ind (β := fun q => M (WithGeneratedByTopology.equiv.symm q)) (fun g => h g.1 g.2.1 g.2.2)
    (WithGeneratedByTopology.equiv (X := tests.{0}) x)

end StableAdams.ConnectiveComplexKTheory.TopReal

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

section Hd

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) {n m : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

/-- **`|H_d|` is jointly continuous.** -/
theorem continuous_hdQ : Continuous fun p : OIQ P I × Pt (P.KI I).hom => hdQ B I d p.1 p.2 :=
  (StableAdams.SimplicialSpaceRealization.constHomeo _).continuous.comp ((StableAdams.SimplicialSpaceRealization.map (hdNat P I d)).continuous.comp
    (WithGeneratedByTopology.continuous_equiv.comp ((rowReal B I 1).symm.continuous.comp
      (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd)))))

/-- `|H_d|` as a continuous map. -/
def hdQC : C(OIQ P I × Pt (P.KI I).hom, Pt (P.KI (imgGrading I d)).hom) :=
  ⟨fun p => hdQ B I d p.1 p.2, continuous_hdQ B I d⟩

end Hd

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hpb : P.BasepointFixed)
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG)) (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I)))
  (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))
  (hu : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ B hG I)))

/-- The degree-`r` row map of a simplicial coordinate functor of rigid action nerves. -/
def rowOf {R R' : Finset (Fin n)} (Ψ : SimplicialCoordFunctor (actSimp P I R) (actSimp P I R')) (r : ℕ) :
    rigRow P I R r ⟶ rigRow P I R' r where
  app s := (Ψ.Φ s).nerveFun r
  naturality _ _ α := (Ψ.nerveFun_natural α r).symm

set_option maxHeartbeats 2000000 in
/-- **Naturality of the leg**: a scheme-level coordinate functor `Ψ` and a realized functor `Φ` that agree on every
row agree on the whole leg. -/
theorem rigidRealLeg_natural {R R' : Finset (Fin n)} (Ψ : SimplicialCoordFunctor (actSimp P I R) (actSimp P I R'))
    (Φ : ContArrowFunctor (realActS B hG I hV hpt (up R) hWY hWM).actionCat
      (realActS B hG I hV hpt (up R') hWY hWM).actionCat)
    (hrow : ∀ (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))),
      rigidRowLevel B hG I hpb R' r hV hpt hWY hWM (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowOf I Ψ r) ptFunctor) z) =
        Φ.levelMap r (rigidRowLevel B hG I hpb R r hV hpt hWY hWM z))
    (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I R))) :
    rigidRealLeg B hG I hpb R' hV hpt hWY hWM hu (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight Ψ.diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map Φ.nerveMap (rigidRealLeg B hG I hpb R hV hpt hWY hWM hu x) := by
  induction x using TopReal.qk_induction with
  | h m p t => ?_
  have e0 : StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight Ψ.diagHom ptFunctor)
      ((WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigN P I R)) m p t)) =
      (WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigN P I R')) m
        (ptFunctor.map ((rowOf I Ψ m.len).app (op m)) p) t) := rfl
  rw [e0, rigidRealLeg_mk]
  refine (rigidRealLeg_mk B hG I hpb R' hV hpt hWY hWM hu m (ptFunctor.map ((rowOf I Ψ m.len).app (op m)) p) t).trans ?_
  exact congrArg (fun F => StableAdams.SimplicialSpaceRealization.mk (Z := (realActS B hG I hV hpt (up R') hWY hWM).actionCat.internalNerve) m F t)
    (hrow m.len (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk m p t)))

/-! ### Raising -/

theorem up_mono {R R' : Finset (Fin n)} (h : R ⊆ R') : (up R).carrier ⊆ (up R').carrier :=
  Finset.insert_subset_insert _ (Finset.map_subset_map.2 h)

/-- The realized rigid inclusion `|O_I|_{up R} ⊆ |O_I|_{up R'}`. -/
def inclQS {R R' : Finset (Fin n)} (h : R ⊆ R') (y : OIQS B hG I (up R)) : OIQS B hG I (up R') :=
  (⟨(show OIS0 B hG I (up R) from y).1,
    rigidY_mono n (gradeOf I) (B.RR hG) (up_mono h) (show OIS0 B hG I (up R) from y).2⟩ : OIS0 B hG I (up R'))

theorem continuous_inclQS {R R' : Finset (Fin n)} (h : R ⊆ R') : Continuous (inclQS B hG I h) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun y : OIS0 B hG I (up R) => (⟨y.1, rigidY_mono n (gradeOf I) (B.RR hG) (up_mono h) y.2⟩ : OIS0 B hG I (up R')),
      continuous_subtype_val.subtype_mk _⟩

/-- **The realized raising functor** `|O_I|_{up R} ⋊ G_J → |O_I|_{up R'} ⋊ G_J`. -/
def realRaise {R R' : Finset (Fin n)} (h : R ⊆ R') :
    ContArrowFunctor (realActS B hG I hV hpt (up R) hWY hWM).actionCat (realActS B hG I hV hpt (up R') hWY hWM).actionCat :=
  actFunctorM (realActS B hG I hV hpt (up R) hWY hWM) (realActS B hG I hV hpt (up R') hWY hWM) (inclQS B hG I h)
    (continuous_inclQS B hG I h) (MonoidHom.id _) continuous_id fun y g => by
      apply Subtype.ext
      change (show OIS0 B hG I (up R) from actS B hG I hpt (up R) y g).1 =
        (show OIS0 B hG I (up R') from actS B hG I hpt (up R') (inclQS B hG I h y) g).1
      rw [actS_val, actS_val]
      rfl

theorem ofLevel_levelMap_realRaise {R R' : Finset (Fin n)} (h : R ⊆ R') {r : ℕ}
    (F : (realActS B hG I hV hpt (up R) hWY hWM).actionCat.Level r) :
    (realActS B hG I hV hpt (up R') hWY hWM).ofLevel ((realRaise B hG I hV hpt hWY hWM h).levelMap r F) =
      (inclQS B hG I h ((realActS B hG I hV hpt (up R) hWY hWM).ofLevel F).1,
        ((realActS B hG I hV hpt (up R) hWY hWM).ofLevel F).2) := rfl

/-- The raising row map. -/
abbrev raiseRow {R R' : Finset (Fin n)} (r : ℕ) : rigRow P I R r ⟶ rigRow P I R' r :=
  rowOf I (insSimpCoord P I hpb R R') r

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem levelPt_raiseRow {R R' : Finset (Fin n)} {r : ℕ} {s : SimplexCategoryᵒᵖ} (p : (anSO (rigRow P I R r)).obj s) :
    levelPtHomeo _ _ r (ptFunctor.map ((raiseRow I hpb (R := R) (R' := R') r).app s) p) =
      ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.ins I s R R'), (levelPtHomeo _ _ r p).2) :=
  levelPtHomeo_ofEquivariant (A := P.actIS I s R) (A' := P.actIS I s R') (P.ins I s R R')
    (fun x g => by rw [Category.comp_id]; exact (ins_act s I hpb R R' x g).symm) p

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
/-- Raising then inserting is inserting (`ins_comp`). -/
theorem rowInsQ_raise {R R' : Finset (Fin n)} (h : R ⊆ R') {r : ℕ} (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rowInsQ I hpb R' r (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (raiseRow I hpb (R := R) (R' := R') r) ptFunctor) z) =
      rowInsQ I hpb R r z := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv (X := tests.{0}) z)
  obtain rfl : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s
      (ptFunctor.map ((insRow P I hpb R' r).app (op s)) (ptFunctor.map ((raiseRow I hpb (R := R) (R' := R') r).app (op s)) p)) t) =
    WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s
      (ptFunctor.map ((insRow P I hpb R r).app (op s)) p) t)
  congr 2
  apply (levelPtHomeo _ _ r).injective
  rw [levelPt_insRow, levelPt_raiseRow, levelPt_insRow]
  refine Prod.ext ?_ rfl
  apply (ptE _).injective
  dsimp only
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, ins_comp P I (op s) h]

theorem rigidRowReal_raise {R R' : Finset (Fin n)} (h : R ⊆ R') {r : ℕ} (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rigidRowReal B hG I hpb R' r
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (raiseRow I hpb (R := R) (R' := R') r) ptFunctor) z) =
      (inclQS B hG I h (rigidRowReal B hG I hpb R r z).1, (rigidRowReal B hG I hpb R r z).2) := by
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    change (rowReal B I r (rowInsQ I hpb R' r _)).1 = (rowReal B I r (rowInsQ I hpb R r z)).1
    rw [rowInsQ_raise I hpb h]
  · change (rowReal B I r (rowInsQ I hpb R' r _)).2 = (rowReal B I r (rowInsQ I hpb R r z)).2
    rw [rowInsQ_raise I hpb h]

/-- **Rows are natural for raising.** -/
theorem rigidRowLevel_raise {R R' : Finset (Fin n)} (h : R ⊆ R') (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rigidRowLevel B hG I hpb R' r hV hpt hWY hWM
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (raiseRow I hpb (R := R) (R' := R') r) ptFunctor) z) =
      (realRaise B hG I hV hpt hWY hWM h).levelMap r (rigidRowLevel B hG I hpb R r hV hpt hWY hWM z) := by
  have key : (realActS B hG I hV hpt (up R') hWY hWM).ofLevel (rigidRowLevel B hG I hpb R' r hV hpt hWY hWM
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (raiseRow I hpb (R := R) (R' := R') r) ptFunctor) z)) =
      (realActS B hG I hV hpt (up R') hWY hWM).ofLevel
        ((realRaise B hG I hV hpt hWY hWM h).levelMap r (rigidRowLevel B hG I hpb R r hV hpt hWY hWM z)) := by
    rw [ofLevel_levelMap_realRaise, ofLevel_rigidRowLevel, ofLevel_rigidRowLevel, rigidRowReal_raise B hG I hpb h]
  have e := congrArg (realActS B hG I hV hpt (up R') hWY hWM).toLevel key
  rwa [ContRightAction.toLevel_ofLevel, ContRightAction.toLevel_ofLevel] at e

/-- **The leg is natural for raising** `R ⊆ R'`: `Qk(anSO(rigN))` of the basepoint insertion corresponds to
the realized rigid inclusion of bar realizations. -/
theorem rigidRealLeg_raise {R R' : Finset (Fin n)} (h : R ⊆ R') (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I R))) :
    rigidRealLeg B hG I hpb R' hV hpt hWY hWM hu
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (insSimpCoord P I hpb R R').diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map (realRaise B hG I hV hpt hWY hWM h).nerveMap (rigidRealLeg B hG I hpb R hV hpt hWY hWM hu x) :=
  rigidRealLeg_natural B hG I hpb hV hpt hWY hWM hu (insSimpCoord P I hpb R R') (realRaise B hG I hV hpt hWY hWM h)
    (rigidRowLevel_raise B hG I hpb hV hpt hWY hWM h) x

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
