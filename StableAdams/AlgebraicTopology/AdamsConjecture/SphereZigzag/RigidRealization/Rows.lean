module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.ActionNerveLevels
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RigidLocus
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rows of `rigN P I R`, realized

`rigN P I R` is the diagonal of the bisimplicial action nerve of `K_I` on `O_{I,R}`.
Its degree-`r` row is `rigRow R r : s ↦ O_{I,R}(s) ⊗ K_I^r`.

* `insRow`, `retrRow`: the insertion/retraction coordinate functors (`insCoord`, `retrCoord`, identity on
  labels) on rows; `levelPtHomeo_ofEquivariant`, `levelPt_insRow`, `levelPt_retrRow` on points.
* `rowInsQ`, `rowRetrQ`, `rowRetrQ_rowInsQ` (`ins_retr`), `rowReal_rowInsQ` (generator formula),
  `rowReal_rowInsQ_rigid` (image in the rigid locus), `rowReal_rowInsQ_rowRetrQ`.
* **`rigidRowReal : Qk(anSO(O_{I,R} ⊗ K_I^r)) ≃ₜ |O_I|_{up R} × K_I(ℂ)^r`**. This is the
  `r`-th row version of `rigidCoendHomeo`.
* **`nerveLevelHomeo`**: level `r` of the internal nerve of `realActS` is `|O_I|_{up R} × K_I(ℂ)^r`
  (`levelHomeomorph`, labels through `ptLabHomeo`). **`rigidRowLevel`**: the realized `r`-th row of `rigN` is
  homeomorphic to level `r` of that nerve.

These are degreewise homeomorphisms. Assembling them into `Qk(anSO(rigN))` requires the diagonal-versus-iterated
realization theorem, which is not assumed here.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

/-- **Equivariant pairs with identity labels on points**: `(x, g) ↦ (x ≫ f, g)`. -/
theorem levelPtHomeo_ofEquivariant {X X' G : Over SpecC} [CategoryTheory.GrpObj G] {A : InternalRightAct X G}
    {A' : InternalRightAct X' G} (f : X ⟶ X')
    (hf : ∀ {T : Over SpecC} (x : T ⟶ X) (g : T ⟶ G), (lift x g ≫ A.act) ≫ f = lift (x ≫ f) (g ≫ 𝟙 G) ≫ A'.act)
    {r : ℕ} (x : Pt (nerveObj X G r).hom) :
    levelPtHomeo X' G r (ptFunctor.map ((InternalCoordFunctor.ofEquivariant (A := A) (A' := A') f (𝟙 G) hf).nerveFun r) x) =
      ((ptE X').symm (ptE X (levelPtHomeo X G r x).1 ≫ f), (levelPtHomeo X G r x).2) := by
  have hm : ptE _ (ptFunctor.map ((InternalCoordFunctor.ofEquivariant (A := A) (A' := A') f (𝟙 G) hf).nerveFun r) x) =
      ptE _ x ≫ (InternalCoordFunctor.ofEquivariant (A := A) (A' := A') f (𝟙 G) hf).nerveFun r := rfl
  have hx := levelPtHomeo_apply X G r x
  have hy := levelPtHomeo_apply X' G r
    (ptFunctor.map ((InternalCoordFunctor.ofEquivariant (A := A) (A' := A') f (𝟙 G) hf).nerveFun r) x)
  rw [hm, InternalCoordFunctor.nervePts_nerveFun] at hy
  rw [hy, hx]
  refine Prod.ext ?_ (funext fun k => ?_)
  · rw [Equiv.apply_symm_apply]; rfl
  · change (ptE G).symm (lift _ _ ≫ snd _ _ ≫ 𝟙 G) = _
    rw [Category.comp_id, lift_snd]

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n : ℕ} (I : Fin n → ℕ)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

variable (P) in
/-- The degree-`r` row of the rigid action nerve `rigN P I R` (`s ↦ O_{I,R}(s) ⊗ K_I^r`). -/
abbrev rigRow (R : Finset (Fin n)) (r : ℕ) : SimplicialObject (Over SpecC) :=
  (actionBisimplicial (actSimp P I R)).flip.obj (Opposite.op (SimplexCategory.mk r))

variable (P) in
/-- The retraction of rows `O_I ⊗ K_I^r ⟶ O_{I,R} ⊗ K_I^r` (`retrSimpCoord`, identity on labels). -/
def retrRow (R : Finset (Fin n)) (r : ℕ) : rowSimp P I r ⟶ rigRow P I R r where
  app s := (retrCoord P I s (Finset.subset_univ R)).nerveFun r
  naturality _ _ α := ((retrSimpCoord P I (Finset.subset_univ R)).nerveFun_natural α r).symm

variable (P) in
/-- The insertion of rows (`insSimpCoord`, basepoints fixed). -/
def insRow (hpb : P.BasepointFixed) (R : Finset (Fin n)) (r : ℕ) : rigRow P I R r ⟶ rowSimp P I r where
  app s := (insCoord P I hpb s R Finset.univ).nerveFun r
  naturality _ _ α := ((insSimpCoord P I hpb R Finset.univ).nerveFun_natural α r).symm

variable (hpb : P.BasepointFixed) (R : Finset (Fin n)) (r : ℕ)

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem levelPt_insRow {s : SimplexCategoryᵒᵖ} (p : (anSO (rigRow P I R r)).obj s) :
    levelPtHomeo _ _ r (ptFunctor.map ((insRow P I hpb R r).app s) p) =
      ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.ins I s R Finset.univ), (levelPtHomeo _ _ r p).2) :=
  levelPtHomeo_ofEquivariant (A := P.actIS I s R) (A' := P.actIS I s Finset.univ) (P.ins I s R Finset.univ)
    (fun x g => by rw [Category.comp_id]; exact (ins_act s I hpb R Finset.univ x g).symm) p

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem levelPt_retrRow {s : SimplexCategoryᵒᵖ} (p : (anSO (rowSimp P I r)).obj s) :
    levelPtHomeo _ _ r (ptFunctor.map ((retrRow P I R r).app s) p) =
      ((ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.retr I s (Finset.subset_univ R)), (levelPtHomeo _ _ r p).2) :=
  levelPtHomeo_ofEquivariant (A := P.actIS I s Finset.univ) (A' := P.actIS I s R) (P.retr I s (Finset.subset_univ R))
    (fun x g => by rw [Category.comp_id]; exact retr_act s I (Finset.subset_univ R) x g) p

/-- Realized insertion of rigid rows. -/
def rowInsQ : C(StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r)), StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r))) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (insRow P I hpb R r) ptFunctor)

/-- Realized retraction of rows. -/
def rowRetrQ : C(StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r)), StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (retrRow P I R r) ptFunctor)

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem rowRetrQ_rowInsQ (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) : rowRetrQ I R r (rowInsQ I hpb R r z) = z := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
  have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  subst hz'
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigRow P I R r)) s
    (ptFunctor.map ((retrRow P I R r).app (Opposite.op s)) (ptFunctor.map ((insRow P I hpb R r).app (Opposite.op s)) p)) t) = _
  congr 2
  apply (levelPtHomeo _ _ r).injective
  refine (levelPt_retrRow I R r _).trans ?_
  rw [levelPt_insRow]
  refine Prod.ext ?_ rfl
  apply (ptE _).injective
  dsimp only
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.assoc, ins_retr, Category.comp_id]
  rfl

theorem rowReal_rowInsQ (s : SimplexCategory) (p : (anSO (rigRow P I R r)).obj (Opposite.op s))
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    rowReal B I r (rowInsQ I hpb R r (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t))) =
      (insQ I R (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s (levelPtHomeo _ _ r p).1 t)),
        (levelPtHomeo _ _ r p).2) := by
  have h := levelPt_insRow I hpb R r p
  have h1 : (levelPtHomeo _ _ r (ptFunctor.map ((insRow P I hpb R r).app (Opposite.op s)) p)).1 =
      (ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.ins I (Opposite.op s) R Finset.univ) := congrArg Prod.fst h
  have h2 : (levelPtHomeo _ _ r (ptFunctor.map ((insRow P I hpb R r).app (Opposite.op s)) p)).2 =
      (levelPtHomeo _ _ r p).2 := congrArg Prod.snd h
  refine (rowReal_mk B I r s _ t).trans (Prod.ext ?_ h2)
  exact congrArg (fun z => WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s z t)) h1

theorem rowReal_rowInsQ_rigid (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    RigidY (B.RR hG) n (gradeOf I) (up R) (B.oIFiber hG I (rowReal B I r (rowInsQ I hpb R r z)).1) := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv z)
  have hz' : z = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  subst hz'
  rw [rowReal_rowInsQ]
  exact insQ_rigid B hG I R _

theorem rowReal_rowInsQ_rowRetrQ (w : StableAdams.SimplicialSpaceRealization.Qk (anSO (rowSimp P I r))) :
    rowReal B I r (rowInsQ I hpb R r (rowRetrQ I R r w)) =
      (insQ I R (retrQ I R (rowReal B I r w).1), (rowReal B I r w).2) := by
  obtain ⟨s, p, t, hz⟩ := StableAdams.SimplicialSpaceRealization.mk_surjective (WithGeneratedByTopology.equiv w)
  have hz' : w = WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s p t) := by rw [hz]; rfl
  subst hz'
  have e0 : rowRetrQ I R r (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rowSimp P I r)) s p t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigRow P I R r)) s
        (ptFunctor.map ((retrRow P I R r).app (Opposite.op s)) p) t) := rfl
  have h := levelPt_retrRow I R r p
  have h1 : (levelPtHomeo _ _ r (ptFunctor.map ((retrRow P I R r).app (Opposite.op s)) p)).1 =
      (ptE _).symm (ptE _ (levelPtHomeo _ _ r p).1 ≫ P.retr I (Opposite.op s) (Finset.subset_univ R)) := congrArg Prod.fst h
  have h2 : (levelPtHomeo _ _ r (ptFunctor.map ((retrRow P I R r).app (Opposite.op s)) p)).2 =
      (levelPtHomeo _ _ r p).2 := congrArg Prod.snd h
  rw [e0, rowReal_rowInsQ, rowReal_mk]
  refine Prod.ext ?_ h2
  exact congrArg (fun z => insQ I R (WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I R)) s z t))) h1

/-- Forward map of realized rigid rows. -/
def rigidRowFwd (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) : OIQS B hG I (up R) × (Fin r → Pt (P.KI I).hom) :=
  ((show OIS0 B hG I (up R) from ⟨(rowReal B I r (rowInsQ I hpb R r z)).1, rowReal_rowInsQ_rigid B hG I hpb R r z⟩),
    (rowReal B I r (rowInsQ I hpb R r z)).2)

/-- Inverse map of realized rigid rows. -/
def rigidRowInv (w : OIQS B hG I (up R) × (Fin r → Pt (P.KI I).hom)) : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r)) :=
  rowRetrQ I R r ((rowReal B I r).symm ((show OIS0 B hG I (up R) from w.1).1, w.2))

theorem rigidRowInv_fwd (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r))) :
    rigidRowInv B hG I R r (rigidRowFwd B hG I hpb R r z) = z := by
  have e : ((show OIS0 B hG I (up R) from (rigidRowFwd B hG I hpb R r z).1).1, (rigidRowFwd B hG I hpb R r z).2) =
      rowReal B I r (rowInsQ I hpb R r z) := rfl
  rw [rigidRowInv, e, Homeomorph.symm_apply_apply, rowRetrQ_rowInsQ]

theorem rigidRowFwd_inv (w : OIQS B hG I (up R) × (Fin r → Pt (P.KI I).hom)) :
    rigidRowFwd B hG I hpb R r (rigidRowInv B hG I R r w) = w := by
  have e := rowReal_rowInsQ_rowRetrQ B I hpb R r ((rowReal B I r).symm ((show OIS0 B hG I (up R) from w.1).1, w.2))
  rw [Homeomorph.apply_symm_apply] at e
  have e1 : (rowReal B I r (rowInsQ I hpb R r (rigidRowInv B hG I R r w))).1 = (show OIS0 B hG I (up R) from w.1).1 :=
    (congrArg Prod.fst e).trans (insQ_retrQ B hG I R _ (show OIS0 B hG I (up R) from w.1).2)
  have e2 : (rowReal B I r (rowInsQ I hpb R r (rigidRowInv B hG I R r w))).2 = w.2 := congrArg Prod.snd e
  apply Prod.ext
  · show (show OIS0 B hG I (up R) from (rigidRowFwd B hG I hpb R r (rigidRowInv B hG I R r w)).1) =
      (show OIS0 B hG I (up R) from w.1)
    exact Subtype.ext e1
  · exact e2

/-- **The realized rigid rows**: `Qk(anSO(O_{I,R} ⊗ K_I^r)) ≃ₜ |O_I|_{up R} × K_I(ℂ)^r`, the degree-`r` rows of
`rigN P I R`, through the actual insertion and retraction (basepoints fixed). -/
def rigidRowReal : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r)) ≃ₜ OIQS B hG I (up R) × (Fin r → Pt (P.KI I).hom) where
  toFun := rigidRowFwd B hG I hpb R r
  invFun := rigidRowInv B hG I R r
  left_inv := rigidRowInv_fwd B hG I hpb R r
  right_inv := rigidRowFwd_inv B hG I hpb R r
  continuous_toFun := by
    refine Continuous.prodMk ?_ (continuous_snd.comp ((rowReal B I r).continuous.comp (rowInsQ I hpb R r).continuous))
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff.{0, 0, 0} _ (OIS0 B hG I (up R)) _).1
      ((continuous_fst.comp ((rowReal B I r).continuous.comp (rowInsQ I hpb R r).continuous)).subtype_mk _)
  continuous_invFun := (rowRetrQ I R r).continuous.comp ((rowReal B I r).symm.continuous.comp
    (((continuous_subtype_val.comp continuous_kspace_val).comp continuous_fst).prodMk continuous_snd))

variable (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hpt : PointedLabels (B.RR hG)) (hWY : IsWeakHausdorff (YP (B.RR hG) n (gradeOf I)))
  (hWM : IsWeakHausdorff (MP (B.RR hG) n (gradeOf I)))

/-- **Level `r` of the internal nerve of `|O_I|_{up R} ⋊ G_J`** is `|O_I|_{up R} × K_I(ℂ)^r`
(`levelHomeomorph`, labels through `ptLabHomeo`; the k-product is ordinary since `K_I(ℂ)^r` is locally compact
Hausdorff). -/
def nerveLevelHomeo : (realActS B hG I hV hpt (up R) hWY hWM).actionCat.Level r ≃ₜ
    OIQS B hG I (up R) × (Fin r → Pt (P.KI I).hom) :=
  haveI : IsGeneratedBy tests.{0} (OIQS B hG I (up R)) := (kspaceKify (OIS0 B hG I (up R))).symm.isQuotientMap.isGeneratedBy
  ((realActS B hG I hV hpt (up R) hWY hWM).levelHomeomorph r).trans
    ((Graded.kHomeo ((Homeomorph.refl _).prodCongr (Homeomorph.piCongrRight fun _ => (ptLabHomeo B hG I).symm))).trans
      ((kspaceKify _).trans (kProdHomeomorphProd (X := OIQS B hG I (up R)) (Fin r → Pt (P.KI I).hom))))

/-- **Degreewise identification of the rigid action nerve's rows with the realized rigid nerve**:
`Qk(anSO(O_{I,R} ⊗ K_I^r)) ≃ₜ Level_r(|O_I|_{up R} ⋊ G_J)`. -/
def rigidRowLevel : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I R r)) ≃ₜ
    (realActS B hG I hV hpt (up R) hWY hWM).actionCat.Level r :=
  (rigidRowReal B hG I hpb R r).trans (nerveLevelHomeo B hG I R r hV hpt hWY hWM).symm

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
