module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.NaturalityLowering
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pointed May maps on the realized action category

For a pointed map `d`, the realized May data `(|F_d|, |H_d|)` on `|O_I|`, each proved on coend
generators from the coordinate-functor axioms of `fdCoord`:

* `fdQ_actQ`: `|F_d|(y · g) = |F_d|(y) · |H_d|(y, g)`;
* `hdQ_one`: `|H_d|(y, 1) = 1`;
* `hdQ_mul`: `|H_d|(y, g h) = |H_d|(y, g) · |H_d|(y · g, h)`.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification
  StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.ConnectiveComplexKTheory.Graded Opposite

set_option maxRecDepth 8000

namespace StableAdams.ConnectiveComplexKTheory.TopReal

universe u

/-- **Levels under an arbitrary continuous functor of action categories**: the first vertex goes to its image and
each label is the label of the image of the corresponding arrow. -/
theorem ofLevel_levelMap_toLevel_gen {X G Y H : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G]
    [TopologicalSpace Y] [TopologicalSpace H] [Monoid H] (a : ContRightAction X G) (b : ContRightAction Y H)
    (Φ : ContArrowFunctor a.actionCat b.actionCat) {r : ℕ} (p : X × (Fin r → G)) :
    b.ofLevel (Φ.levelMap r (a.toLevel p)) =
      (Φ.obMap (a.vertex p.1 p.2 0), fun i => (show Y × H from Φ.morMap
        (show KSpace (X × G) from (a.vertex p.1 p.2 i.castSucc, p.2 i))).2) :=
  Prod.ext rfl (funext fun i => congrArg (fun f => (show Y × H from Φ.morMap f).2) (a.toLevel_map'_succ p i))

theorem vertex_zero {X G : Type u} [TopologicalSpace X] [TopologicalSpace G] [Monoid G] (a : ContRightAction X G)
    {r : ℕ} (x : X) (g : Fin r → G) : a.vertex x g 0 = x := by
  rw [ContRightAction.vertex, ContRightAction.pprod_zero, a.act_one]

end StableAdams.ConnectiveComplexKTheory.TopReal

namespace StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P) {n m : ℕ} (I : Fin m → ℕ)
  (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]
  (hVm : ∀ (f : {t : Fin (m + 1) // t ≠ 0} → ℕ) (T : HigherSubsets m),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))
  (hVn : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion ((B.RR hG).G (gradeSum (extGrade f) T.1)))

include hVm hVn in
/-- **`|F_d|` is equivariant along `|H_d|`**: `|F_d|(y · g) = |F_d|(y) · |H_d|(y, g)`. -/
theorem fdQ_actQ (y : OIQ P I) (g : Pt (P.KI I).hom) :
    fdQ I d (actQ B hG y (kiPt I g)) = actQ B hG (fdQ I d y) (kiPt (imgGrading I d) (hdQ B I d y g)) := by
  induction y using TopReal.qk_induction with
  | h s o t =>
  erw [actQ_mk B hG hVm s o g t, hdQ_mk B I d s o t g]
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
      (ptFunctor.map (Fd P (op s) I d) (actOI (op s) o g)) t) =
    actQ B hG (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
      (ptFunctor.map (Fd P (op s) I d) o) t)) _
  erw [actQ_mk B hG hVn]
  congr 2
  apply (ptE _).injective
  rw [ptFunctor_map_pt, Equiv.apply_symm_apply]
  change (lift (ptE _ o) (ptE _ g) ≫ (P.actIS I (op s) Finset.univ).act) ≫ Fd P (op s) I d =
    ptE _ ((ptE _).symm (lift (ptE _ ((ptE _).symm (ptE _ o ≫ Fd P (op s) I d)))
      (ptE _ ((ptE _).symm (lift (ptE _ o) (ptE _ g) ≫ Hd P (op s) I d))) ≫ (P.actIS (imgGrading I d) (op s) Finset.univ).act))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (fdCoord P I d (op s)).tgt (ptE _ o) (ptE _ g)

/-- **`|H_d|(y, 1) = 1`.** -/
theorem hdQ_one (y : OIQ P I) : hdQ B I d y 1 = 1 := by
  induction y using TopReal.qk_induction with
  | h s o t =>
  erw [hdQ_mk B I d s o t 1]
  apply (ptE _).injective
  rw [Equiv.apply_symm_apply, ptHomEquiv_one, ptHomEquiv_one]
  exact (fdCoord P I d (op s)).one (ptE _ o)

open MonObj in
include hVm in
/-- **The cocycle** `|H_d|(y, g h) = |H_d|(y, g) · |H_d|(y · g, h)`. -/
theorem hdQ_mul (y : OIQ P I) (g h : Pt (P.KI I).hom) :
    hdQ B I d y (g * h) = hdQ B I d y g * hdQ B I d (actQ B hG y (kiPt I g)) h := by
  induction y using TopReal.qk_induction with
  | h s o t =>
  have e1 : actQ B hG (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t))
      (kiPt I g) = WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s (actOI (op s) o g) t) := actQ_mk B hG hVm s o g t
  have e2 := hdQ_mk B I d s (actOI (op s) o g) t h
  have e3 := hdQ_mk B I d s o t (g * h)
  have e4 := hdQ_mk B I d s o t g
  refine e3.trans ?_
  rw [e1, e2, e4]
  apply (ptE _).injective
  rw [Equiv.apply_symm_apply, ptHomEquiv_mul, ptHomEquiv_mul, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change lift (ptE _ o) (ptE _ g * ptE _ h) ≫ Hd P (op s) I d =
    (lift (ptE _ o) (ptE _ g) ≫ Hd P (op s) I d) *
      (lift (ptE _ ((ptE _).symm (lift (ptE _ o) (ptE _ g) ≫ (P.actIS I (op s) Finset.univ).act))) (ptE _ h) ≫ Hd P (op s) I d)
  rw [Equiv.apply_symm_apply]
  exact (fdCoord P I d (op s)).mul (ptE _ o) (ptE _ g) (ptE _ h)

variable (hpt : PointedLabels (B.RR hG)) (hWYm : IsWeakHausdorff (YP (B.RR hG) m (gradeOf I)))
  (hWMm : IsWeakHausdorff (MP (B.RR hG) m (gradeOf I)))
  (hWYn : IsWeakHausdorff (YP (B.RR hG) n (gradeOf (imgGrading I d))))
  (hWMn : IsWeakHausdorff (MP (B.RR hG) n (gradeOf (imgGrading I d))))

/-- The realized pointed object map on rigid loci: `y ↦ ins (retr |F_d| y)`. -/
def fdS (U : Finset (Fin m)) {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) :
    OIQS B hG (imgGrading I d) (up (dI I d U)) :=
  (⟨insQ (imgGrading I d) (dI I d U) (retrQ (imgGrading I d) (dI I d U) (fdQ I d (show OIS0 B hG I S from y).1)),
    insQ_rigid B hG (imgGrading I d) (dI I d U) _⟩ : OIS0 B hG (imgGrading I d) (up (dI I d U)))

theorem continuous_fdS (U : Finset (Fin m)) {S : RigidSubset (Fin (m + 1)) 0} :
    Continuous (fdS B hG I d U (S := S)) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0}
    ⟨fun y : OIS0 B hG I S => (⟨insQ (imgGrading I d) (dI I d U) (retrQ (imgGrading I d) (dI I d U) (fdQ I d y.1)),
      insQ_rigid B hG (imgGrading I d) (dI I d U) _⟩ : OIS0 B hG (imgGrading I d) (up (dI I d U))),
      ((insQ _ _).continuous.comp ((retrQ _ _).continuous.comp ((fdQ I d).continuous.comp continuous_subtype_val))).subtype_mk _⟩

/-- The realized pointed label map `(y, m) ↦ ℓ(|H_d|(y, ℓ⁻¹ m))`. -/
def hdS {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) (g : MJ B hG I) : MJ B hG (imgGrading I d) :=
  ptLabHomeo B hG (imgGrading I d) (hdQC B I d ((show OIS0 B hG I S from y).1, (ptLabHomeo B hG I).symm g))

theorem continuous_hdS {S : RigidSubset (Fin (m + 1)) 0} :
    Continuous fun p : OIQS B hG I S × MJ B hG I => hdS B hG I d p.1 p.2 :=
  (ptLabHomeo B hG (imgGrading I d)).continuous.comp ((hdQC B I d).continuous.comp
    ((continuous_subtype_val.comp (continuous_kspace_val.comp continuous_fst)).prodMk
      ((ptLabHomeo B hG I).symm.continuous.comp continuous_snd)))

theorem hdQC_apply' (y : OIQ P I) (g : Pt (P.KI I).hom) : hdQC B I d (y, g) = hdQ B I d y g := rfl

theorem hdS_eq {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) (g : MJ B hG I) :
    hdS B hG I d y g = ptLabHomeo B hG (imgGrading I d) (hdQ B I d (show OIS0 B hG I S from y).1 ((ptLabHomeo B hG I).symm g)) :=
  congrArg (ptLabHomeo B hG (imgGrading I d)) (hdQC_apply' B I d _ _)

theorem fdS_val (U : Finset (Fin m)) {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) :
    (show OIS0 B hG (imgGrading I d) (up (dI I d U)) from fdS B hG I d U y).1 =
      insQ (imgGrading I d) (dI I d U) (retrQ (imgGrading I d) (dI I d U) (fdQ I d (show OIS0 B hG I S from y).1)) :=
  rfl

theorem actM_ptLab (y : OIQ P I) (g : MJ B hG I) :
    actM B hG y g = actQ B hG y (kiPt I ((ptLabHomeo B hG I).symm g)) := by
  rw [actQ_eq_actM, ← ptLabHomeo_apply, Homeomorph.apply_symm_apply]

include hVm hVn hpt in
theorem fdS_act (U : Finset (Fin m)) {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) (g : MJ B hG I) :
    actS B hG (imgGrading I d) hpt (up (dI I d U)) (fdS B hG I d U y) (hdS B hG I d y g) =
      fdS B hG I d U (actS B hG I hpt S y g) := by
  apply Subtype.ext
  change (show OIS0 B hG (imgGrading I d) (up (dI I d U)) from actS B hG (imgGrading I d) hpt (up (dI I d U))
      (fdS B hG I d U y) (hdS B hG I d y g)).1 =
    insQ (imgGrading I d) (dI I d U) (retrQ (imgGrading I d) (dI I d U)
      (fdQ I d (show OIS0 B hG I S from actS B hG I hpt S y g).1))
  rw [actS_val, actS_val, actM_ptLab B hG I _ g, fdQ_actQ B hG I d hVm hVn, actQ_eq_actM, ← ptLabHomeo_apply,
    actM_lower B hG (imgGrading I d) hpt (dI I d U), fdS_val, hdS_eq]

open MonObj in
include hVm in
theorem hdS_mul {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) (g g' : MJ B hG I) :
    hdS B hG I d y (g * g') = hdS B hG I d y g * hdS B hG I d (actS B hG I hpt S y g) g' := by
  have hs : (ptLabHomeo B hG I).symm (g * g') = (ptLabHomeo B hG I).symm g * (ptLabHomeo B hG I).symm g' :=
    (ptLabMulEquiv B hG I).symm.map_mul g g'
  have hv : (show OIS0 B hG I S from actS B hG I hpt S y g).1 =
      actQ B hG (show OIS0 B hG I S from y).1 (kiPt I ((ptLabHomeo B hG I).symm g)) := by
    rw [actS_val, actM_ptLab]
  rw [hdS_eq, hdS_eq, hdS_eq, hs, hdQ_mul B hG I d hVm, ptLabHomeo_mul, hv]

theorem hdS_one {S : RigidSubset (Fin (m + 1)) 0} (y : OIQS B hG I S) : hdS B hG I d y 1 = 1 := by
  rw [hdS_eq, show (ptLabHomeo B hG I).symm 1 = 1 from (ptLabMulEquiv B hG I).symm.map_one, hdQ_one, ptLabHomeo_one]

/-- **The realized pointed May functor on rigid action categories**:
`|O_I|_{up U} ⋊ G_J → |O_{d_*I}|_{up d_I(U)} ⋊ G_{d_*J}`, with source-dependent labels. -/
def realFdS (U : Finset (Fin m)) :
    ContArrowFunctor (realActS B hG I hVm hpt (up U) hWYm hWMm).actionCat
      (realActS B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).actionCat where
  obMap := fdS B hG I d U
  morMap p := show OIQS B hG (imgGrading I d) (up (dI I d U)) × MJ B hG (imgGrading I d) from
    (fdS B hG I d U (show OIQS B hG I (up U) × MJ B hG I from p).1,
      hdS B hG I d (show OIQS B hG I (up U) × MJ B hG I from p).1 (show OIQS B hG I (up U) × MJ B hG I from p).2)
  continuous_obMap := continuous_fdS B hG I d U
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (OIQS B hG I (up U) × MJ B hG I))
      (OIQS B hG (imgGrading I d) (up (dI I d U)) × MJ B hG (imgGrading I d)) _).1
      (((continuous_fdS B hG I d U).comp (continuous_fst.comp continuous_kspace_val)).prodMk
        ((continuous_hdS B hG I d).comp continuous_kspace_val))
  src_morMap _ := rfl
  tgt_morMap p := fdS_act B hG I d hVm hVn hpt U (show OIQS B hG I (up U) × MJ B hG I from p).1
    (show OIQS B hG I (up U) × MJ B hG I from p).2
  morMap_ident a := Prod.ext rfl (hdS_one B hG I d a)
  morMap_comp f g h := Prod.ext rfl ((hdS_mul B hG I d hVm hpt _ _ _).trans
    (congrArg (fun y => hdS B hG I d (S := up U) (show OIQS B hG I (up U) × MJ B hG I from f).1
      (show OIQS B hG I (up U) × MJ B hG I from f).2 * hdS B hG I d y (show OIQS B hG I (up U) × MJ B hG I from g).2)
      (show actS B hG I hpt (up U) (show OIQS B hG I (up U) × MJ B hG I from f).1
        (show OIQS B hG I (up U) × MJ B hG I from f).2 = (show OIQS B hG I (up U) × MJ B hG I from g).1 from h)))

/-! ### Rows and the leg -/

/-- The degree-`r` row of a coordinate functor between rigid action nerves of two gradings. -/
def rowOfG {R : Finset (Fin m)} {J : Fin n → ℕ} {R' : Finset (Fin n)}
    (Ψ : SimplicialCoordFunctor (actSimp P I R) (actSimp P J R')) (r : ℕ) : rigRow P I R r ⟶ rigRow P J R' r where
  app s := (Ψ.Φ s).nerveFun r
  naturality _ _ α := (Ψ.nerveFun_natural α r).symm

variable (hpb : P.BasepointFixed)

/-- The pointed row map. -/
abbrev fdRow (U : Finset (Fin m)) (r : ℕ) : rigRow P I U r ⟶ rigRow P (imgGrading I d) (dI I d U) r :=
  rowOfG I (fdRigCoord P hpb I d U) r

set_option maxHeartbeats 2000000 in
omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem fdRow_app (U : Finset (Fin m)) (r : ℕ) (s : SimplexCategoryᵒᵖ) :
    (fdRow I d hpb U r).app s = (insRow P I hpb U r).app s ≫ (rowFd P I d r).app s ≫
      (retrRow P (imgGrading I d) (dI I d U) r).app s := by
  change ((insCoord P I hpb s U Finset.univ).comp ((fdCoord P I d s).comp
    (retrCoord P (imgGrading I d) s (Finset.subset_univ (dI I d U))))).nerveFun r = _
  rw [InternalCoordFunctor.nerveFun_comp, InternalCoordFunctor.nerveFun_comp]
  rfl

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem kmap_fdRow (U : Finset (Fin m)) {r : ℕ} (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I U r))) :
    StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (fdRow I d hpb U r) ptFunctor) z =
      rowRetrQ (imgGrading I d) (dI I d U) r (rowFdQ I d r (rowInsQ I hpb U r z)) := by
  induction z using TopReal.qk_induction with
  | h s p t =>
  change WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigRow P (imgGrading I d) (dI I d U) r)) s
      (ptFunctor.map ((fdRow I d hpb U r).app (op s)) p) t) =
    WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigRow P (imgGrading I d) (dI I d U) r)) s
      (ptFunctor.map ((retrRow P (imgGrading I d) (dI I d U) r).app (op s))
        (ptFunctor.map ((rowFd P I d r).app (op s)) (ptFunctor.map ((insRow P I hpb U r).app (op s)) p))) t)
  rw [fdRow_app, ptFunctor.map_comp, ptFunctor.map_comp]
  rfl

include hVm in
/-- **Pointed May maps on the realized rigid rows**: `(y, g) ↦ (ins retr |F_d| y, (|H_d|(y · P_k, g_k))_k)`. -/
theorem rigidRowReal_fdRow (U : Finset (Fin m)) {r : ℕ} (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I U r))) :
    rigidRowReal B hG (imgGrading I d) hpb (dI I d U) r
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (fdRow I d hpb U r) ptFunctor) z) =
      (fdS B hG I d U (rigidRowReal B hG I hpb U r z).1,
        fun k => hdQ B I d (actQ B hG (show OIS0 B hG I (up U) from (rigidRowReal B hG I hpb U r z).1).1
          (kiPt I (prefixProd (rigidRowReal B hG I hpb U r z).2 k.castSucc))) ((rigidRowReal B hG I hpb U r z).2 k)) := by
  have h := rowReal_rowInsQ_rowRetrQ B (imgGrading I d) hpb (dI I d U) r (rowFdQ I d r (rowInsQ I hpb U r z))
  rw [rowReal_rowFdQ B I d hG hVm, ← kmap_fdRow I d hpb U z] at h
  refine Prod.ext (Subtype.ext ?_) ?_
  · change (rowReal B (imgGrading I d) r (rowInsQ (imgGrading I d) hpb (dI I d U) r _)).1 = _
    exact congrArg Prod.fst h
  · change (rowReal B (imgGrading I d) r (rowInsQ (imgGrading I d) hpb (dI I d U) r _)).2 = _
    exact congrArg Prod.snd h

attribute [local instance] mjGroup

/-- Vertices of realized strings, in `K_I(ℂ)` labels: `y · ℓ(P_i)` is `y · kiPt(P_i)`. -/
theorem vertex_val {S : RigidSubset (Fin (m + 1)) 0} {r : ℕ} (x : OIQS B hG I S) (g : Fin r → Pt (P.KI I).hom)
    (i : Fin (r + 1)) :
    (show OIS0 B hG I S from (realActS B hG I hVm hpt S hWYm hWMm).vertex x (fun k => ptLabHomeo B hG I (g k)) i).1 =
      actQ B hG (show OIS0 B hG I S from x).1 (kiPt I (prefixProd g i)) := by
  change (show OIS0 B hG I S from actS B hG I hpt S x (ContRightAction.pprod (fun k => ptLabHomeo B hG I (g k)) i)).1 = _
  rw [actS_val]
  have e0 := TopReal.pprod_eq_prefixProd (G := MJ B hG I) (fun k => ptLabHomeo B hG I (g k)) i
  have e := TopReal.prefixProd_map (ptLabMulEquiv B hG I).toMonoidHom g i
  change prefixProd (fun k => ptLabHomeo B hG I (g k)) i = ptLabHomeo B hG I (prefixProd g i) at e
  refine (congrArg (actM B hG (show OIS0 B hG I S from x).1) (e0.trans e)).trans ?_
  rfl

/-- **Rows are natural for pointed May maps.** -/
theorem rigidRowLevel_fdRow (U : Finset (Fin m)) (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I U r))) :
    rigidRowLevel B hG (imgGrading I d) hpb (dI I d U) r hVn hpt hWYn hWMn
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (fdRow I d hpb U r) ptFunctor) z) =
      (realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).levelMap r (rigidRowLevel B hG I hpb U r hVm hpt hWYm hWMm z) := by
  set w := rigidRowReal B hG I hpb U r z with hw
  have hF : rigidRowLevel B hG I hpb U r hVm hpt hWYm hWMm z =
      (realActS B hG I hVm hpt (up U) hWYm hWMm).toLevel (w.1, fun k => ptLabHomeo B hG I (w.2 k)) := by
    rw [← ofLevel_rigidRowLevel]
    exact ((realActS B hG I hVm hpt (up U) hWYm hWMm).toLevel_ofLevel _).symm
  have key : (realActS B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).ofLevel
        (rigidRowLevel B hG (imgGrading I d) hpb (dI I d U) r hVn hpt hWYn hWMn
          (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (fdRow I d hpb U r) ptFunctor) z)) =
      (realActS B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).ofLevel
        ((realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).levelMap r (rigidRowLevel B hG I hpb U r hVm hpt hWYm hWMm z)) := by
    rw [hF, TopReal.ofLevel_levelMap_toLevel_gen, ofLevel_rigidRowLevel, rigidRowReal_fdRow B hG I d hVm hpb U z]
    refine Prod.ext ?_ (funext fun k => ?_)
    · change fdS B hG I d U w.1 = fdS B hG I d U ((realActS B hG I hVm hpt (up U) hWYm hWMm).vertex w.1 _ 0)
      rw [TopReal.vertex_zero]
    · change ptLabHomeo B hG (imgGrading I d) _ = hdS B hG I d _ (ptLabHomeo B hG I (w.2 k))
      rw [hdS_eq, Homeomorph.symm_apply_apply, vertex_val B hG I hVm hpt hWYm hWMm]
  have e := congrArg (realActS B hG (imgGrading I d) hVn hpt (up (dI I d U)) hWYn hWMn).toLevel key
  rwa [ContRightAction.toLevel_ofLevel, ContRightAction.toLevel_ofLevel] at e

variable (huM : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ B hG I)))
  (huN : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{0} ({1} : Set (MJ B hG (imgGrading I d))))

set_option maxHeartbeats 2000000 in
/-- **Generic naturality of the leg between two gradings.** -/
theorem rigidRealLeg_naturalG {U : Finset (Fin m)} {U' : Finset (Fin n)}
    (Ψ : SimplicialCoordFunctor (actSimp P I U) (actSimp P (imgGrading I d) U'))
    (Φ : ContArrowFunctor (realActS B hG I hVm hpt (up U) hWYm hWMm).actionCat
      (realActS B hG (imgGrading I d) hVn hpt (up U') hWYn hWMn).actionCat)
    (hrow : ∀ (r : ℕ) (z : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigRow P I U r))),
      rigidRowLevel B hG (imgGrading I d) hpb U' r hVn hpt hWYn hWMn
          (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (rowOfG I Ψ r) ptFunctor) z) =
        Φ.levelMap r (rigidRowLevel B hG I hpb U r hVm hpt hWYm hWMm z))
    (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I U))) :
    rigidRealLeg B hG (imgGrading I d) hpb U' hVn hpt hWYn hWMn huN
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight Ψ.diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map Φ.nerveMap (rigidRealLeg B hG I hpb U hVm hpt hWYm hWMm huM x) := by
  induction x using TopReal.qk_induction with
  | h k p t =>
  have e0 : StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight Ψ.diagHom ptFunctor)
      ((WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigN P I U)) k p t)) =
      (WithGeneratedByTopology.equiv (X := tests.{0})).symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (rigN P (imgGrading I d) U')) k
        (ptFunctor.map ((rowOfG I Ψ k.len).app (op k)) p) t) := rfl
  rw [e0, rigidRealLeg_mk B hG I hpb U hVm hpt hWYm hWMm huM k p t]
  refine (rigidRealLeg_mk B hG (imgGrading I d) hpb U' hVn hpt hWYn hWMn huN k
    (ptFunctor.map ((rowOfG I Ψ k.len).app (op k)) p) t).trans ?_
  exact congrArg (fun G => StableAdams.SimplicialSpaceRealization.mk
      (Z := (realActS B hG (imgGrading I d) hVn hpt (up U') hWYn hWMn).actionCat.internalNerve) k G t)
    (hrow k.len (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk k p t)))

/-- **The leg is natural for pointed May maps** `d`: `Qk(anSO(rigN))` of the rigid lift `fdRigCoord`
(insert basepoints, apply `(F_d, H_d)`, retract to `d_I(U)`) corresponds to the realized pointed May functor
`realFdS`, whose labels `|H_d|` are evaluated at successive realized sources. -/
theorem rigidRealLeg_fd (U : Finset (Fin m)) (x : StableAdams.SimplicialSpaceRealization.Qk (anSO (rigN P I U))) :
    rigidRealLeg B hG (imgGrading I d) hpb (dI I d U) hVn hpt hWYn hWMn huN
        (StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (fdRigCoord P hpb I d U).diagHom ptFunctor) x) =
      StableAdams.SimplicialSpaceRealization.map (realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U).nerveMap
        (rigidRealLeg B hG I hpb U hVm hpt hWYm hWMm huM x) :=
  rigidRealLeg_naturalG B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn hpb huM huN (fdRigCoord P hpb I d U)
    (realFdS B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn U)
    (rigidRowLevel_fdRow B hG I d hVm hVn hpt hWYm hWMm hWYn hWMn hpb U) x

end StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
