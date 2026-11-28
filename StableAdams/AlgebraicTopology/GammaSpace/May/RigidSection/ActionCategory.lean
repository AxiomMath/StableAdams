module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid sections of the forward May category are action categories

Under the value-unit inversion condition, the coordinate homeomorphisms
`gradedObHomeomorph`, `gradedMorHomeomorph` and their structure equations
`gradedMay_actionCategory_iso` restrict, on the rank-`I`, `S`-rigid component, to a continuous
internal functor `rigidMay P n I S ⟶ (gCoord P n I S).actionCat` which is a homeomorphism on objects
and arrows (`mayCoordFunctor`, `obHomeo`, `morHomeo`).
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC Topology

namespace StableAdams.ConnectiveComplexKTheory.Graded

/-! ### Fibres of sigma types -/

section Fib

variable {ι : Type} {Y : ι → Type}

theorem fib_congr {p q : Σ i, Y i} (hpq : p = q) {i : ι} (hp : p.1 = i) (hq : q.1 = i) :
    Sigma.fib p hp = Sigma.fib q hq := by subst hpq; rfl

theorem fib_mk {i : ι} (y : Y i) (h : (⟨i, y⟩ : Σ i, Y i).1 = i) : Sigma.fib ⟨i, y⟩ h = y := rfl

theorem continuous_fib [TopologicalSpace ι] [∀ i, TopologicalSpace (Y i)] {Z : Type}
    [TopologicalSpace Z] {F : Z → Σ i, Y i} (hF : Continuous F) {i : ι} (h : ∀ z, (F z).1 = i) :
    Continuous fun z => Sigma.fib (F z) (h z) := by
  rw [Topology.IsEmbedding.sigmaMk.continuous_iff]
  exact hF.congr fun z => Sigma.eq_mk_fib _ _

end Fib

variable (P : GradedTPC.{0}) (n : ℕ) (I : JJ n → ℕ) (S : RigidSubset (Fin (n + 1)) 0)
  (hV : ∀ (f : JJ n → ℕ) (T : HigherSubsets n), ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))

theorem fib_srcA (p : P.GradedMorTop n) {I : JJ n → ℕ} (h : p.1 = I) (h' : (P.srcA n p).1 = I) :
    Sigma.fib (P.srcA n p) h' = (show _ × _ from Sigma.fib p h).1 := by
  obtain ⟨f, q⟩ := p
  subst h
  rfl

theorem fib_tgtA (p : P.GradedMorTop n) {I : JJ n → ℕ} (h : p.1 = I) (h' : (P.tgtA n p).1 = I) :
    Sigma.fib (P.tgtA n p) h' = P.tgtC I (Sigma.fib p h) := by
  obtain ⟨f, q⟩ := p
  subst h
  rfl

theorem fib_identA (o : P.GradedObTop n) {I : JJ n → ℕ} (h : o.1 = I) (h' : (P.identA n o).1 = I) :
    Sigma.fib (P.identA n o) h' = (show P.MorPiece I from (Sigma.fib o h, (1 : MP P n I))) := by
  obtain ⟨f, q⟩ := o
  subst h
  rfl

theorem fib_compA (p q : P.GradedMorTop n) (e : q.1 = p.1) {I : JJ n → ℕ} (h : p.1 = I)
    (h' : (P.compA n p q e).1 = I) :
    Sigma.fib (P.compA n p q e) h' = (show P.MorPiece I from ((show _ × _ from Sigma.fib p h).1,
      (show MP P n I from (show _ × _ from Sigma.fib p h).2) *
        (show MP P n I from (show _ × _ from Sigma.fib q (e.trans h)).2))) := by
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  simp only at e h
  subst h e
  rfl

/-! ### Objects -/

variable {P n I S}

theorem oc_rank (a : MayTop P.toContPermCat (Fin (n + 1)) 0) (ha : RigidOb P n I S a) :
    (P.gradedObHomeomorph n hV a).1 = I :=
  (funext fun _ => rfl : (P.gradedObHomeomorph n hV a).1 = P.rank n a).trans ha.1

theorem oc_point (a : MayTop P.toContPermCat (Fin (n + 1)) 0) (t : JJ n) :
    (⟨(P.gradedObHomeomorph n hV a).1 t,
        (show ∀ t, P.X ((P.gradedObHomeomorph n hV a).1 t) from
          (show _ × _ from (P.gradedObHomeomorph n hV a).2).1) t⟩ : Σ i, P.X i) =
      P.obEquiv ((show MayObj P.toPermCat (Fin (n + 1)) 0 from a).ob (single t)) := rfl

theorem rigidY_fib (a : MayTop P.toContPermCat (Fin (n + 1)) 0) (ha : RigidOb P n I S a) :
    RigidY P n I S (Sigma.fib (P.gradedObHomeomorph n hV a) (oc_rank hV a ha)) := fun t ht => by
  have h1 := sigma_fib_point (P := P) (P.gradedObHomeomorph n hV a) (oc_rank hV a ha) t
  rw [oc_point, ha.2 t ht] at h1
  exact eq_of_heq (Sigma.mk.inj_iff.1 h1).2

/-- The coordinates of a rigid May object. -/
def obC (a : rigidSet P n I S) : {y : YP P n I // RigidY P n I S y} :=
  ⟨Sigma.fib (P.gradedObHomeomorph n hV a.1) (oc_rank hV a.1 a.2), rigidY_fib hV a.1 a.2⟩

theorem rigidOb_symm (y : {y : YP P n I // RigidY P n I S y}) :
    RigidOb P n I S ((P.gradedObHomeomorph n hV).symm ⟨I, y.1⟩) := by
  have h := (P.gradedObHomeomorph n hV).apply_symm_apply ⟨I, y.1⟩
  refine ⟨(funext fun _ => rfl : P.rank n _ = (P.gradedObHomeomorph n hV _).1).trans
    (congrArg Sigma.fst h), fun t ht => ?_⟩
  rw [← oc_point hV]
  have e : ∀ p : P.GradedObTop n, p = ⟨I, y.1⟩ →
      (⟨p.1 t, (show ∀ t, P.X (p.1 t) from (show _ × _ from p.2).1) t⟩ : Σ i, P.X i) =
        ⟨I t, P.pt (I t)⟩ := by
    rintro p rfl
    change (⟨I t, yx P n I y.1 t⟩ : Σ i, P.X i) = _
    rw [y.2 t ht]
  exact e _ h

/-- The rigid May object with coordinates `y`. -/
def obInv (y : {y : YP P n I // RigidY P n I S y}) : rigidSet P n I S :=
  ⟨(P.gradedObHomeomorph n hV).symm ⟨I, y.1⟩, rigidOb_symm hV y⟩

theorem obC_obInv (y : {y : YP P n I // RigidY P n I S y}) : obC hV (obInv hV y) = y := by
  apply Subtype.ext
  change Sigma.fib (P.gradedObHomeomorph n hV ((P.gradedObHomeomorph n hV).symm ⟨I, y.1⟩)) _ = y.1
  exact (fib_congr ((P.gradedObHomeomorph n hV).apply_symm_apply _) _ rfl).trans (fib_mk _ _)

theorem obInv_obC (a : rigidSet P n I S) : obInv hV (obC hV a) = a := by
  apply Subtype.ext
  change (P.gradedObHomeomorph n hV).symm ⟨I, Sigma.fib (P.gradedObHomeomorph n hV a.1) _⟩ = a.1
  exact ((P.gradedObHomeomorph n hV).symm_apply_eq).2 (Sigma.eq_mk_fib _ _).symm

theorem continuous_obC : Continuous (obC hV (P := P) (n := n) (I := I) (S := S)) :=
  (continuous_fib ((P.gradedObHomeomorph n hV).continuous.comp continuous_subtype_val)
    fun a => oc_rank hV a.1 a.2).subtype_mk _

theorem continuous_obInv : Continuous (obInv hV (P := P) (n := n) (I := I) (S := S)) :=
  ((P.gradedObHomeomorph n hV).symm.continuous.comp
    (continuous_sigmaMk.comp continuous_subtype_val)).subtype_mk _

/-- **The object homeomorphism** `Ob 𝒜_I^S(𝐧) ≃ₜ (X^I ×_k G_I^+)_S`, k-ified on both sides. -/
def obHomeo : KSpace (rigidSet P n I S) ≃ₜ YS P n I S where
  toFun a := obC hV (show rigidSet P n I S from a)
  invFun y := obInv hV (show {y : YP P n I // RigidY P n I S y} from y)
  left_inv a := obInv_obC hV a
  right_inv y := obC_obInv hV y
  continuous_toFun := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨_, continuous_obC hV⟩
  continuous_invFun := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨_, continuous_obInv hV⟩

/-! ### Arrows -/

theorem mc_src (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    P.gradedObHomeomorph n hV f.src = P.srcA n (P.gradedMorHomeomorph n hV f) :=
  (GradedTPC.gradedMay_actionCategory_iso (P := P) (n := n) hV).1 f

theorem mc_tgt (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    P.gradedObHomeomorph n hV f.tgt = P.tgtA n (P.gradedMorHomeomorph n hV f) :=
  (GradedTPC.gradedMay_actionCategory_iso (P := P) (n := n) hV).2.1 f

theorem mc_rank (f : MayArr P.toPermCat (Fin (n + 1)) 0) (hs : RigidOb P n I S f.src) :
    (P.gradedMorHomeomorph n hV f).1 = I :=
  (congrArg Sigma.fst (mc_src hV f)).symm.trans (oc_rank hV _ hs)

/-- The label coordinates `(g, k)` of a rigid arrow. -/
def labC (f : subMor (mayCat P n) (rigidSet P n I S)) : MP P n I :=
  (show _ × _ from Sigma.fib (P.gradedMorHomeomorph n hV f.1) (mc_rank hV f.1 f.2.1)).2

/-- The source of a rigid arrow, as a rigid object. -/
def srcR (f : subMor (mayCat P n) (rigidSet P n I S)) : rigidSet P n I S := ⟨f.1.src, f.2.1⟩

theorem fib_mc_fst (f : subMor (mayCat P n) (rigidSet P n I S)) :
    (show _ × _ from Sigma.fib (P.gradedMorHomeomorph n hV f.1) (mc_rank hV f.1 f.2.1)).1 =
      (obC hV (srcR f)).1 :=
  ((fib_srcA (P := P) (n := n) _ (mc_rank hV f.1 f.2.1) (mc_rank hV f.1 f.2.1)).symm.trans
    (fib_congr (mc_src hV f.1).symm _ _))

/-- The coordinates of a rigid arrow. -/
def morC (f : subMor (mayCat P n) (rigidSet P n I S)) : YS P n I S × MP P n I :=
  (obC hV (srcR f), labC hV f)

theorem rigidOb_src_symm (p : {y : YP P n I // RigidY P n I S y} × MP P n I) :
    RigidOb P n I S ((P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩).src := by
  have h : P.gradedObHomeomorph n hV
      ((P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩).src = ⟨I, p.1.1⟩ :=
    (mc_src hV _).trans (congrArg (P.srcA n) ((P.gradedMorHomeomorph n hV).apply_symm_apply _))
  have e := (P.gradedObHomeomorph n hV).symm_apply_eq.2 h.symm
  rw [← e]
  exact rigidOb_symm hV p.1

theorem rigidOb_tgt_symm (hpt : PointedLabels P) (p : {y : YP P n I // RigidY P n I S y} × MP P n I) :
    RigidOb P n I S ((P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩).tgt := by
  have h : P.gradedObHomeomorph n hV
      ((P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩).tgt =
        ⟨I, P.tgtC I (show P.MorPiece I from (p.1.1, p.2))⟩ :=
    (mc_tgt hV _).trans (congrArg (P.tgtA n) ((P.gradedMorHomeomorph n hV).apply_symm_apply _))
  have e := (P.gradedObHomeomorph n hV).symm_apply_eq.2 h.symm
  rw [← e]
  exact rigidOb_symm hV ⟨_, rigidY_tgtC P n I S hpt _ p.1.2 p.2⟩

variable (hpt : PointedLabels P)

/-- The rigid arrow with coordinates `(y, g, k)`. -/
def morInv (p : {y : YP P n I // RigidY P n I S y} × MP P n I) :
    subMor (mayCat P n) (rigidSet P n I S) :=
  ⟨(P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩,
    rigidOb_src_symm hV p, rigidOb_tgt_symm hV hpt p⟩

theorem morC_morInv (p : {y : YP P n I // RigidY P n I S y} × MP P n I) :
    morC hV (morInv hV hpt p) = p := by
  have hm := (P.gradedMorHomeomorph n hV).apply_symm_apply
    (⟨I, show P.MorPiece I from (p.1.1, p.2)⟩ : P.GradedMorTop n)
  refine Prod.ext (Subtype.ext ?_) ?_
  · change Sigma.fib (P.gradedObHomeomorph n hV
      ((P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩).src) _ = p.1.1
    exact (fib_congr ((mc_src hV _).trans (congrArg (P.srcA n) hm)) _ rfl).trans rfl
  · change (show _ × _ from Sigma.fib (P.gradedMorHomeomorph n hV
      ((P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (p.1.1, p.2)⟩)) _).2 = p.2
    exact congrArg (fun q : P.MorPiece I => (show _ × _ from q).2)
      ((fib_congr hm _ rfl).trans (fib_mk _ _))

theorem morInv_morC (f : subMor (mayCat P n) (rigidSet P n I S)) :
    morInv hV hpt (morC hV f) = f := by
  apply Subtype.ext
  change (P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from ((obC hV (srcR f)).1, labC hV f)⟩ = f.1
  refine (P.gradedMorHomeomorph n hV).symm_apply_eq.2 ?_
  refine Eq.trans ?_ (Sigma.eq_mk_fib (P.gradedMorHomeomorph n hV f.1) (mc_rank hV f.1 f.2.1)).symm
  congr 1
  exact Prod.ext (fib_mc_fst hV f).symm rfl

theorem continuous_srcR :
    Continuous (srcR (P := P) (n := n) (I := I) (S := S)) :=
  ((mayCat P n).continuous_src.comp continuous_subtype_val).subtype_mk _

theorem continuous_labC : Continuous (labC hV (P := P) (n := n) (I := I) (S := S)) :=
  continuous_kprod_snd.comp (continuous_fib ((P.gradedMorHomeomorph n hV).continuous.comp
    continuous_subtype_val) fun f => mc_rank hV f.1 f.2.1)

/-- **The arrow homeomorphism** `Mor 𝒜_I^S(𝐧) ≃ₜ (X^I ×_k G_I^+)_S ×_k G_I`. -/
def morHomeo : KSpace (subMor (mayCat P n) (rigidSet P n I S)) ≃ₜ KSpace (YS P n I S × MP P n I) where
  toFun f := (show YS P n I S × MP P n I from morC hV (show subMor (mayCat P n) (rigidSet P n I S) from f))
  invFun p := (show subMor (mayCat P n) (rigidSet P n I S) from
    morInv hV hpt ((show {y : YP P n I // RigidY P n I S y} from (show YS P n I S × MP P n I from p).1),
      (show YS P n I S × MP P n I from p).2))
  left_inv f := morInv_morC hV hpt f
  right_inv p := morC_morInv hV hpt _
  continuous_toFun := by
    have c1 : Continuous fun f : KSpace (subMor (mayCat P n) (rigidSet P n I S)) =>
        (show YS P n I S from obC hV (srcR (show subMor (mayCat P n) (rigidSet P n I S) from f))) :=
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (subMor (mayCat P n) (rigidSet P n I S)))
        {y : YP P n I // RigidY P n I S y} _).1
        ((continuous_obC hV).comp (continuous_srcR.comp continuous_kspace_val))
    have c2 : Continuous fun f : KSpace (subMor (mayCat P n) (rigidSet P n I S)) =>
        labC hV (show subMor (mayCat P n) (rigidSet P n I S) from f) :=
      (continuous_labC hV).comp continuous_kspace_val
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (subMor (mayCat P n) (rigidSet P n I S)))
      (YS P n I S × MP P n I) _).1 (c1.prodMk c2)
  continuous_invFun := by
    have k1 : Continuous fun p : KSpace (YS P n I S × MP P n I) =>
        (show {y : YP P n I // RigidY P n I S y} from (show YS P n I S × MP P n I from p).1).1 :=
      continuous_subtype_val.comp ((continuous_kspace_val (Y :=
        {y : YP P n I // RigidY P n I S y})).comp (continuous_fst.comp
          (continuous_kspace_val (Y := YS P n I S × MP P n I))))
    have k2 : Continuous fun p : KSpace (YS P n I S × MP P n I) =>
        (show YS P n I S × MP P n I from p).2 :=
      continuous_snd.comp (continuous_kspace_val (Y := YS P n I S × MP P n I))
    have c0 : Continuous fun p : KSpace (YS P n I S × MP P n I) =>
        (show P.MorPiece I from ((show {y : YP P n I // RigidY P n I S y} from
          (show YS P n I S × MP P n I from p).1).1, (show YS P n I S × MP P n I from p).2)) :=
      continuous_toKProd _ k1 k2
    have c1 := ((P.gradedMorHomeomorph n hV).symm.continuous.comp (continuous_sigmaMk.comp c0)).subtype_mk
      (fun p => (morInv hV hpt ((show {y : YP P n I // RigidY P n I S y} from
        (show YS P n I S × MP P n I from p).1), (show YS P n I S × MP P n I from p).2)).2)
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (YS P n I S × MP P n I))
      (subMor (mayCat P n) (rigidSet P n I S)) _).1 c1

variable (hWY : IsWeakHausdorff (YP P n I)) (hWM : IsWeakHausdorff (MP P n I))

theorem tgt_law (f : subMor (mayCat P n) (rigidSet P n I S)) :
    gAct P n I S hpt (obC hV (srcR f)) (labC hV f) = obC hV ⟨f.1.tgt, f.2.2⟩ := by
  apply Subtype.ext
  change P.tgtC I (show P.MorPiece I from ((obC hV (srcR f)).1, labC hV f)) =
    Sigma.fib (P.gradedObHomeomorph n hV f.1.tgt) _
  refine Eq.symm ((fib_congr (mc_tgt hV f.1) _ (mc_rank hV f.1 f.2.1)).trans
    ((fib_tgtA (P := P) (n := n) _ (mc_rank hV f.1 f.2.1) _).trans ?_))
  have e : Sigma.fib (P.gradedMorHomeomorph n hV f.1) (mc_rank hV f.1 f.2.1) =
      (show P.MorPiece I from ((obC hV (srcR f)).1, labC hV f)) :=
    Prod.ext (fib_mc_fst hV f) rfl
  exact congrArg (P.tgtC I) e

theorem labC_ident (a : rigidSet P n I S) :
    labC hV (⟨MayArr.ident a.1, ident_mem (mayCat P n) _ a⟩ : subMor (mayCat P n) (rigidSet P n I S)) = 1 := by
  change (show _ × _ from Sigma.fib (P.gradedMorHomeomorph n hV (MayArr.ident a.1)) _).2 = 1
  exact congrArg (fun q : P.MorPiece I => (show _ × _ from q).2)
    ((fib_congr ((GradedTPC.gradedMay_actionCategory_iso (P := P) (n := n) hV).2.2.1 a.1) _
      (oc_rank hV a.1 a.2)).trans (fib_identA (P := P) (n := n) _ (oc_rank hV a.1 a.2) _))

theorem labC_comp (f g : subMor (mayCat P n) (rigidSet P n I S)) (h : f.1.tgt = g.1.src) :
    labC hV (⟨MayArr.comp f.1 g.1 h, comp_mem (mayCat P n) _ f g h⟩ :
      subMor (mayCat P n) (rigidSet P n I S)) = labC hV f * labC hV g := by
  change (show _ × _ from Sigma.fib (P.gradedMorHomeomorph n hV (MayArr.comp f.1 g.1 h)) _).2 = _
  exact congrArg (fun q : P.MorPiece I => (show _ × _ from q).2)
    ((fib_congr ((GradedTPC.gradedMay_actionCategory_iso (P := P) (n := n) hV).2.2.2 f.1 g.1 h) _
      (mc_rank hV f.1 f.2.1)).trans (fib_compA (P := P) (n := n) _ _ _ (mc_rank hV f.1 f.2.1) _))

/-- **The coordinate functor** `𝒜_I^S(𝐧) ⟶ (X_S^I ×_k G_I^+) ⋊ G_I`. -/
def mayCoordFunctor :
    ContArrowFunctor (rigidMay P n I S) (gCoord P n I S hpt hWY hWM).actionCat where
  obMap := obHomeo hV
  morMap := morHomeo hV hpt
  continuous_obMap := (obHomeo hV).continuous
  continuous_morMap := (morHomeo hV hpt).continuous
  src_morMap _ := rfl
  tgt_morMap f := tgt_law hV hpt f
  morMap_ident a := by
    change (show YS P n I S × MP P n I from
      morC hV (⟨MayArr.ident (show rigidSet P n I S from a).1, _⟩ : subMor _ _)) =
        (obC hV (show rigidSet P n I S from a), 1)
    refine Prod.ext (congrArg (obC hV) (Subtype.ext rfl)) (labC_ident hV _)
  morMap_comp f g h := by
    change (show YS P n I S × MP P n I from morC hV (⟨MayArr.comp (show subMor _ _ from f).1
      (show subMor _ _ from g).1 _, _⟩ : subMor _ _)) =
        ((morC hV (show subMor _ _ from f)).1,
          (morC hV (show subMor _ _ from f)).2 * (morC hV (show subMor _ _ from g)).2)
    exact Prod.ext rfl (labC_comp hV _ _ _)

end StableAdams.ConnectiveComplexKTheory.Graded
