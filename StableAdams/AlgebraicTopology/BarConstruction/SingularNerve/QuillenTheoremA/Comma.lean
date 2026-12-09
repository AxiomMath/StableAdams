module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Columns
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.FullSubcategory
public import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
public import StableAdams.Topology.Algebra.Monoid.UnitsTopology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The internal comma category `b ↓ Φ`

For a continuous internal functor `Φ : A → B` and an object `b` of `B`, **`commaCat Φ b`** has

* objects `(a, u)` with `u : b → Φ a`,
* arrows `(h, u) : (src h, u) → (tgt h, u ≫ Φ h)`,

with the k-ified subspace topologies of `Ob A × Mor B` and `Mor A × Mor B`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification Topology

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

open StableAdams.ConnectiveComplexKTheory.Graded

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (b : B.Ob)

/-- Objects of the comma category. -/
def CObj : Set (A.Ob × B.Mor) := {p | B.src p.2 = b ∧ B.tgt p.2 = Φ.obMap p.1}

/-- Arrows of the comma category. -/
def CMor : Set (A.Mor × B.Mor) := {q | B.src q.2 = b ∧ B.tgt q.2 = Φ.obMap (A.src q.1)}

variable {Φ b}

theorem cmor_tgt_ok (q : CMor Φ b) : B.tgt q.1.2 = B.src (Φ.morMap q.1.1) :=
  q.2.2.trans (Φ.src_morMap _).symm

/-- The target of an arrow. -/
def cTgtMor (q : CMor Φ b) : B.Mor := B.comp q.1.2 (Φ.morMap q.1.1) (cmor_tgt_ok q)

theorem cTgt_mem (q : CMor Φ b) : (A.tgt q.1.1, cTgtMor q) ∈ CObj Φ b :=
  ⟨(B.src_comp _ _ _).trans q.2.1, (B.tgt_comp _ _ _).trans (Φ.tgt_morMap _)⟩

theorem cSrc_mem (q : CMor Φ b) : (A.src q.1.1, q.1.2) ∈ CObj Φ b := q.2

theorem cId_mem (p : CObj Φ b) : (A.ident p.1.1, p.1.2) ∈ CMor Φ b :=
  ⟨p.2.1, p.2.2.trans (congrArg Φ.obMap (A.src_ident _).symm)⟩

theorem cComp_ok (q q' : CMor Φ b) (h : (⟨(A.tgt q.1.1, cTgtMor q), cTgt_mem q⟩ : CObj Φ b) =
    ⟨(A.src q'.1.1, q'.1.2), cSrc_mem q'⟩) : A.tgt q.1.1 = A.src q'.1.1 :=
  congrArg (fun p : CObj Φ b => p.1.1) h

theorem cComp_mem (q q' : CMor Φ b) (h : A.tgt q.1.1 = A.src q'.1.1) :
    (A.comp q.1.1 q'.1.1 h, q.1.2) ∈ CMor Φ b :=
  ⟨q.2.1, q.2.2.trans (congrArg Φ.obMap (A.src_comp _ _ _).symm)⟩

theorem toK {X Y : Type} [TopologicalSpace X] [UCompactlyGeneratedSpace.{0} X] [TopologicalSpace Y] {f : X → Y}
    (hf : Continuous f) : Continuous fun x => (show KSpace Y from f x) :=
  (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff X Y f).1 hf

theorem tgt_comp_eq (q q' : CMor Φ b) (h : (⟨(A.tgt q.1.1, cTgtMor q), cTgt_mem q⟩ : CObj Φ b) =
    ⟨(A.src q'.1.1, q'.1.2), cSrc_mem q'⟩) : q'.1.2 = cTgtMor q :=
  (congrArg (fun p : CObj Φ b => p.1.2) h).symm

theorem tgt_comp_aux (q q' : CMor Φ b) (h : (⟨(A.tgt q.1.1, cTgtMor q), cTgt_mem q⟩ : CObj Φ b) =
    ⟨(A.src q'.1.1, q'.1.2), cSrc_mem q'⟩) (hA : A.tgt q.1.1 = A.src q'.1.1) (hp) :
    B.comp q.1.2 (Φ.morMap (A.comp q.1.1 q'.1.1 hA)) hp = cTgtMor q' := by
  unfold cTgtMor
  rw [comp_congr' (tgt_comp_eq q q' h) rfl _ ((B.tgt_comp _ _ _).trans
    ((Φ.tgt_morMap _).trans ((congrArg Φ.obMap hA).trans (Φ.src_morMap _).symm)))]
  unfold cTgtMor
  rw [comp_congr' rfl (Φ.morMap_comp _ _ _) _ (by rw [B.src_comp]; exact cmor_tgt_ok _)]
  exact (comp_assoc' _ _ _ _ _ _ _).symm

instance (X : Type) [TopologicalSpace X] : UCompactlyGeneratedSpace.{0} (KSpace X) :=
  StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated X

variable (Φ b)

/-- **The internal comma category `b ↓ Φ`.** -/
def commaCat : ContArrowCat.{0} where
  Ob := KSpace (CObj Φ b)
  Mor := KSpace (CMor Φ b)
  src q := (⟨(A.src (show CMor Φ b from q).1.1, (show CMor Φ b from q).1.2), cSrc_mem _⟩ : CObj Φ b)
  tgt q := (⟨(A.tgt (show CMor Φ b from q).1.1, cTgtMor (show CMor Φ b from q)), cTgt_mem _⟩ : CObj Φ b)
  ident p := (⟨(A.ident (show CObj Φ b from p).1.1, (show CObj Φ b from p).1.2), cId_mem _⟩ : CMor Φ b)
  comp q q' h := (⟨(A.comp (show CMor Φ b from q).1.1 (show CMor Φ b from q').1.1 (cComp_ok _ _ h),
      (show CMor Φ b from q).1.2), cComp_mem _ _ _⟩ : CMor Φ b)
  src_ident p := Subtype.ext (Prod.ext (A.src_ident _) rfl)
  tgt_ident p := Subtype.ext (Prod.ext (A.tgt_ident _) (by
    change B.comp _ (Φ.morMap (A.ident _)) _ = _
    rw [comp_congr' rfl (Φ.morMap_ident _) _ ((show CObj Φ b from p).2.2.trans (B.src_ident _).symm)]
    exact comp_ident' _ _ (show CObj Φ b from p).2.2 _))
  src_comp q q' h := Subtype.ext (Prod.ext (A.src_comp _ _ _) rfl)
  tgt_comp q q' h := Subtype.ext (Prod.ext (A.tgt_comp _ _ _)
    (tgt_comp_aux (show CMor Φ b from q) (show CMor Φ b from q') h _ _))
  ident_comp q := Subtype.ext (Prod.ext (A.ident_comp _) rfl)
  comp_ident q := Subtype.ext (Prod.ext (A.comp_ident _) rfl)
  assoc q q' q'' h₁ h₂ := Subtype.ext (Prod.ext (A.assoc _ _ _ _ _) rfl)
  topOb := inferInstanceAs (TopologicalSpace (KSpace (CObj Φ b)))
  topMor := inferInstanceAs (TopologicalSpace (KSpace (CMor Φ b)))
  cgOb := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace (CObj Φ b)))
  cgMor := inferInstanceAs (UCompactlyGeneratedSpace.{0} (KSpace (CMor Φ b)))
  whOb := isWeakHausdorff_kspace (isWeakHausdorff_subtype (A.whOb.prod B.whMor) _)
  whMor := isWeakHausdorff_kspace (isWeakHausdorff_subtype (A.whMor.prod B.whMor) _)
  continuous_src := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
    ⟨fun q : CMor Φ b => (⟨(A.src q.1.1, q.1.2), cSrc_mem q⟩ : CObj Φ b),
      ((A.continuous_src.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  continuous_tgt := by
    let BPB := {q : B.Mor × B.Mor // B.tgt q.1 = B.src q.2}
    let ι : CMor Φ b → BPB := fun q => ⟨(q.1.2, Φ.morMap q.1.1), cmor_tgt_ok q⟩
    have hι0 : Continuous ι := ((continuous_snd.comp continuous_subtype_val).prodMk
      (Φ.continuous_morMap.comp (continuous_fst.comp continuous_subtype_val))).subtype_mk _
    have hι := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨ι, hι0⟩
    have hF : @Continuous (CMor Φ b) B.Mor (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b)) _
        (fun q => B.comp (ι q).1.1 (ι q).1.2 (ι q).2) :=
      @Continuous.comp (CMor Φ b) BPB B.Mor (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b))
        (TopologicalSpace.compactlyGenerated.{0} BPB) _ ι (fun q => B.comp q.1.1 q.1.2 q.2)
        B.continuous_comp hι
    have h1 : @Continuous (CMor Φ b) A.Ob (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b)) _
        (fun q => A.tgt q.1.1) :=
      @Continuous.comp (CMor Φ b) (CMor Φ b) A.Ob (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b))
        instTopologicalSpaceSubtype _ id (fun q => A.tgt q.1.1)
        (A.continuous_tgt.comp (continuous_fst.comp continuous_subtype_val))
        (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit (CMor Φ b))
    have hG : @Continuous (CMor Φ b) (CObj Φ b) (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b)) _
        (fun q => (⟨(A.tgt q.1.1, cTgtMor q), cTgt_mem q⟩ : CObj Φ b)) :=
      @Continuous.subtype_mk (A.Ob × B.Mor) (CMor Φ b) _ (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b)) _ _
        (@Continuous.prodMk A.Ob B.Mor (CMor Φ b) _ _ (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b)) _ _ h1 hF) _
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (CMor Φ b) (CObj Φ b)
      (TopologicalSpace.compactlyGenerated.{0} (CMor Φ b)) _
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated (CMor Φ b)) _).1 hG
  continuous_ident := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous
    ⟨fun p : CObj Φ b => (⟨(A.ident p.1.1, p.1.2), cId_mem p⟩ : CMor Φ b),
      ((A.continuous_ident.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  continuous_comp := by
    let Dom := {p : KSpace (CMor Φ b) × KSpace (CMor Φ b) //
      (⟨(A.tgt (show CMor Φ b from p.1).1.1, cTgtMor (show CMor Φ b from p.1)), cTgt_mem _⟩ : CObj Φ b) =
        ⟨(A.src (show CMor Φ b from p.2).1.1, (show CMor Φ b from p.2).1.2), cSrc_mem _⟩}
    let APB := {q : A.Mor × A.Mor // A.tgt q.1 = A.src q.2}
    have hv : Continuous fun q : KSpace (CMor Φ b) => (show CMor Φ b from q) := continuous_kspace_val
    let ι : Dom → APB := fun p => ⟨((show CMor Φ b from p.1.1).1.1, (show CMor Φ b from p.1.2).1.1),
      cComp_ok _ _ p.2⟩
    have hι0 : Continuous ι := by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk ?_ ?_
      · exact continuous_fst.comp (continuous_subtype_val.comp (hv.comp (continuous_fst.comp continuous_subtype_val)))
      · exact continuous_fst.comp (continuous_subtype_val.comp (hv.comp (continuous_snd.comp continuous_subtype_val)))
    have hι := StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_map_continuous.{0, 0} ⟨ι, hι0⟩
    have hF : @Continuous Dom A.Mor (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => A.comp (ι p).1.1 (ι p).1.2 (ι p).2) :=
      @Continuous.comp Dom APB A.Mor (TopologicalSpace.compactlyGenerated.{0} Dom)
        (TopologicalSpace.compactlyGenerated.{0} APB) _ ι (fun q => A.comp q.1.1 q.1.2 q.2)
        A.continuous_comp hι
    have h3p : Continuous fun p : Dom => (show CMor Φ b from p.1.1).1.2 :=
      continuous_snd.comp (continuous_subtype_val.comp (hv.comp (continuous_fst.comp continuous_subtype_val)))
    have h3 : @Continuous Dom B.Mor (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => (show CMor Φ b from p.1.1).1.2) :=
      @Continuous.comp Dom Dom B.Mor (TopologicalSpace.compactlyGenerated.{0} Dom) instTopologicalSpaceSubtype _
        id (fun p : Dom => (show CMor Φ b from p.1.1).1.2) h3p (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_counit Dom)
    have hG : @Continuous Dom (CMor Φ b) (TopologicalSpace.compactlyGenerated.{0} Dom) _
        (fun p => (⟨(A.comp (ι p).1.1 (ι p).1.2 (ι p).2, (show CMor Φ b from p.1.1).1.2),
          cComp_mem _ _ _⟩ : CMor Φ b)) :=
      @Continuous.subtype_mk (A.Mor × B.Mor) Dom _ (TopologicalSpace.compactlyGenerated.{0} Dom) _ _
        (@Continuous.prodMk A.Mor B.Mor Dom _ _ (TopologicalSpace.compactlyGenerated.{0} Dom) _ _ hF h3) _
    exact (@StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff Dom (CMor Φ b)
      (TopologicalSpace.compactlyGenerated.{0} Dom) _
      (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_generated Dom) _).1 hG

/-! ### The forgetful functor and the arrows of a comma string -/

/-- **The forgetful functor** `b ↓ Φ → A`. -/
def commaForget : ContArrowFunctor (commaCat Φ b) A where
  obMap p := (show CObj Φ b from p).1.1
  morMap q := (show CMor Φ b from q).1.1
  continuous_obMap := continuous_fst.comp (continuous_subtype_val.comp
    (continuous_kspace_val (Y := CObj Φ b)))
  continuous_morMap := continuous_fst.comp (continuous_subtype_val.comp
    (continuous_kspace_val (Y := CMor Φ b)))
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

variable {Φ b}

/-- The connecting arrow of an object of the comma category. -/
def cU (p : (commaCat Φ b).Ob) : B.Mor := (show CObj Φ b from p).1.2

theorem cU_src (p : (commaCat Φ b).Ob) : B.src (cU p) = b := (show CObj Φ b from p).2.1

theorem cU_tgt (p : (commaCat Φ b).Ob) : B.tgt (cU p) = Φ.obMap ((commaForget Φ b).obMap p) :=
  (show CObj Φ b from p).2.2

/-- **Every connecting arrow of a comma string is the first one followed by `Φ` of the string.** -/
theorem cU_string {n : ℕ} (c : (commaCat Φ b).Level n) (i : Fin (n + 1)) (hp) :
    cU (c.obj i) = B.comp (cU (c.obj 0))
      (Φ.morMap (ContArrowCat.arr ((commaForget Φ b).levelMap n c) 0 i (Fin.zero_le _))) hp := by
  let F := c.map (homOfLE (Fin.zero_le i))
  have h1 : (commaCat Φ b).src F.val = c.obj 0 := F.src_eq
  have h2 : (commaCat Φ b).tgt F.val = c.obj i := F.tgt_eq
  have e1 : (show CMor Φ b from F.val).1.2 = cU (c.obj 0) := congrArg (fun p => cU p) h1
  have e2 : cTgtMor (show CMor Φ b from F.val) = cU (c.obj i) := congrArg (fun p => cU p) h2
  rw [← e2]
  exact comp_congr' e1 rfl _ _

/-! ### Comma strings as points of the comma nerve -/

theorem sigma0_eq' {n : ℕ} {w : WPt Φ 0 n} (h : (w.σ.obj 0 : B.Ob) = b) : w.σ = B.constString b 0 := by
  rw [← h]; exact ComposableArrows.ext₀ rfl

theorem level_ext {C : ContArrowCat.{0}} {n : ℕ} {F G : C.Level n} (hobj : ∀ i, (F.obj i : C.Ob) = G.obj i)
    (hmap : ∀ (i : ℕ) (hi : i < n), ContArrowCat.arr F ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.le_def]) =
      ContArrowCat.arr G ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (by simp [Fin.le_def])) : F = G :=
  ContArrowCat.coords_injective C n (Prod.ext (funext hobj) (funext fun (i : Fin n) => hmap i.1 i.2))

section Str

variable {n : ℕ}

theorem wu_ok (w : WPt Φ 0 n) (i : Fin (n + 1)) :
    B.tgt w.u = B.src (Φ.morMap (ContArrowCat.arr w.τ 0 i (Fin.zero_le _))) :=
  w.ht.trans ((Φ.src_morMap _).trans (congrArg Φ.obMap (src_arr _ _))).symm

/-- The `i`-th connecting arrow of a point. -/
def wUi (w : WPt Φ 0 n) (i : Fin (n + 1)) : B.Mor :=
  B.comp w.u (Φ.morMap (ContArrowCat.arr w.τ 0 i (Fin.zero_le _))) (wu_ok w i)

theorem wUi_src (w : WPt Φ 0 n) (hb : (w.σ.obj 0 : B.Ob) = b) (i : Fin (n + 1)) : B.src (wUi w i) = b :=
  (B.src_comp _ _ _).trans (w.hs.trans hb)

theorem wUi_tgt (w : WPt Φ 0 n) (i : Fin (n + 1)) : B.tgt (wUi w i) = Φ.obMap (w.τ.obj i : A.Ob) :=
  (B.tgt_comp _ _ _).trans ((Φ.tgt_morMap _).trans (congrArg Φ.obMap (tgt_arr _ _)))

/-- The objects of the comma string of a point. -/
def cObjOf (w : WPt Φ 0 n) (hb : (w.σ.obj 0 : B.Ob) = b) (i : Fin (n + 1)) : (commaCat Φ b).Ob :=
  (⟨((w.τ.obj i : A.Ob), wUi w i), wUi_src w hb i, wUi_tgt w i⟩ : CObj Φ b)

/-- The arrows of the comma string of a point. -/
def cMorOf (w : WPt Φ 0 n) (hb : (w.σ.obj 0 : B.Ob) = b) (i j : Fin (n + 1)) (h : i ≤ j) :
    (commaCat Φ b).Mor :=
  (⟨(ContArrowCat.arr w.τ i j h, wUi w i), wUi_src w hb i,
    (wUi_tgt w i).trans (congrArg Φ.obMap (src_arr _ _).symm)⟩ : CMor Φ b)

theorem wUi_comp (w : WPt Φ 0 n) (i j : Fin (n + 1)) (h : i ≤ j) (hp) :
    B.comp (wUi w i) (Φ.morMap (ContArrowCat.arr w.τ i j h)) hp = wUi w j := by
  unfold wUi
  have hA : A.tgt (ContArrowCat.arr w.τ 0 i (Fin.zero_le _)) = A.src (ContArrowCat.arr w.τ i j h) :=
    (tgt_arr _ _).trans (src_arr _ _).symm
  have h' : B.tgt (Φ.morMap (ContArrowCat.arr w.τ 0 i (Fin.zero_le _))) =
      B.src (Φ.morMap (ContArrowCat.arr w.τ i j h)) :=
    (Φ.tgt_morMap _).trans ((congrArg Φ.obMap hA).trans (Φ.src_morMap _).symm)
  have e : B.comp (Φ.morMap (ContArrowCat.arr w.τ 0 i (Fin.zero_le _))) (Φ.morMap (ContArrowCat.arr w.τ i j h)) h' =
      Φ.morMap (ContArrowCat.arr w.τ 0 j (Fin.zero_le _)) :=
    (Φ.morMap_comp _ _ hA).symm.trans (congrArg Φ.morMap (arr_comp w.τ _ _ hA))
  have h4 : B.tgt w.u = B.src (B.comp (Φ.morMap (ContArrowCat.arr w.τ 0 i (Fin.zero_le _)))
      (Φ.morMap (ContArrowCat.arr w.τ i j h)) h') := (wu_ok w i).trans (B.src_comp _ _ _).symm
  exact (comp_assoc' _ _ _ _ _ h' h4).trans (comp_congr' rfl e _ _)

/-- **The comma string of a point of the comma nerve.** -/
def ofWPt (w : WPt Φ 0 n) (hb : (w.σ.obj 0 : B.Ob) = b) : (commaCat Φ b).Level n where
  obj i := cObjOf w hb i
  map {i j} h := ⟨cMorOf w hb i j (leOfHom h), Subtype.ext (Prod.ext (src_arr _ _) rfl),
    Subtype.ext (Prod.ext (tgt_arr _ _) (wUi_comp w i j (leOfHom h) _))⟩
  map_id i := ArrowCat.Hom.ext (Subtype.ext (Prod.ext (arr_eq_ident w.τ _ rfl) rfl))
  map_comp {i j k} f g := ArrowCat.Hom.ext (Subtype.ext (Prod.ext
    (arr_comp w.τ (leOfHom f) (leOfHom g) _).symm rfl))

end Str

/-- **The point of the comma nerve of a comma string.** -/
def toWPt {n : ℕ} (c : (commaCat Φ b).Level n) : WPt Φ 0 n where
  σ := B.constString b 0
  τ := (commaForget Φ b).levelMap n c
  u := cU (c.obj 0)
  hs := cU_src _
  ht := cU_tgt _

theorem toWPt_ofWPt {n : ℕ} (w : WPt Φ 0 n) (hb : (w.σ.obj 0 : B.Ob) = b) : toWPt (ofWPt w hb) = w := by
  refine WPt.ext (sigma0_eq' hb).symm ?_ ?_
  · refine level_ext (fun _ => rfl) fun i hi => rfl
  · change B.comp w.u (Φ.morMap (ContArrowCat.arr w.τ 0 0 _)) _ = w.u
    rw [comp_congr' rfl ((congrArg Φ.morMap (arr_eq_ident w.τ _ rfl)).trans (Φ.morMap_ident _)) _
      (w.ht.trans (B.src_ident _).symm)]
    exact comp_ident' _ _ w.ht _

theorem ofWPt_toWPt {n : ℕ} (c : (commaCat Φ b).Level n) : ofWPt (toWPt c) (rfl) = c := by
  refine level_ext (fun i => ?_) fun i hi => ?_
  · refine Subtype.ext (Prod.ext rfl ?_)
    exact (cU_string c i _).symm
  · refine Subtype.ext (Prod.ext rfl ?_)
    have h1 := (c.map (homOfLE (show (⟨i, by omega⟩ : Fin (n + 1)) ≤ ⟨i + 1, by omega⟩ by
      simp [Fin.le_def]))).src_eq
    exact (cU_string c _ _).symm.trans (congrArg (fun p => cU p) h1).symm

/-! ### The singular nerve of the comma category is the singular comma nerve -/

section Iso

variable {Δ : SimplexCategoryᵒᵖ}

theorem continuous_toWPt (g : C(Tk Δ, (commaCat Φ b).Level Δ.unop.len)) :
    Continuous fun t => toWPt (g t) :=
  continuous_wpt continuous_const (((commaForget Φ b).continuous_levelMap _).comp g.continuous)
    ((continuous_snd.comp (continuous_subtype_val.comp (continuous_kspace_val (Y := CObj Φ b)))).comp
      ((ContArrowCat.continuous_obj 0).comp g.continuous))

theorem continuous_ofWPt (f : C(Tk Δ, WPt Φ 0 Δ.unop.len)) (hf : ∀ t, ((f t).σ.obj 0 : B.Ob) = b) :
    Continuous fun t => ofWPt (f t) (hf t) := by
  rw [ContArrowCat.continuous_toLevel_iff]
  have hτ : Continuous fun t => (f t).τ := (continuous_wτ _ _).comp f.continuous
  have hu : Continuous fun t => (f t).u := (continuous_wu _ _).comp f.continuous
  have hU : ∀ i : Fin (Δ.unop.len + 1), Continuous fun t => wUi (f t) i := fun i =>
    ContArrowCat.continuous_comp_fam hu (Φ.continuous_morMap.comp ((ContArrowCat.continuous_arr _ _ _ _
      (Nat.add_sub_cancel' (Fin.zero_le i)).symm).comp hτ)) _
  refine (continuous_pi fun i => ?_).prodMk (continuous_pi fun i => ?_)
  · exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Tk Δ) (CObj Φ b) _).1
      ((((ContArrowCat.continuous_obj i).comp hτ).prodMk (hU _)).subtype_mk _)
  · exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (Tk Δ) (CMor Φ b) _).1
      ((((ContArrowCat.continuous_arr_succ i.1 i.2).comp hτ).prodMk (hU _)).subtype_mk _)

/-- The comparison at one simplicial degree. -/
def commaNerveEquiv (Δ : SimplexCategoryᵒᵖ) :
    C(Tk Δ, (commaCat Φ b).Level Δ.unop.len) ≃ (comCol Φ b).obj Δ where
  toFun g := ⟨⟨fun t => toWPt (g t), continuous_toWPt g⟩, fun _ => rfl⟩
  invFun f := ⟨fun t => ofWPt (f.1 t) (f.2 t), continuous_ofWPt f.1 f.2⟩
  left_inv g := ContinuousMap.ext fun t => ofWPt_toWPt (g t)
  right_inv f := Subtype.ext (ContinuousMap.ext fun t => toWPt_ofWPt (f.1 t) (f.2 t))

end Iso

variable (Φ b) in
/-- **The singular nerve of `b ↓ Φ` is the singular comma nerve.** -/
def commaNerveIso : (commaCat Φ b).singNerve ≅ comCol Φ b :=
  NatIso.ofComponents (fun Δ => ((TopCat.toSSetObjEquivSet ((commaCat Φ b).internalNerve.obj Δ) Δ).trans
      (commaNerveEquiv Δ)).toIso) fun {Δ Δ'} θ => by
    ext σ
    refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    have nat : TopCat.toSSetObjEquivSet ((commaCat Φ b).internalNerve.obj Δ') Δ'
          ((commaCat Φ b).singNerve.map θ σ) t =
        (commaCat Φ b).levelMap θ.unop (TopCat.toSSetObjEquivSet _ Δ σ (dlm θ t)) :=
      TopCat.toSSetObjEquivSet_naturality_apply θ.unop
        ((TopCat.toSSet.map ((commaCat Φ b).internalNerve.map θ)).app Δ σ) t
    refine (congrArg toWPt nat).trans (WPt.ext rfl rfl ?_)
    exact cU_string ((TopCat.toSSetObjEquivSet _ Δ σ) (dlm θ t)) (θ.unop.toOrderHom 0) _

/-- **Acyclicity transfers from the internal comma category to the singular comma nerve.** -/
theorem acyclic_comCol_of_commaCat (h : Acyclic (commaCat Φ b).singNerve) : Acyclic (comCol Φ b) := by
  unfold Acyclic at h ⊢
  have e : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt (comCol Φ b) =
      (commaNerveIso Φ b).inv ≫ StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt (commaCat Φ b).singNerve :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [e, cmap_comp]
  infer_instance

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
