module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.CoupledReplacement
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseLevelwise
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.MatchingFibration
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.PullbackWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Objectwise properties of the coupled replacement

For `A : RigSObj` and `a : RigC`:

* the zero section `E_I^{0}` is the grade-`I` fibre of `𝓑` (`zSecIso`), so `β` is the fibre map of the base
  replacement and is a trivial cofibration (`β_tc`); its cobase change `Ψ A → Y_A` is one too (`inl_tc`);
* `Y'_A` and `Ψ(cst 𝓑'_A)` are objectwise Kan (`Y'_kan`, `Bc_kan`);
* restriction to the zero object `MS Y'_A(a) → MS Y'_A(zF a)` is a Kan fibration (`res0_fib`: restriction along
  the split mono `N(Under (r₀ a))`), and `q₀` is a weak equivalence (`q0_weq`);
* by right properness `RX_A → MS Y'_A` is a weak equivalence (`fst_weq`), hence the coupled unit `η'` is a
  weak equivalence (`η_weq`) and a monomorphism (`η_mono`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections SSet

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-! ### The zero section is the zero-section fibre -/

section Zero

variable (A : RigSObj.{u}) (n : ℕ) (I : Vec n)

theorem zi_proj_emb : ziF A n I ≫ A.X.proj n I (zeroRS n) ≫ A.X.emb n I (zeroRS n) = ziF A n I := by
  ext K y
  apply Subtype.ext
  exact (A.X.zeroProjVal_fiber n I K ((ziF A n I).app K y)).symm.trans (A.X.zeroProjVal_of_inZero n K y.1.2)

/-- **The zero section `E_I^{0}(𝐧)` is the grade-`I` fibre of `𝓑`.** -/
def zSecIso : (A.X.sec n I).obj (zeroRS n) ≅ A.X.zeroGraded.fiber n I where
  hom := A.X.emb n I (zeroRS n) ≫ zpF A n I
  inv := ziF A n I ≫ A.X.proj n I (zeroRS n)
  hom_inv_id := by
    rw [Category.assoc, ← Category.assoc (zpF A n I), zpF_ziF, Category.assoc, ← Category.assoc (A.X.emb n I _),
      RigS.emb_proj, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (ziF A n I)]
    simp only [Category.assoc]
    rw [zpF_ziF, ← Category.assoc (A.X.emb n I _) (A.X.proj n I _), RigS.emb_proj, Category.id_comp]
    exact (zi_proj_emb A n I).trans (Category.id_comp _).symm

end Zero

/-! ### Evaluated squares -/

/-- Evaluation at `(A, a)`. -/
abbrev ev2 (A : RigSObj.{u}) (a : RigC.{u}) : (RigSObj.{u} ⥤ (RigC.{u} ⥤ SSet.{u})) ⥤ SSet.{u} :=
  (evaluation _ _).obj A ⋙ (evaluation _ _).obj a

theorem po_at (A : RigSObj.{u}) (a : RigC.{u}) :
    IsPushout ((ιF.app A).app a) ((βF.app A).app a) (((pushout.inl ιF βF).app A).app a)
      (((pushout.inr ιF βF).app A).app a) :=
  (IsPushout.of_hasPushout ιF βF).map (ev2 A a)

theorem pb_at (A : RigSObj.{u}) (a : RigC.{u}) :
    IsPullback (((pullback.fst res0F q0F).app A).app a) (((pullback.snd res0F q0F).app A).app a)
      ((res0F.app A).app a) ((q0F.app A).app a) :=
  (IsPullback.of_hasPullback res0F q0F).map (ev2 A a)

/-! ### `β` is a trivial cofibration -/

theorem tc_iff {X Y : SSet.{u}} (f : X ⟶ Y) :
    trivialCofibrations SSet.{u} f ↔ Mono f ∧ SSetW.IsWeakEquivalence f := Iff.rfl

theorem β_app (A : RigSObj.{u}) (a : RigC.{u}) :
    (βF.app A).app a = (zSecIso A a.as.n a.as.I).hom ≫ (bfEta A.X.zeroGraded).fiberMap a.as.n a.as.I := by
  change ((A.X.emb a.as.n a.as.I (zeroRS a.as.n) ≫ zpF A a.as.n a.as.I) ≫
    (bfEta A.X.zeroGraded).fiberMap a.as.n a.as.I) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  rfl

theorem β_tc (A : RigSObj.{u}) (a : RigC.{u}) : trivialCofibrations SSet.{u} ((βF.app A).app a) := by
  rw [β_app]
  obtain ⟨hc, hw⟩ := bfEta_cof_weak A.X.zeroGraded
  have hm := fiberMap_mono (bfEta A.X.zeroGraded) a.as.n a.as.I (bfCof_app_mono _ hc a.as.n)
  have hw' := fiberMap_weq (bfEta A.X.zeroGraded) a.as.n a.as.I (hw (FinPt.of a.as.n))
  exact (tc_iff _).2 ⟨@mono_comp _ _ _ _ _ _ (inferInstance : Mono (zSecIso A a.as.n a.as.I).hom) _ hm, (SSetW.isWeakEquivalence_of_isIso (zSecIso A a.as.n a.as.I).hom).comp hw'⟩

/-- **`Ψ A → Y_A` is a trivial cofibration** (cobase change of `β`). -/
theorem inl_tc (A : RigSObj.{u}) (a : RigC.{u}) : trivialCofibrations SSet.{u} (((pushout.inl ιF βF).app A).app a) :=
  MorphismProperty.of_isPushout (po_at A a) (β_tc A a)

/-- `Y_A → Y'_A` is a trivial cofibration. -/
theorem i_tc (A : RigSObj.{u}) (a : RigC.{u}) : trivialCofibrations SSet.{u} ((iF.app A).app a) :=
  ffd.hi (arrF.obj A) a

/-- `Y'_A → Ψ(cst 𝓑'_A)` is a Kan fibration. -/
theorem pp_fib (A : RigSObj.{u}) (a : RigC.{u}) : fibrations SSet.{u} ((ppF.app A).app a) :=
  ffd.hp (arrF.obj A) a

instance Bc_kan (A : RigSObj.{u}) (a : RigC.{u}) : KanComplex ((BcF.obj A).obj a) :=
  fibre_kan (Bp A) (bfGraded_grade_fib _) a.as.n a.as.I

instance Y'_kan (A : RigSObj.{u}) (a : RigC.{u}) : KanComplex ((Y'F.obj A).obj a) := by
  have hp : SSet.modelCategoryQuillen.J.rlp ((ppF.app A).app a) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 ((fibration_iff _).2 (pp_fib A a))
  have hB : SSet.modelCategoryQuillen.J.rlp (terminal.from ((BcF.obj A).obj a)) :=
    (KanLim.kanComplex_iff_of_isTerminal (terminal.from ((BcF.obj A).obj a)) terminalIsTerminal).1 (Bc_kan A a)
  exact (KanLim.kanComplex_iff_of_isTerminal ((ppF.app A).app a ≫ terminal.from ((BcF.obj A).obj a)) terminalIsTerminal).2
    (MorphismProperty.comp_mem _ _ _ hp hB)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

open SSet.modelCategoryQuillen

/-! ### Restriction to the zero object is a Kan fibration -/

instance r0_nerve_mono (a : RigC.{u}) : Mono (nerveMap (Under.map (r0 a))) :=
  haveI : IsSplitMono (nerveMap (Under.map (r0 a))) := IsSplitMono.mk' ⟨nerveMap (Under.map (i0 a)), by
    rw [Match.nerveMap_under_comp, i0_r0, Match.nerveMap_under_id]⟩
  inferInstance

theorem res0_fib (A : RigSObj.{u}) (a : RigC.{u}) : HomotopicalAlgebra.Fibration ((res0F.app A).app a) :=
  MapOverL.res_fibration (RelNerve.proj (Y'F.obj A)) RelNerve.proj_leftFibration (nerveMap (Under.map (r0 a)))
    (Holim.ce a)

/-! ### `q₀` is a weak equivalence -/

instance ι_zObj_iso (A : RigSObj.{u}) (a : RigC.{u}) : IsIso ((ιF.app A).app (zObj a)) := by
  change IsIso ((Psi A).map (i0 (zObj a)))
  rw [i0_zObj, CategoryTheory.Functor.map_id]
  infer_instance

instance inr_zObj_iso (A : RigSObj.{u}) (a : RigC.{u}) : IsIso (((pushout.inr ιF βF).app A).app (zObj a)) :=
  (po_at A (zObj a)).isIso_inr_of_isIso

theorem q0_app (A : RigSObj.{u}) (a : RigC.{u}) :
    (q0F.app A).app a = ((pushout.inr ιF βF).app A).app (zObj a) ≫ (iF.app A).app (zObj a) ≫
      Holim.cst (Y'F.obj A) (zObj a) := by
  exact Category.id_comp _

theorem q0_weq (A : RigSObj.{u}) (a : RigC.{u}) : SSetW.IsWeakEquivalence ((q0F.app A).app a) := by
  rw [q0_app]
  exact (@SSetW.isWeakEquivalence_of_isIso _ _ (((pushout.inr ιF βF).app A).app (zObj a)) (inr_zObj_iso A a)).comp (((tc_iff _).1 (i_tc A (zObj a))).2.comp
    (Holim.cst_weq (Y'F.obj A) (zObj a)))

/-- **`RX_A → MS Y'_A` is a weak equivalence** (right properness). -/
theorem fst_weq (A : RigSObj.{u}) (a : RigC.{u}) :
    SSetW.IsWeakEquivalence (((pullback.fst res0F q0F).app A).app a) :=
  @simplicial_right_properness _ _ _ _ ((q0F.app A).app a) ((res0F.app A).app a) (res0_fib A a) _ _
    (pb_at A a) (q0_weq A a)

theorem ηF_fst (A : RigSObj.{u}) (a : RigC.{u}) :
    ((ηF.app A).app a) ≫ ((pullback.fst res0F q0F).app A).app a =
      ((pushout.inl ιF βF).app A).app a ≫ (iF.app A).app a ≫ Holim.cst (Y'F.obj A) a := by
  rw [← NatTrans.comp_app, ← NatTrans.comp_app, ηF, pullback.lift_fst]
  rfl

/-- **`η'` is a weak equivalence objectwise.** -/
theorem η_weq (A : RigSObj.{u}) (a : RigC.{u}) : SSetW.IsWeakEquivalence ((ηF.app A).app a) := by
  refine SSetW.IsWeakEquivalence.of_comp_left (fst_weq A a) ?_
  rw [ηF_fst]
  exact ((tc_iff _).1 (inl_tc A a)).2.comp (((tc_iff _).1 (i_tc A a)).2.comp (Holim.cst_weq (Y'F.obj A) a))

/-- **`η'` is a monomorphism objectwise.** -/
instance η_mono (A : RigSObj.{u}) (a : RigC.{u}) : Mono ((ηF.app A).app a) := by
  have h1 := ((tc_iff _).1 (inl_tc A a)).1
  have h2 := ((tc_iff _).1 (i_tc A a)).1
  have : Mono (((ηF.app A).app a) ≫ ((pullback.fst res0F q0F).app A).app a) := by
    rw [ηF_fst]
    exact @mono_comp _ _ _ _ _ _ h1 _ (@mono_comp _ _ _ _ _ _ h2 _ (Holim.cst_mono _ a))
  exact mono_of_mono _ (((pullback.fst res0F q0F).app A).app a)

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
