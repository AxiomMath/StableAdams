module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Functor
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.RetractionFibration
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseFibrant
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Objectwise
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.ReedyFibrant
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluationNaturality
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The base of the rigid Reedy replacement, and the whole contract

* `gamma_isIso_of_bij`: a map of Γ-spaces bijective on all simplices is an isomorphism;
* at zero objects the projection `RX_A → Ψ(cst 𝓑'_A)` is invertible (`snd_zero_iso`), so on zero sections the
  induced map `Pz A : (R A)^{0} → Φ Ψ(cst 𝓑'_A)^{0}` is bijective (`Pz_bij`); for constant-section objects the unit
  `Qz G` and the zero inclusion `Zc G` are bijective (`Qz_bij`, `Zc_bij`);
* **`baseIso A : (R A)^{0} ≅ 𝓑'_A`** and **`zeroNat_eta`**: under it `η⁰` is the BF unit `𝓑_A → 𝓑'_A`;
* the base clauses (1): `R_base_fibrant` (`bfFib_bfGraded`), `R_base_cof`, `R_base_weak`
  (`bfEta_cof_weak`), transported along `baseIso` in the BF model structure;
* **`R_isRigidReedyReplacement : IsRigidReedyReplacement RF ηR`**, the whole rigid-section Reedy replacement
  contract for the actual functor `RF` and unit `ηR` (clause (3) via `IsRigidReedyReplacement.ofReedy`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.Reedy StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections SSet

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

/-- **A map of Γ-spaces that is bijective on all simplices is an isomorphism.** -/
theorem gamma_isIso_of_bij {A B : GammaSpace.{u}} (f : A ⟶ B)
    (h : ∀ (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ), Function.Bijective ((f.hom.app X).app K).toFun) : IsIso f := by
  have : ∀ X, IsIso (f.hom.app X) := fun X => ReducedSuspensionCWStructure.isIso_of_bijective_app _ (h X)
  have h1 : IsIso f.hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((ObjectProperty.ι _).map f) := h1
  exact isIso_of_fully_faithful (ObjectProperty.ι _) f

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

/-- At zero objects `(𝐧, I, {0})` the projection `RX_A → Ψ(cst 𝓑'_A)` is invertible. -/
instance snd_zero_iso (A : RigSObj.{u}) (n : ℕ) (I : Vec n) :
    IsIso (((pullback.snd res0F q0F).app A).app (RigC.mk ⟨n, I, zeroRS n⟩)) := by
  have hr : r0 (RigC.mk ⟨n, I, zeroRS n⟩) = 𝟙 _ := by
    change rigC I (retr (zeroRS_le n (zeroRS n))) = 𝟙 _
    rw [zero_hom_ext (retr (zeroRS_le n (zeroRS n))) (𝟙 _), rig_id]
  have : IsIso (r0 (RigC.mk ⟨n, I, zeroRS n⟩)) :=
    @Eq.subst _ (fun z : RigC.mk ⟨n, I, zeroRS n⟩ ⟶ zObj (RigC.mk ⟨n, I, zeroRS n⟩) => IsIso z) _ _ hr.symm (IsIso.id _)
  have : IsIso ((res0F.app A).app (RigC.mk ⟨n, I, zeroRS n⟩)) :=
    Functor.map_isIso (Holim.MS (Y'F.obj A)) (r0 (RigC.mk ⟨n, I, zeroRS n⟩))
  exact (pb_at A _).isIso_snd_of_isIso

/-- The projection commutes with the zero embedding (`Ψ(cst 𝓑')` has identity maps). -/
theorem snd_emb (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (K : SimplexCategoryᵒᵖ)
    (z : ((RXF.obj A).obj (RigC.mk ⟨n, I, zeroRS n⟩)).obj K) :
    ((((pullback.snd res0F q0F).app A).app (RigC.mk ⟨n, I, fullRS n⟩)).app K
      (((RXF.obj A).map (rigC I (incl (le_fullRS n (zeroRS n))))).app K z)) =
      ((((pullback.snd res0F q0F).app A).app (RigC.mk ⟨n, I, zeroRS n⟩)).app K z) := by
  rw [← NatTrans.comp_app_apply, ((pullback.snd res0F q0F).app A).naturality, NatTrans.comp_app_apply]
  change ((Psi (cstObj (Bp A))).map (rigC I _)).app K _ = _
  rw [Psi_cst_rig]
  rfl

/-! ### The projection to `Φ Ψ(cst 𝓑')` on zero sections -/

abbrev sndH (A : RigSObj.{u}) : RigSHom (rxD A).RSs (PtDiag.psiD (cstObj (Bp A))).RSs :=
  PtDiag.homOf (D := rxD A) (D' := PtDiag.psiD (cstObj (Bp A))) ((pullback.snd res0F q0F).app A)

abbrev Pz (A : RigSObj.{u}) : (rxD A).RSs.zeroGamma ⟶ (PtDiag.psiD (cstObj (Bp A))).RSs.zeroGamma :=
  RigSHom.zeroNat (sndH A)

theorem Pz_apply (A : RigSObj.{u}) (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) (x : ((rxD A).RSs.zeroGamma.obj.obj X).obj K) :
    (((((Pz A).hom.app X).app K).toFun x).1 : (PtDiag.psiD (cstObj (Bp A))).Tot X.n K) =
      ⟨x.1.1, (((pullback.snd res0F q0F).app A).app _).app K x.1.2⟩ := rfl

theorem Pz_bij (A : RigSObj.{u}) (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) :
    Function.Bijective (((Pz A).hom.app X).app K).toFun := by
  constructor
  · rintro ⟨x1, ⟨I1, z1, rfl⟩⟩ ⟨x2, ⟨I2, z2, rfl⟩⟩ h
    have h1 := congrArg Subtype.val h
    change (⟨I1, (((pullback.snd res0F q0F).app A).app _).app K
        (((RXF.obj A).map (rigC I1 (incl (le_fullRS X.n (zeroRS X.n))))).app K z1)⟩ : (PtDiag.psiD (cstObj (Bp A))).Tot X.n K) =
      ⟨I2, (((pullback.snd res0F q0F).app A).app _).app K
        (((RXF.obj A).map (rigC I2 (incl (le_fullRS X.n (zeroRS X.n))))).app K z2)⟩ at h1
    obtain ⟨rfl, hz⟩ := Sigma.mk.inj_iff.1 h1
    have hz' := (snd_emb A X.n I1 K z1).symm.trans ((eq_of_heq hz).trans (snd_emb A X.n I1 K z2))
    have hinj : Function.Injective ((((pullback.snd res0F q0F).app A).app (RigC.mk ⟨X.n, I1, zeroRS X.n⟩)).app K) :=
      ((isIso_iff_bijective _).1 inferInstance).1
    rw [hinj hz']
  · rintro ⟨⟨I, w⟩, ⟨J, v, hv⟩⟩
    change (⟨J, ((Psi (cstObj (Bp A))).map (rigC J (incl (le_fullRS X.n (zeroRS X.n))))).app K v⟩ :
      (PtDiag.psiD (cstObj (Bp A))).Tot X.n K) = ⟨I, w⟩ at hv
    obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.1 hv
    have hw' : w = v := (eq_of_heq hw).symm.trans (by
      change ((Psi (cstObj (Bp A))).map (rigC J (incl (le_fullRS X.n (zeroRS X.n))))).app K v = v
      rw [Psi_cst_rig]
      rfl)
    subst hw'
    let s0 := ((pullback.snd res0F q0F).app A).app (RigC.mk ⟨X.n, J, zeroRS X.n⟩)
    refine ⟨⟨(((rxD A).RSs.emb X.n J (zeroRS X.n)).app K ((inv s0).app K w)).1, ⟨J, _, rfl⟩⟩, ?_⟩
    apply Subtype.ext
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine (snd_emb A X.n J K _).trans ?_
    change (inv s0 ≫ s0).app K w = w
    rw [IsIso.inv_hom_id]
    rfl

/-! ### Constant-section objects: zero sections are everything -/

section Cst

variable (G : GradedGamma.{u})

theorem cst_inZero (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (G.E.obj.obj (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)).obj K) :
    (cstObj G).X.inZero n K x :=
  ⟨G.grade n K x, ⟨x, rfl⟩, rfl⟩

abbrev Qz : (cstObj G).X.zeroGamma ⟶ (PtDiag.psiD (cstObj G)).RSs.zeroGamma :=
  RigSHom.zeroNat (PtDiag.Unit.unitHom (cstObj G))

theorem Qz_bij (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) : Function.Bijective (((Qz G).hom.app X).app K).toFun := by
  constructor
  · rintro ⟨x1, h1⟩ ⟨x2, h2⟩ h
    have h' := congrArg Subtype.val h
    change PtDiag.Unit.uS (cstObj G) X.n K x1 = PtDiag.Unit.uS (cstObj G) X.n K x2 at h'
    apply Subtype.ext
    exact (PtDiag.Unit.val_uS _ X.n K x1).symm.trans
      ((congrArg (fun s => PtDiag.Unit.val (cstObj G) (S := fullRS X.n) s.2) h').trans (PtDiag.Unit.val_uS _ X.n K x2))
  · rintro ⟨t, ht⟩
    refine ⟨⟨PtDiag.Unit.val (cstObj G) (S := fullRS X.n) t.2, cst_inZero G X.n K _⟩, ?_⟩
    apply Subtype.ext
    exact PtDiag.Unit.tot_ext (cstObj G) (PtDiag.Unit.val_uS _ X.n K _)

abbrev Zc : (cstObj G).X.zeroGamma ⟶ G.E := (cstObj G).X.zeroIncl

theorem Zc_bij (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (K : SimplexCategoryᵒᵖ) : Function.Bijective (((Zc G).hom.app X).app K).toFun :=
  ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, cst_inZero G X.n K x⟩, rfl⟩⟩

end Cst

/-! ### The base identification `(R A)^{0} ≅ 𝓑'_A` -/

instance Pz_iso (A : RigSObj.{u}) : IsIso (Pz A) := gamma_isIso_of_bij _ (Pz_bij A)
instance Qz_iso (G : GradedGamma.{u}) : IsIso (Qz G) := gamma_isIso_of_bij _ (Qz_bij G)
instance Zc_iso (G : GradedGamma.{u}) : IsIso (Zc G) := gamma_isIso_of_bij _ (Zc_bij G)

/-- **The zero-section Γ-space of `R A` is the BF replacement `𝓑'_A` of the base.** -/
def baseIso (A : RigSObj.{u}) : (rxD A).RSs.zeroGamma ≅ (Bp A).E :=
  @asIso _ _ _ _ (Pz A) (Pz_iso A) ≪≫ (@asIso _ _ _ _ (Qz (Bp A)) (Qz_iso _)).symm ≪≫
    @asIso _ _ _ _ (Zc (Bp A)) (Zc_iso _)

theorem baseIso_hom (A : RigSObj.{u}) :
    (baseIso A).hom = Pz A ≫ @inv _ _ _ _ (Qz (Bp A)) (Qz_iso _) ≫ Zc (Bp A) := rfl

theorem eta_snd (A : RigSObj.{u}) : ηF.app A ≫ (pullback.snd res0F q0F).app A = ρF.app A := by
  rw [← NatTrans.comp_app, ηF, pullback.lift_snd]

theorem ηApp_snd (A : RigSObj.{u}) :
    (ηApp A).comp (sndH A) = RigSHom.comp (rb A : RigSHom A.X (cstObj (Bp A)).X) (PtDiag.Unit.unitHom (cstObj (Bp A))) := by
  unfold ηApp
  rw [rigS_assoc]
  refine (congrArg _ (PtDiag.homOf_comp (D := PtDiag.psiD A) (D' := rxD A) (D'' := PtDiag.psiD (cstObj (Bp A))) _ _).symm).trans ?_
  have e : PtDiag.homOf (D := PtDiag.psiD A) (D' := PtDiag.psiD (cstObj (Bp A)))
      (ηF.app A ≫ (pullback.snd res0F q0F).app A) =
      PtDiag.homOf (D := PtDiag.psiD A) (D' := PtDiag.psiD (cstObj (Bp A))) (PsiMap (rb A)) := congrArg _ (eta_snd A)
  exact (congrArg (RigSHom.comp (PtDiag.Unit.unitHom A)) e).trans (PtDiag.Unit.unitHom_natural A (rb A))

/-- **Compatibility with the BF unit**: under `baseIso`, `η` on zero sections is `𝓑 → 𝓑'`. -/
theorem zeroNat_eta (A : RigSObj.{u}) :
    RigSHom.zeroNat (ηApp A) ≫ (baseIso A).hom = (bfEta A.X.zeroGraded).f := by
  have h1 : RigSHom.zeroNat (ηApp A) ≫ Pz A = RigSHom.zeroNat (rb A : RigSHom A.X (cstObj (Bp A)).X) ≫ Qz (Bp A) := by
    rw [← RigSHom.zeroNat_comp, ← RigSHom.zeroNat_comp, ηApp_snd]
  rw [baseIso_hom, ← Category.assoc, h1, Category.assoc, IsIso.hom_inv_id_assoc]
  change A.X.zeroIncl ≫ (A.X.zeroProj ≫ (bfEta A.X.zeroGraded).f) = (bfEta A.X.zeroGraded).f
  exact (Category.assoc _ _ _).symm.trans ((congrArg (fun g : A.X.zeroGamma ⟶ A.X.zeroGamma =>
    g ≫ (bfEta A.X.zeroGraded).f) (RigS.zeroIncl_zeroProj A.X)).trans (Category.id_comp _))

section BF

attribute [local instance] BFGamma.bfModel

/-- **Clause (1a): the base of `R A` is BF fibrant.** -/
theorem R_base_fibrant (A : RigSObj.{u}) : BFGamma.BFFib (terminal.from (RF.obj A).X.zeroGamma) := by
  change BFGamma.BFFib (terminal.from (rxD A).RSs.zeroGamma)
  rw [show terminal.from (rxD A).RSs.zeroGamma = (baseIso A).hom ≫ terminal.from (Bp A).E from terminal.hom_ext _ _]
  have h1 : fibrations GammaSpace.{u} (baseIso A).hom := MorphismProperty.of_isIso _ _
  exact (fibrations GammaSpace.{u}).comp_mem _ _ h1 (bfFib_bfGraded _)

theorem zeroNat_eta' (A : RigSObj.{u}) :
    RigSHom.zeroNat (ηApp A) = (bfEta A.X.zeroGraded).f ≫ (baseIso A).inv := by
  exact (Iso.eq_comp_inv (baseIso A)).2 (zeroNat_eta A)

/-- **Clause (1b): `η⁰` is a BF cofibration.** -/
theorem R_base_cof (A : RigSObj.{u}) : BFGamma.BFCof (RigSHom.zeroNat (ηApp A)) := by
  rw [zeroNat_eta']
  have h1 : cofibrations GammaSpace.{u} (baseIso A).inv := MorphismProperty.of_isIso _ _
  exact (cofibrations GammaSpace.{u}).comp_mem _ _ (bfEta_cof_weak _).1 h1

/-- **Clause (1c): `η⁰` is a BF weak equivalence.** -/
theorem R_base_weak (A : RigSObj.{u}) : BFGamma.BFWeak (RigSHom.zeroNat (ηApp A)) := by
  rw [zeroNat_eta']
  have h1 : weakEquivalences GammaSpace.{u} (baseIso A).inv := MorphismProperty.of_isIso _ _
  exact (weakEquivalences GammaSpace.{u}).comp_mem _ _ (bfEta_cof_weak _).2 h1

end BF

/-- **Rigid-section Reedy replacement: the actual functor `RF` with unit `ηR` satisfies the whole contract.** -/
theorem R_isRigidReedyReplacement : IsRigidReedyReplacement RF ηR :=
  IsRigidReedyReplacement.ofReedy RF ηR R_base_fibrant R_base_cof R_base_weak R_reedy_fibrant R_reedy_cof R_reedy_weak

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
