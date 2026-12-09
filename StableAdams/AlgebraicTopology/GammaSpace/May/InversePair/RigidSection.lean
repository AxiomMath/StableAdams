module

public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Grading
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.KSpaceGradedGammaSpace
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SingletonComparison
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedGammaSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid sections of the inverse-pair May Γ-space and the forgetful comparison of Γ-spaces with rigid sections

For continuous fixed-smash action data `P` (no inversion on the forward topology):

* `rigMapE`, `rigidNerveDiagramE P I`, `rigidSingDiagramE P I`: the inverse-pair rigid diagram `S ↦ diag Sing N 𝓜_I^{±,S}`
  on the rigid category (a support `U` acts by the reset `r_U`), with embeddings `rigidEmbE` split by the
  lowering `lowerK`, compatible with inclusions, an isomorphism at full support, and with the
  restricted reindexing `reindexRigidK` (raising and lowering squares);
* **`mayRigSKE P : RigS (mayGradedE P)`**, the inverse-pair Γ-space with rigid sections;
* **`rigHomW P : RigSHom (mayRigSKE P) (mayRigSK P)`**: the forgetful comparison `w`, with base `gradedW P` and section maps
  `B_sing(W : 𝓜_I^{±,S}(𝐧) → 𝓜_I^S(𝐧))`;
* **`rigHomW_weak`**: `w` is a Kan–Quillen weak equivalence at every `(𝐧, I, S)`, including the zero section, and
  **`gradedW_fiber_weak`**: on every grading fiber.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.KBar StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

/-! ### The inverse-pair rigid diagram -/

section Diagram

variable {P : FixedSmashData.{u}} {A : Type} [DecidableEq A] [LinearOrder A] [Fintype A] {a₀ : A} {I : NatGrade A a₀}

theorem resetEnr_supp_mem {S T : RigidSubset A a₀} (f : S ⟶ T) (a : EnrOb P I) :
    resetEnr (suppRS f) a ∈ rigidObSet P I T :=
  resetFwd_supp_mem f (show FwdOb P I from a)

variable (P I) in
/-- The action of a rigid morphism on the inverse-pair rigid sections (support `U` acts by `r_U`). -/
def rigMapE {S T : RigidSubset A a₀} (f : S ⟶ T) : KArrowFunctor (rigidK P I S) (rigidK P I T) :=
  restrictF (resetEnrK P I (suppRS f)) _ _ _ _ fun a _ => resetEnr_supp_mem f a

theorem rigMapE_id (S : RigidSubset A a₀) : rigMapE P I (𝟙 S) = idF _ :=
  kfext (fun a => Subtype.ext a.2) fun f => Subtype.ext (resetMor_of_fixed S f.1 f.2.1 f.2.2)

theorem rigMapE_comp {S T W : RigidSubset A a₀} (f : S ⟶ T) (g : T ⟶ W) :
    rigMapE P I (f ≫ g) = compK (rigMapE P I f) (rigMapE P I g) := by
  refine kfext (fun a => Subtype.ext ?_) fun h => Subtype.ext ?_
  · exact (congrArg (fun U => resetFwd U (show FwdOb P I from a.1))
      (RigidSubset.ext (Finset.inter_comm _ _) : suppRS (f ≫ g) = rInter (suppRS g) (suppRS f))).trans
      (resetFwd_resetFwd _ _ _).symm
  · exact (congrArg (fun U => resetMor U (show FwdMor P I from h.1))
      (RigidSubset.ext (Finset.inter_comm _ _) : suppRS (f ≫ g) = rInter (suppRS g) (suppRS f))).trans
      (resetMor_resetMor _ _ _).symm

variable (P I) in
/-- **The inverse-pair rigid nerve diagram** `S ↦ N 𝓜_I^{±,S}(A)`. -/
def rigidNerveDiagramE : RigidSubset A a₀ ⥤ (SimplexCategoryᵒᵖ ⥤ TopCat.{u}) where
  obj S := (rigidK P I S).internalNerve
  map f := (rigMapE P I f).nerveMap
  map_id S := by rw [rigMapE_id]; rfl
  map_comp f g := by rw [rigMapE_comp]; rfl

variable (P I) in
/-- `S ↦ diag Sing N 𝓜_I^{±,S}(A)`. -/
def rigidSingDiagramE : RigidSubset A a₀ ⥤ SSet.{u} := rigidNerveDiagramE P I ⋙ sdiag

variable (P I) in
/-- The inverse-pair singular diagonal. -/
abbrev fullSingE : SSet.{u} := sdiag.obj (enrK P I).internalNerve

variable (P I) in
/-- The embedding of an inverse-pair rigid section. -/
def rigidEmbE (S : RigidSubset A a₀) : (rigidSingDiagramE P I).obj S ⟶ fullSingE P I :=
  sdiag.map (inclF (A := enrK P I) (rigidObSet P I S) _ _).nerveMap

variable (P I) in
/-- The lowering projection. -/
def rigidProjE (S : RigidSubset A a₀) : fullSingE P I ⟶ (rigidSingDiagramE P I).obj S :=
  sdiag.map (lowerK P I S).nerveMap

theorem rigidEmbE_proj (S : RigidSubset A a₀) : rigidEmbE P I S ≫ rigidProjE P I S = 𝟙 _ :=
  sdiag_comp_id _ _ (kfext (fun a => lowerK_incl_ob S a) fun f => lowerK_incl_mor S f)

instance mono_rigidEmbE (S : RigidSubset A a₀) : Mono (rigidEmbE P I S) :=
  ⟨fun g h e => by simpa [Category.assoc, rigidEmbE_proj] using congrArg (· ≫ rigidProjE P I S) e⟩

theorem rigidEmbE_incl {S T : RigidSubset A a₀} (h : S.carrier ⊆ T.carrier) :
    (rigidSingDiagramE P I).map (RigidSubset.incl h) ≫ rigidEmbE P I T = rigidEmbE P I S :=
  sdiag_comp_eq_one _ _ _ (kfext (fun a => a.2) fun f => resetMor_of_fixed S f.1 f.2.1 f.2.2)

theorem isIso_rigidEmbE_top : IsIso (rigidEmbE P I (rTop : RigidSubset A a₀)) := by
  refine ⟨⟨rigidProjE P I rTop, rigidEmbE_proj rTop, ?_⟩⟩
  exact sdiag_comp_id _ _ (kfext (fun a => resetFwd_rTop (show FwdOb P I from a))
    fun f => resetMor_of_fixed _ (show FwdMor P I from f) (resetFwd_rTop _) (resetFwd_rTop _))

theorem map_retr_eqE {U V : RigidSubset A a₀} (h : V.carrier ⊆ U.carrier) :
    (rigidSingDiagramE P I).map (retr h) = rigidEmbE P I U ≫ rigidProjE P I V := by
  change sdiag.map (rigMapE P I (retr h)).nerveMap =
    sdiag.map (inclF (A := enrK P I) (rigidObSet P I U) _ _).nerveMap ≫ sdiag.map (lowerK P I V).nerveMap
  exact (sdiag_comp_eq_one _ _ _ (kfext (fun a => Subtype.ext rfl) fun f => Subtype.ext rfl)).symm

section Reindex

variable {B : Type} [DecidableEq B] [LinearOrder B] [Fintype B] (d : A → B) (b₀ : B)

theorem reindex_rigidEmbE (S : RigidSubset A a₀) :
    sdiag.map (reindexRigidK P I d b₀ S).nerveMap ≫
        rigidEmbE P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S) =
      rigidEmbE P I S ≫ sdiag.map (reindexEnrK (P := P) d b₀ rfl).nerveMap :=
  sdiag_comp_eq _ _ _ _ (kfext (fun _ => rfl) fun _ => rfl)

theorem reindex_lower_singE (S : RigidSubset A a₀) :
    rigidProjE P I S ≫ sdiag.map (reindexRigidK P I d b₀ S).nerveMap =
      sdiag.map (reindexEnrK (P := P) d b₀ rfl).nerveMap ≫
        rigidProjE P (NatGrade.push d b₀ I) (RigidSubset.image d b₀ I S) :=
  sdiag_comp_eq _ _ _ _ (kfext (fun a => reindex_lower_ob d b₀ S a) fun f => reindex_lower_mor d b₀ S f)

end Reindex

end Diagram

/-! ### The inverse-pair Γ-space with rigid sections -/

variable (P : FixedSmashData.{u})

/-- The inverse-pair rigid diagram in grade `I`. -/
abbrev rigSecE (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{u} := rigidSingDiagramE P (toNG I)

/-- The embeddings into the actual inverse-pair May fiber. -/
def mayEmbE (n : ℕ) (I : Vec n) (S : RS n) : (rigSecE P n I).obj S ⟶ (mayGradedE P).fiber n I :=
  rigidEmbE P (toNG I) S ≫ (fiberIsoE P I).inv

/-- The lifts. -/
def mayLiftE {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (rigSecE P m I).obj U ⟶ (rigSecE P n (MonoidGamma.push d I)).obj (imageRS d I U) :=
  sdiag.map (reindexRigidK P (toNG I) d.toFun 0 U).nerveMap

theorem mono_mayEmbE (n : ℕ) (I : Vec n) (S : RS n) : Mono (mayEmbE P n I S) := by
  unfold mayEmbE; infer_instance

theorem mayEmbE_incl (n : ℕ) (I : Vec n) {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (rigSecE P n I).map (incl h) ≫ mayEmbE P n I T = mayEmbE P n I S :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fiberIsoE P I).inv) (rigidEmbE_incl (P := P) (I := toNG I) h))

theorem isIso_mayEmbE_full (n : ℕ) (I : Vec n) : IsIso (mayEmbE P n I (fullRS n)) := by
  have : IsIso (rigidEmbE P (toNG I) (fullRS n)) := isIso_rigidEmbE_top (P := P) (I := toNG I)
  unfold mayEmbE; infer_instance

theorem mayLiftE_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    mayLiftE P d I U ≫ mayEmbE P n _ (imageRS d I U) = mayEmbE P m I U ≫ (mayGradedE P).fiberAct d I := by
  have e1 := reindex_rigidEmbE (P := P) (I := toNG I) d.toFun 0 U
  have e2 := fiberIsoE_inv_act (P := P) d I
  unfold mayEmbE mayLiftE
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIsoE P (MonoidGamma.push d I)).inv) e1).trans
    ((Category.assoc _ _ _).trans ((congrArg (rigidEmbE P (toNG I) U ≫ ·) e2.symm).trans
      (Category.assoc _ _ _).symm)))

theorem mayLiftE_lower {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U V : RS m}
    (h : V.carrier ⊆ U.carrier) :
    (rigSecE P m I).map (retr h) ≫ mayLiftE P d I V =
      mayLiftE P d I U ≫ (rigSecE P n _).map (retr (rigidImage_mono h)) := by
  have r1 := map_retr_eqE (P := P) (I := toNG I) h
  have r2 := map_retr_eqE (P := P) (I := toNG (MonoidGamma.push d I))
    (U := imageRS d I U) (V := imageRS d I V) (rigidImage_mono h)
  have e1 := reindex_lower_singE (P := P) (I := toNG I) d.toFun 0 V
  have e2 := reindex_rigidEmbE (P := P) (I := toNG I) d.toFun 0 U
  unfold mayLiftE rigSecE
  refine (congrArg (· ≫ _) r1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (rigidEmbE P (toNG I) U ≫ ·) e1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ rigidProjE P (toNG (MonoidGamma.push d I)) (imageRS d I V)) e2.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r2.symm)

/-- **The rigid sections of the inverse-pair May Γ-space.** -/
def mayRigSKE : RigS (mayGradedE P) where
  sec := rigSecE P
  emb := mayEmbE P
  mono_emb := mono_mayEmbE P
  emb_incl := mayEmbE_incl P
  full := isIso_mayEmbE_full P
  lift := mayLiftE P
  lift_emb := mayLiftE_emb P
  lift_raise := @fun _ _ d I _ _ h =>
    GammaSpaceRigidSections.RigS.raise_of_emb _ _ (mono_mayEmbE P) (mayEmbE_incl P) _ (mayLiftE_emb P) d I h
  lift_lower := @fun _ _ d I _ _ h => mayLiftE_lower P d I h

/-- The bundled inverse-pair Γ-space with rigid sections. -/
def mayRigSObjKE : RigSObj.{u} := ⟨mayGradedE P, mayRigSKE P⟩

/-! ### The forgetful comparison `w` of Γ-spaces with rigid sections -/

theorem fiberIsoE_inv_W {n : ℕ} (J : Vec n) :
    (fiberIsoE P J).inv ≫ (gradedW P).fiberMap n J =
      sdiag.map (WFunctor P (toNG J)).nerveMap ≫ (fiberIso P J).inv := by
  refine (Iso.eq_comp_inv (fiberIso P J)).2 ?_
  rw [Category.assoc, fiberIso_W]
  exact Iso.inv_hom_id_assoc (fiberIsoE P J) _

/-- **The forgetful comparison `w : diag Sing N 𝓜^± → diag Sing N 𝓜`** as a morphism of Γ-spaces with rigid sections. -/
def rigHomW : RigSHom (mayRigSKE P) (mayRigSK P) where
  base := gradedW P
  φ n J S := sdiag.map (WS P (toNG J) S).nerveMap
  φ_emb n J S := by
    have H : sdiag.map (WS P (toNG J) S).nerveMap ≫ sdiag.map (inclFwd P (toNG J) S).nerveMap =
        sdiag.map (inclF (A := enrK P (toNG J)) (rigidObSet P (toNG J) S) _ _).nerveMap ≫
          sdiag.map (WFunctor P (toNG J)).nerveMap :=
      sdiag_comp_eq _ _ _ _ (kfext (fun a => rfl) fun f => rfl)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIso P J).inv) H).trans ((Category.assoc _ _ _).trans
      ((congrArg (rigidEmbE P (toNG J) S ≫ ·) (fiberIsoE_inv_W P J).symm).trans (Category.assoc _ _ _).symm)))
  φ_natural n J S T g := sdiag_comp_eq _ _ _ _ (kfext (fun a => rfl) fun f => rfl)

theorem sdiag_eq_singNerveMap {C D : KArrowCat.{u}} (Φ : KArrowFunctor C D) :
    sdiag.map Φ.nerveMap = Φ.singNerveMap := rfl

/-- **`w` is weak at every `(𝐧, I, S)`** (in particular at the zero section and at full support). -/
theorem rigHomW_weak (n : ℕ) (J : Vec n) (S : RS n) : SSetW.IsWeakEquivalence ((rigHomW P).φ n J S) :=
  isWeak_WS S

/-- **`w` is weak on every grading fiber.** -/
theorem gradedW_fiber_weak (n : ℕ) (J : Vec n) : SSetW.IsWeakEquivalence ((gradedW P).fiberMap n J) := by
  have h : (gradedW P).fiberMap n J = ((fiberIsoE P J).hom ≫ sdiag.map (WFunctor P (toNG J)).nerveMap) ≫
      (fiberIso P J).inv := (Iso.eq_comp_inv (fiberIso P J)).2 (fiberIso_W (P := P) J)
  rw [h]
  exact ((SSetW.isWeakEquivalence_of_isIso (fiberIsoE P J).hom).comp (isWeak_W (P := P) (I := toNG J))).comp
    (SSetW.isWeakEquivalence_of_isIso (fiberIso P J).inv)

end StableAdams.ConnectiveComplexKTheory.MayGamma
