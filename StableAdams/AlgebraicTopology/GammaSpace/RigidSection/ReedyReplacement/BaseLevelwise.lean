module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.BaseFibrant
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.MatchingMap
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.RightProper.PullbackWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Levelwise and fibrewise facts for the BF base replacement

* **`bfCof_app_mono`**: a BF cofibration of Γ-spaces is a levelwise monomorphism (the relative skeletal
  filtration `sk_cofP` at level `n`, conjugated by the skeleton unit isomorphism);
* **`bfFib_app`**: a BF fibration is a levelwise Kan fibration (`csk_fibP` and the coskeleton counit);
* for a graded Γ-space, the grade fibre `E_I(𝐧)` is the pullback of the vertex `I` of the discrete `𝒩(𝐧)`
  (`fibre_isPullback`), so its inclusion is a Kan fibration (`fv_rlp`) and it is Kan when the grading is a BF
  fibration (`fibre_kan`);
* the fibre maps of a graded map are pullbacks of the level maps (`fiberMap_isPullback`), hence mono
  (`fiberMap_mono`) or weak (`fiberMap_weq`, by the simplicial right properness) when the level map is.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification.BFGamma

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

open PointedSimplicialSetModel.PointedModel in
/-- **BF cofibrations are levelwise monomorphisms.** -/
theorem bfCof_app_mono {A B : GammaSpace.{u}} (f : A ⟶ B) (hf : BFCof f) (n : ℕ) :
    Mono (PtSSet.toSSet.map (f.hom.app (FinPt.of n))) := by
  have h := sk_cofP A.property B.property f.hom n (fun j h1 _ => hf j h1) n
  have hnat := congr_app ((skAdj.{u} (n + 1)).unit.naturality ((resLT (n + 1)).map f.hom)) (tobj (n + 1) n (Nat.lt_succ_self n))
  simp only [NatTrans.comp_app] at hnat
  have e := congrArg PtSSet.toSSet.map hnat
  simp only [CategoryTheory.Functor.map_comp] at e
  have hm : Mono (PtSSet.toSSet.map (((skLT (n + 1)).map ((resLT (n + 1)).map f.hom)).app (FinPt.of n))) := h
  have : Mono (PtSSet.toSSet.map (f.hom.app (FinPt.of n)) ≫
      PtSSet.toSSet.map (((skAdj.{u} (n + 1)).unit.app ((resLT (n + 1)).obj B.obj)).app (tobj (n + 1) n (Nat.lt_succ_self n)))) := by
    erw [e]
    have : Mono (PtSSet.toSSet.map (((skLT (n + 1) ⋙ resLT (n + 1)).map ((resLT (n + 1)).map f.hom)).app
      (tobj (n + 1) n (Nat.lt_succ_self n)))) := hm
    infer_instance
  exact mono_of_mono (PtSSet.toSSet.map (f.hom.app (FinPt.of n)))
    (PtSSet.toSSet.map (((skAdj.{u} (n + 1)).unit.app ((resLT (n + 1)).obj B.obj)).app (tobj (n + 1) n (Nat.lt_succ_self n))))

open PointedSimplicialSetModel.PointedModel in
/-- **BF fibrations are levelwise Kan fibrations.** -/
theorem bfFib_app {A B : GammaSpace.{u}} (f : A ⟶ B) (hf : BFFib f) (n : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.fibP (f.hom.app (FinPt.of n)) := by
  have h := csk_fibP A.property B.property f.hom n (fun j _ _ => hf j) n
  have hnat := congr_app ((cskAdj.{u} (n + 1)).counit.naturality ((resLT (n + 1)).map f.hom)) (tobj (n + 1) n (Nat.lt_succ_self n))
  simp only [NatTrans.comp_app] at hnat
  have e := congrArg PtSSet.toSSet.map hnat
  simp only [CategoryTheory.Functor.map_comp] at e
  change fibrations SSet.{u} (PtSSet.toSSet.map (f.hom.app (FinPt.of n)))
  have hc : fibrations SSet.{u} (PtSSet.toSSet.map (((cskLT (n + 1)).map ((resLT (n + 1)).map f.hom)).app (FinPt.of n)) ≫
      PtSSet.toSSet.map (((cskAdj.{u} (n + 1)).counit.app ((resLT (n + 1)).obj B.obj)).app (tobj (n + 1) n (Nat.lt_succ_self n)))) :=
    comp_mem _ _ _ h ((fibration_iff _).1 inferInstance)
  erw [e] at hc
  exact (MorphismProperty.cancel_left_of_respectsIso _ _ _).1 hc

/-! ### Grade fibres -/

section Fibres

open SSet StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections Simplicial Opposite StableAdams.SectionedFibrationClassification

/-- The underlying-simplex map of a grade fibre. -/
def fv (G : GradedGamma.{u}) (n : ℕ) (I : Vec n) : G.fiber n I ⟶ PtSSet.toSSet.obj (G.E.obj.obj (FinPt.of n)) where
  app _ := TypeCat.ofHom fun x => x.1
  naturality _ _ _ := rfl

/-- The grade `I` as a vertex of `𝒩(𝐧)`. -/
def ptI {n : ℕ} (I : Vec n) : (Δ[0] : SSet.{u}) ⟶ PtSSet.toSSet.obj (natU.obj.obj (FinPt.of n)) where
  app _ := TypeCat.ofHom fun _ => upV I
  naturality _ _ _ := rfl

theorem fibre_isPullback (G : GradedGamma.{u}) (n : ℕ) (I : Vec n) :
    IsPullback (fv G n I) (RelNerve.toPt _) (PtSSet.toSSet.map ((gradeHom G).hom.app (FinPt.of n))) (ptI I) := by
  refine IsPullback.of_forall_isPullback_app fun K => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, fun x y h => Subtype.ext h.1, fun x₂ x₃ e => ⟨⟨x₂, congrArg downV e⟩, rfl, RelNerve.pt_subsingleton _ _⟩⟩
  ext x
  exact congrArg upV x.2

theorem isDisc_delta0 : IsDisc (Δ[0] : SSet.{u}) := fun _ =>
  (isIso_iff_bijective _).2 ⟨fun _ _ _ => RelNerve.pt_subsingleton _ _,
    fun _ => ⟨stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0), RelNerve.pt_subsingleton _ _⟩⟩

theorem ptI_rlp {n : ℕ} (I : Vec n) : SSet.modelCategoryQuillen.J.rlp (ptI I) :=
  rlp_of_isDisc isDisc_delta0 (isDisc_comp (isDisc_nat (FinPt.of n)) PtSSet.forgetPt) (ptI I)

/-- **The inclusion of a grade fibre is a Kan fibration.** -/
theorem fv_rlp (G : GradedGamma.{u}) (n : ℕ) (I : Vec n) : SSet.modelCategoryQuillen.J.rlp (fv G n I) :=
  MorphismProperty.of_isPullback (fibre_isPullback G n I).flip (ptI_rlp I)

/-- **Grade fibres of a BF-fibrant grading are Kan.** -/
theorem fibre_kan (G : GradedGamma.{u}) (hG : BFFib (gradeHom G)) (n : ℕ) (I : Vec n) : KanComplex (G.fiber n I) := by
  rw [KanLim.kanComplex_iff_of_isTerminal (RelNerve.toPt _) stdSimplex.isTerminalObj₀]
  have hf : SSet.modelCategoryQuillen.J.rlp (PtSSet.toSSet.map ((gradeHom G).hom.app (FinPt.of n))) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 ((fibration_iff _).2 (bfFib_app _ hG n))
  exact MorphismProperty.of_isPullback (fibre_isPullback G n I) hf

theorem fiberMap_fv {G G' : GradedGamma.{u}} (φ : GradedHom G G') (n : ℕ) (I : Vec n) :
    φ.fiberMap n I ≫ fv G' n I = fv G n I ≫ PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n)) := rfl

theorem fiberMap_isPullback {G G' : GradedGamma.{u}} (φ : GradedHom G G') (n : ℕ) (I : Vec n) :
    IsPullback (φ.fiberMap n I) (fv G n I) (fv G' n I) (PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n))) := by
  refine IsPullback.of_forall_isPullback_app fun K => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨rfl, fun x y h => Subtype.ext h.2, fun x₂ x₃ e => ⟨⟨x₃, ?_⟩, Subtype.ext e.symm, rfl⟩⟩
  exact (φ.grade_f n K x₃).symm.trans ((congrArg (G'.grade n K) e.symm).trans x₂.2)

/-- **Fibre maps of a levelwise mono are mono.** -/
theorem fiberMap_mono {G G' : GradedGamma.{u}} (φ : GradedHom G G') (n : ℕ) (I : Vec n)
    (h : Mono (PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n)))) : Mono (φ.fiberMap n I) := by
  have : Mono (fv G n I) := (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun _ _ e => Subtype.ext e
  have : Mono (φ.fiberMap n I ≫ fv G' n I) := by rw [fiberMap_fv]; infer_instance
  exact mono_of_mono _ (fv G' n I)

/-- **Fibre maps of a levelwise weak equivalence are weak equivalences** (right properness). -/
theorem fiberMap_weq {G G' : GradedGamma.{u}} (φ : GradedHom G G') (n : ℕ) (I : Vec n)
    (h : SSetW.IsWeakEquivalence (PtSSet.toSSet.map (φ.f.hom.app (FinPt.of n)))) :
    SSetW.IsWeakEquivalence (φ.fiberMap n I) := by
  have : HomotopicalAlgebra.Fibration (fv G' n I) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 (fv_rlp G' n I)
  exact StableAdams.SectionedFibrationClassification.simplicial_right_properness _ (fv G' n I) _ _ (fiberMap_isPullback φ n I) h

end Fibres

end StableAdams.ArithmeticFractureSquare.RigidReedyU
