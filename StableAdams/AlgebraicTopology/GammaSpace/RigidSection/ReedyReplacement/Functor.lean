module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.CoupledReplacement
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.IsReedyReplacementZeroSection
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Reconstruction
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Latching
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.Objectwise
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ReedyReplacement.ReedyFibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid Reedy replacement functor and its Reedy clauses

* the coupled replacement is pointed at `(𝟎, 0, 𝟎)`: there `r₀` is invertible (`r0_o0_iso`, maps of `𝓕(𝟎)` are unique),
  so `RX_A(𝟎,0,𝟎) → Ψ(cst 𝓑'_A)(𝟎,0,𝟎)` is invertible (`snd_o0_iso`) and the value is a point (`rx_sub`); `rxD A`;
* **`RF : RigSObj ⥤ RigSObj`**, `RF A = Φ(RX_A)` (the reconstruction `PtDiag.toObj`), on maps `homOf`;
* **`ηR : 𝟭 ⟶ RF`**, `ηR A = unitHom A ≫ homOf η'_A`, natural by `unitHom_natural` and naturality of `η'`;
* the Reedy clauses (2): `R_reedy_fibrant` (`RX_reedyFib`), `R_reedy_cof` (levelwise mono, `Latch.reedyCof_of_mono`)
  and `R_reedy_weak` (`η_weq`).
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.SectionedFibrationClassification.Reedy StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections SSet

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory Reedy.hasPushouts_of_small Reedy.hasPullbacks_of_small

/-! ### The point at `(𝟎, 0, 𝟎)` -/

/-- Maps of `𝓕(𝟎)` are unique. -/
theorem rs0_hom_ext {S T : RS 0} (f g : S ⟶ T) : f = g := by
  refine RigidSubset.hom_ext (Finset.ext fun x => ?_)
  rw [Subsingleton.elim x 0]
  exact iff_of_true f.base_mem g.base_mem

instance r0_o0_iso : IsIso (r0 o0) :=
  ⟨⟨i0 o0, by
    change rigC vec00 (retr (zeroRS_le 0 (fullRS 0))) ≫ rigC vec00 (incl (zeroRS_le 0 (fullRS 0))) = 𝟙 o0
    rw [rig_comp, rs0_hom_ext (retr (zeroRS_le 0 (fullRS 0)) ≫ incl (zeroRS_le 0 (fullRS 0))) (𝟙 _), rig_id], i0_r0 o0⟩⟩

instance snd_o0_iso (A : RigSObj.{u}) : IsIso (((pullback.snd res0F q0F).app A).app o0) := by
  have : IsIso ((res0F.app A).app o0) := Functor.map_isIso (Holim.MS (Y'F.obj A)) (r0 o0)
  exact (pb_at A o0).isIso_snd_of_isIso

theorem rx_sub (A : RigSObj.{u}) (K : SimplexCategoryᵒᵖ) : Subsingleton (((RXF.obj A).obj o0).obj K) := by
  refine ⟨fun x y => ?_⟩
  have hinj : Function.Injective ((((pullback.snd res0F q0F).app A).app o0).app K) :=
    ((isIso_iff_bijective _).1 (inferInstance : IsIso ((((pullback.snd res0F q0F).app A).app o0).app K))).1
  exact hinj (@Subsingleton.elim _ ((PtDiag.psiD (cstObj (Bp A))).sub K) _ _)

/-- **The coupled replacement as a pointed `RigC.{u}`-diagram.** -/
def rxD (A : RigSObj.{u}) : PtDiag := ⟨RXF.obj A, ((ηF.app A).app o0).app _ (PtDiag.Unit.pt0 A), rx_sub A⟩

/-! ### The functor `R` and the unit `η` -/

/-- **The rigid Reedy replacement functor** `R A = Φ(RX_A)`. -/
def RF : RigSObj.{u} ⥤ RigSObj.{u} where
  obj A := (rxD A).toObj
  map h := PtDiag.homOf (D := rxD _) (D' := rxD _) (RXF.map h)
  map_id A := by
    change PtDiag.homOf (D := rxD A) (D' := rxD A) (RXF.map (𝟙 A)) = RigSHom.id _
    rw [RXF.map_id]
    exact PtDiag.homOf_id
  map_comp h k := by
    change PtDiag.homOf (D := rxD _) (D' := rxD _) (RXF.map (h ≫ k)) = (PtDiag.homOf (D := rxD _) (D' := rxD _) (RXF.map h)).comp (PtDiag.homOf (D := rxD _) (D' := rxD _) (RXF.map k))
    rw [RXF.map_comp]
    exact PtDiag.homOf_comp (D := rxD _) (D' := rxD _) (D'' := rxD _) _ _

theorem rigS_assoc {G₁ G₂ G₃ G₄ : GradedGamma.{u}} {X₁ : RigS G₁} {X₂ : RigS G₂} {X₃ : RigS G₃} {X₄ : RigS G₄}
    (h : RigSHom X₁ X₂) (k : RigSHom X₂ X₃) (l : RigSHom X₃ X₄) : (h.comp k).comp l = h.comp (k.comp l) :=
  RigSHom.ext (GradedHom.ext (Category.assoc h.base.f k.base.f l.base.f))

/-- The component `A → R A`. -/
def ηApp (A : RigSObj.{u}) : RigSHom A.X (rxD A).RSs :=
  (PtDiag.Unit.unitHom A).comp (PtDiag.homOf (D := PtDiag.psiD A) (D' := rxD A) (ηF.app A))

/-- **The unit `η : 𝟭 ⟶ R`.** -/
def ηR : 𝟭 RigSObj.{u} ⟶ RF where
  app A := ηApp A
  naturality A B h := by
    change RigSHom.comp (h : RigSHom A.X B.X) (ηApp B) =
      (ηApp A).comp (PtDiag.homOf (D := rxD A) (D' := rxD B) (RXF.map h))
    symm
    unfold ηApp
    rw [rigS_assoc]
    have e1 : (PtDiag.homOf (D := PtDiag.psiD A) (D' := rxD A) (ηF.app A)).comp
        (PtDiag.homOf (D := rxD A) (D' := rxD B) (RXF.map h)) =
        (PtDiag.homOf (D := PtDiag.psiD A) (D' := PtDiag.psiD B) (PsiMap h)).comp
          (PtDiag.homOf (D := PtDiag.psiD B) (D' := rxD B) (ηF.app B)) := by
      refine (PtDiag.homOf_comp (D := PtDiag.psiD A) (D' := rxD A) (D'' := rxD B) _ _).symm.trans ?_
      refine Eq.trans ?_ (PtDiag.homOf_comp (D := PtDiag.psiD A) (D' := PtDiag.psiD B) (D'' := rxD B) _ _)
      exact congrArg _ (ηF.naturality h).symm
    rw [e1, ← rigS_assoc, PtDiag.Unit.unitHom_natural, rigS_assoc]

/-! ### The Reedy clauses -/

theorem ηR_φ (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n) :
    (secNat (ηR.app A) n I).app S = (ηF.app A).app (RigC.mk ⟨n, I, S⟩) := Category.id_comp _

/-- **Clause (2a): every `S ↦ (R A)_I^S` is Reedy fibrant.** -/
theorem R_reedy_fibrant (A : RigSObj.{u}) (n : ℕ) (I : Vec n) :
    Reedy.reedyFib (r := rsReedy n) (C := SSet.{u}) (terminal.from ((RF.obj A).X.sec n I)) :=
  RX_reedyFib n A I

instance ηR_mono (A : RigSObj.{u}) (n : ℕ) (I : Vec n) (S : RS n) : Mono ((secNat (ηR.app A) n I).app S) := by
  rw [ηR_φ]
  exact η_mono A _

/-- **Clause (2b): `η` is a Reedy cofibration.** -/
theorem R_reedy_cof (A : RigSObj.{u}) (n : ℕ) (I : Vec n) :
    Reedy.reedyCof (r := rsReedy n) (C := SSet.{u}) (secNat (ηR.app A) n I) :=
  Latch.reedyCof_of_mono _

/-- **Clause (2c): `η` is a levelwise (Reedy) weak equivalence.** -/
theorem R_reedy_weak (A : RigSObj.{u}) (n : ℕ) (I : Vec n) :
    Reedy.reedyW (C := SSet.{u}) (secNat (ηR.app A) n I) := fun S => by
  change SSetW.IsWeakEquivalence ((secNat (ηR.app A) n I).app S)
  rw [ηR_φ]
  exact η_weq A _

end StableAdams.ArithmeticFractureSquare.RigidReedyU.Constr
