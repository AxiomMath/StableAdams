module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.LocalizedZigzagSpan
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.GradedGammaSpace
import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.ZeroGrade
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.EtaleHomotopyType.GLGamma
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.ArithmeticFractureSquare.Coherent
open private zeroSectionToFiber from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
open private isIso_zeroSectionToFiber from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

private theorem fwd_zero_subsingleton {A : Type} [DecidableEq A] [Fintype A] {a₀ : A}
    (P : FixedSmashData.{0}) (I : NatGrade A a₀) (hI : ∀ i, I i = 0) :
    Subsingleton (fwdK P I).Ob ∧ Subsingleton (fwdK P I).Mor := by
  have hmu (S : RigidSubset A a₀) : mu I S = 0 := by simp [mu, hI]
  letI hV (S : RigidSubset A a₀) : Subsingleton (P.V (mu I S)) := by
    rw [hmu]
    exact P.subsingleton_V_zero
  letI hM (S : RigidSubset A a₀) : Subsingleton (P.M (mu I S)) := by
    rw [hmu]
    exact P.subsingleton_M_zero
  letI : Subsingleton (FwdRec P I) :=
    ⟨fun a b => Prod.ext (funext fun S => (hV S).elim _ _)
      (funext fun S => (hM _).elim _ _)⟩
  letI : Subsingleton (ArrRec P I) :=
    ⟨fun a b => Prod.ext (Subsingleton.elim _ _) (Prod.ext (Subsingleton.elim _ _)
      (funext fun S => (hM S).elim _ _))⟩
  exact ⟨fwdRec_injective.subsingleton, arrRaw_injective.subsingleton⟩

theorem bglNatZeroGradeFiber_lsub (n : ℕ) :
    LSub (bglNatRigid.G.fiber n (zv (FinPt.of n))) := by
  let I : Vec n := zv (FinPt.of n)
  let C := fwdKI glNatTPC_constantSymmetry pointedLabels_glNat I
  obtain ⟨hOb, hMor⟩ := fwd_zero_subsingleton
    (P' glNatTPC_constantSymmetry pointedLabels_glNat) (toNG I) (fun _ => rfl)
  letI : Subsingleton C.Ob := hOb
  letI : Subsingleton C.Mor := hMor
  intro K
  let e := fiberIso StableAdams.ConnectiveComplexKTheory.KGeom.glNatTPC glNatTPC_constantSymmetry pointedLabels_glNat I
  letI : Subsingleton ((fwdSing StableAdams.ConnectiveComplexKTheory.KGeom.glNatTPC glNatTPC_constantSymmetry pointedLabels_glNat I).obj K) :=
    StableAdams.ConnectiveComplexKTheory.MayGamma.subsingleton_singNerve C K
  exact ((isIso_iff_bijective (e.hom.app K)).1 inferInstance).1.subsingleton

private theorem liftedBGLNatZeroSection_lsub (n : ℕ) (S : RS n) :
    LSub (((rigULF.obj bglNatRigid).X.sec n (zv (FinPt.of n))).obj S) := by
  let I : Vec n := zv (FinPt.of n)
  intro K
  letI : Subsingleton ((bglNatRigid.G.fiber n I).obj K) := bglNatZeroGradeFiber_lsub n K
  let f := bglNatRigid.X.emb n I S
  have hf : Function.Injective (f.app K) := (CategoryTheory.mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app f).1 inferInstance K)
  letI : Subsingleton (((bglNatRigid.X.sec n I).obj S).obj K) := hf.subsingleton
  change Subsingleton (ULift.{1} (((bglNatRigid.X.sec n I).obj S).obj K))
  exact ⟨fun x y => ULift.ext (Subsingleton.elim x.down y.down)⟩

theorem localizedBGLNatZeroBottom_lsub (p : ℕ) [Fact p.Prime] (n : ℕ) :
    LSub (((componentwisePLocalization p (rigULF.obj bglNatRigid)).X.sec n (zv (FinPt.of n))).obj (zeroRS n)) := by
  let A := rigULF.obj bglNatRigid
  let I : Vec n := zv (FinPt.of n)
  let v := (secPt A n ≫ (A.X.sec n I).map (retr (zeroRS_le n (fullRS n)))).app
    (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
  exact (StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU.lsub_componentwisePLocalization_sec p A I (zeroRS n)
    (liftedBGLNatZeroSection_lsub n _) v).1

theorem localizedBGLNatZeroGradeFiber_lsub (p : ℕ) [Fact p.Prime] (n : ℕ) :
    LSub ((componentwisePLocalization p (rigULF.obj bglNatRigid)).X.zeroGraded.fiber n (zv (FinPt.of n))) := by
  let X := (componentwisePLocalization p (rigULF.obj bglNatRigid)).X
  let I : Vec n := zv (FinPt.of n)
  let f := zeroSectionToFiber X n I
  letI : IsIso f := isIso_zeroSectionToFiber X n I
  intro K
  letI : Subsingleton (((X.sec n I).obj (zeroRS n)).obj K) :=
    localizedBGLNatZeroBottom_lsub p n K
  exact ((isIso_iff_bijective ((inv f).app K)).1 inferInstance).1.subsingleton

end StableAdams.ArithmeticFractureSquare.Coherent
