module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.SectionMapRigidLift
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.HausdorffPermutativeStructure
public import StableAdams.AlgebraicTopology.GammaSpace.Special.LevelEquivalenceInvariance
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.Equivalence
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.LegsEquivalence
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.AlgebraicTopology.GammaSpace.May.InversePair.Special
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.Coherent

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.Coherent

universe u

private def zeroSectionToFiber {G : GradedGamma.{u}} (X : RigS G) (n : ℕ) (I : Vec n) :
    (X.sec n I).obj (zeroRS n) ⟶ X.zeroGraded.fiber n I where
  app K := TypeCat.ofHom fun y =>
    ⟨⟨((X.emb n I (zeroRS n)).app K y).1, ⟨I, y, rfl⟩⟩,
      ((X.emb n I (zeroRS n)).app K y).2⟩
  naturality K L θ := ConcreteCategory.hom_ext _ _ fun y => by
    apply Subtype.ext
    apply Subtype.ext
    change ((X.emb n I (zeroRS n)).app L (((X.sec n I).obj (zeroRS n)).map θ y)).1 =
      ((G.fiber n I).map θ ((X.emb n I (zeroRS n)).app K y)).1
    exact congrArg Subtype.val (NatTrans.naturality_apply (X.emb n I (zeroRS n)) θ y)

private theorem isIso_zeroSectionToFiber {G : GradedGamma.{u}} (X : RigS G) (n : ℕ) (I : Vec n) :
    IsIso (zeroSectionToFiber X n I) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun K => (isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · intro x y h
    have hi := (mono_iff_injective ((X.emb n I (zeroRS n)).app K)).1
      ((NatTrans.mono_iff_mono_app _).1 inferInstance K)
    apply hi
    apply Subtype.ext
    have hVal := congrArg (fun z : (X.zeroGraded.fiber n I).obj K => z.1.1) h
    change ((X.emb n I (zeroRS n)).app K x).1 = ((X.emb n I (zeroRS n)).app K y).1 at hVal
    exact hVal
  · intro y
    obtain ⟨J, z, hz⟩ := y.1.2
    have hJ : J = I := ((X.emb n J (zeroRS n)).app K z).2.symm.trans
      ((congrArg (G.grade n K) hz).trans y.2)
    subst J
    refine ⟨z, Subtype.ext (Subtype.ext ?_)⟩
    change ((X.emb n I (zeroRS n)).app K z).1 = y.1.1
    exact hz

private theorem zeroSectionToFiber_naturality {A B : RigSObj.{u}} (h : RigSHom A.X B.X)
    (n : ℕ) (I : Vec n) :
    zeroSectionToFiber A.X n I ≫ (RigSHom.zeroNatGraded h).fiberMap n I =
      h.φ n I (zeroRS n) ≫ zeroSectionToFiber B.X n I :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun y => by
    apply Subtype.ext
    apply Subtype.ext
    change ((A.X.emb n I (zeroRS n) ≫ h.base.fiberMap n I).app K y).1 =
      ((h.φ n I (zeroRS n) ≫ B.X.emb n I (zeroRS n)).app K y).1
    exact congrArg Subtype.val (RigS.appEq (h.φ_emb n I (zeroRS n)).symm K y))

theorem zeroNat_levelWeak_of_rigidEquiv {A B : RigSObj.{u}} (h : A ⟶ B)
    (hw : RigSObj.IsEquiv h) :
    GammaSpace.IsLevelWeakEquivalence (RigSHom.zeroNat (show RigSHom A.X B.X from h)).hom := by
  refine StableAdams.ConnectiveComplexKTheory.MayGamma.GradedHom.level_weak
    (RigSHom.zeroNatGraded (show RigSHom A.X B.X from h)) ?_
  intro n I
  letI := isIso_zeroSectionToFiber A.X n I
  letI := isIso_zeroSectionToFiber B.X n I
  have hf : SSetW.IsWeakEquivalence (zeroSectionToFiber A.X n I) := SSetW.isWeakEquivalence_of_isIso _
  have hg : SSetW.IsWeakEquivalence (zeroSectionToFiber B.X n I) := SSetW.isWeakEquivalence_of_isIso _
  refine SSetW.IsWeakEquivalence.of_comp_right hf ?_
  rw [zeroSectionToFiber_naturality]
  exact (hw n I (zeroRS n)).comp hg

private abbrev sphereGL : RigSObj.{0} :=
  mayRigSObj StableAdams.ConnectiveComplexKTheory.Graded.glTPC_constantSymmetry
    StableAdams.ConnectiveComplexKTheory.Graded.pointedLabels_GL

private abbrev topRow (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) : RigSObj.{1} :=
  glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) e

abbrev ztWeakSource : RigSObj.{1} := rigULF.obj rigSY

def ztWeakRowLeg (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) : ztWeakSource ⟶ topRow e :=
  rigULF.map aRigY ≫ betaGL e

theorem ztWeakRowLeg_isEquiv (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    RigSObj.IsEquiv (ztWeakRowLeg e) :=
  isEquiv_comp (isEquiv_rigULF_map aRigY isEquiv_aRigY) (isEquiv_betaGL e)

def ztWeakSphereLeg : ztWeakSource ⟶ rigULF.obj sphereGL := rigULF.map bRigY

theorem ztWeakSphereLeg_isEquiv : RigSObj.IsEquiv ztWeakSphereLeg :=
  isEquiv_rigULF_map bRigY isEquiv_bRigY

end StableAdams.ArithmeticFractureSquare.Coherent
