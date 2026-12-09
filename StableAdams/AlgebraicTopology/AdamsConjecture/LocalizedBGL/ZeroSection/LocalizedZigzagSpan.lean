module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.LocalizationFunctoriality
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.GLProjection
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.GLBasepointSection
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Special
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.UniverseLift

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle
open StableAdams.EtaleHomotopyType.GLGamma StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open private zeroSectionToFiber from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
open private isIso_zeroSectionToFiber from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
open private zeroSectionToFiber_naturality
  from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.ArithmeticFractureSquare.Coherent

abbrev bglNatRigid : RigSObj.{0} :=
  mayRigSObj glNatTPC_constantSymmetry pointedLabels_glNat

private abbrev bglSphereRigid : RigSObj.{0} :=
  mayRigSObj StableAdams.ConnectiveComplexKTheory.Graded.glTPC_constantSymmetry StableAdams.ConnectiveComplexKTheory.Graded.pointedLabels_GL

/-- **Example 3.14** (Kitchloo). The `Γ`-space with rigid sections `BGL^top(ℂ, S)`: May's construction on
the graded topological permutative category `GL^top(ℂ, S)`, whose objects are the spheres
`S^{2n} = (ℂⁿ)⁺` and whose morphisms come from the action of `GL_n(ℂ)` in its usual topology, with
block sum and smash product. Lifted to universe one. -/
abbrev compactifiedGLRigidSections : RigSObj.{1} := rigULF.obj bglSphereRigid

private theorem rigSProj_zero_isIso (n : ℕ) (I : Vec n) :
    IsIso ((show RigSHom rigSGL rigSNat from rigSProj).φ n I (zeroRS n)) := by
  let f := (show RigSHom rigSGL rigSNat from rigSProj)
  let g := (show RigSHom rigSNat rigSGL from rigSSec)
  have hleft : f.φ n I (zeroRS n) ≫ g.φ n I (zeroRS n) = 𝟙 _ := projSec_φ_zero n I
  have hright : g.φ n I (zeroRS n) ≫ f.φ n I (zeroRS n) = 𝟙 _ :=
    congrArg (fun h : RigSHom rigSNat rigSNat => h.φ n I (zeroRS n)) rigSSec_rigSProj
  exact ⟨⟨g.φ n I (zeroRS n), hleft, hright⟩⟩

def ztWeakBGLNatLeg : ztWeakSource ⟶ rigULF.obj bglNatRigid :=
  ztWeakSphereLeg ≫ rigULF.map (show bglSphereRigid ⟶ bglNatRigid from rigSProj)

theorem ztWeakBGLNatLeg_zeroWeak (n : ℕ) (I : Vec n) :
    SSetW.IsWeakEquivalence ((show RigSHom _ _ from ztWeakBGLNatLeg).φ n I (zeroRS n)) := by
  letI := rigSProj_zero_isIso n I
  exact (ztWeakSphereLeg_isEquiv n I (zeroRS n)).comp
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _
      (SSetW.isWeakEquivalence_of_isIso
        ((show RigSHom rigSGL rigSNat from rigSProj).φ n I (zeroRS n))))

private theorem zeroNat_levelWeak_of_zeroWeak {A B : RigSObj.{u}} (h : RigSHom A.X B.X)
    (hw : ∀ n I, SSetW.IsWeakEquivalence (h.φ n I (zeroRS n))) :
    GammaSpace.IsLevelWeakEquivalence (RigSHom.zeroNat h).hom := by
  refine StableAdams.ConnectiveComplexKTheory.MayGamma.GradedHom.level_weak (RigSHom.zeroNatGraded h) ?_
  intro n I
  letI := isIso_zeroSectionToFiber A.X n I
  letI := isIso_zeroSectionToFiber B.X n I
  have hf : SSetW.IsWeakEquivalence (zeroSectionToFiber A.X n I) := SSetW.isWeakEquivalence_of_isIso _
  have hg : SSetW.IsWeakEquivalence (zeroSectionToFiber B.X n I) := SSetW.isWeakEquivalence_of_isIso _
  refine SSetW.IsWeakEquivalence.of_comp_right hf ?_
  rw [zeroSectionToFiber_naturality]
  exact (hw n I).comp hg

private abbrev topRow (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) : RigSObj.{1} :=
  glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) e

def localizedZTWeakRowZero (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    GradedHom (componentwisePLocalization p ztWeakSource).X.zeroGraded (componentwisePLocalization p (topRow e)).X.zeroGraded :=
  plObjZeroMapExact p (ztWeakRowLeg e)

theorem localizedZTWeakRowZero_levelWeak (p : ℕ) [Fact p.Prime] (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    GammaSpace.IsLevelWeakEquivalence (localizedZTWeakRowZero p e).f.hom :=
  zeroNat_levelWeak_of_rigidEquiv (plObjMapExact p (ztWeakRowLeg e))
    (plObjMapExact_isEquiv p (ztWeakRowLeg e) (ztWeakRowLeg_isEquiv e))

def localizedZTWeakBGLNatZero (p : ℕ) [Fact p.Prime] :
    GradedHom (componentwisePLocalization p ztWeakSource).X.zeroGraded (componentwisePLocalization p (rigULF.obj bglNatRigid)).X.zeroGraded :=
  plObjZeroMapExact p ztWeakBGLNatLeg

theorem localizedZTWeakBGLNatZero_levelWeak (p : ℕ) [Fact p.Prime] :
    GammaSpace.IsLevelWeakEquivalence (localizedZTWeakBGLNatZero p).f.hom := by
  apply zeroNat_levelWeak_of_zeroWeak (show RigSHom _ _ from plObjMapExact p ztWeakBGLNatLeg)
  intro n I
  rw [plObjMapExact_section]
  exact weq_pU_map p _ (weq_SR_map _ (ztWeakBGLNatLeg_zeroWeak n I))

/-- **Theorem 5.10, first property** (Kitchloo). The topological model, the `p`-localized analytic
`(𝒟, GL)` row, is weakly equivalent, as a `Γ`-space with rigid sections, to the `p`-localization of
the `Γ`-space with rigid sections `BGL^top(ℂ, S)` of Example 3.14. -/
theorem localizedTopRow_weaklyEquivalent_compactifiedGL (p : ℕ) [Fact p.Prime]
    (e : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) :
    RigSObj.WeaklyEquivalent (componentwisePLocalization p (topRow e))
      (componentwisePLocalization p compactifiedGLRigidSections) :=
  .trans _ _ _
    (.symm _ _ (.rel _ _ ⟨plObjMapExact p (ztWeakRowLeg e),
      plObjMapExact_isEquiv p (ztWeakRowLeg e) (ztWeakRowLeg_isEquiv e)⟩))
    (.rel _ _ ⟨plObjMapExact p ztWeakSphereLeg,
      plObjMapExact_isEquiv p ztWeakSphereLeg ztWeakSphereLeg_isEquiv⟩)

end StableAdams.ArithmeticFractureSquare.Coherent
