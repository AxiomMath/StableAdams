/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.GLProjectionFactorization
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.RigidSection.GradedSmash
import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.BasepointFixed
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionProjection
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.SubsingletonObjectSpace
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint section of `π_G(𝕊)`

The basepoint section `s : GL^top(ℂ) → GL^top(ℂ, 𝕊)` sends `i` to the basepoint `ptX i` of `𝕊^i` (`∞` for `i > 0`, the
point `0` of `𝕊^0`) and keeps labels. Labels fix basepoints (`actX_ptX`) and basepoints smash to basepoints
(`GammaBar.tXs_pt`), so it is a strict graded functor satisfying the fixed-smash compatibilities.

* `secFunctor`, **`secTPC`**, `secFixedCompat`, **`rigSSec`**: the section, as a morphism of Γ-spaces with rigid sections.
* `secProj_eq_id`: `p ∘ s = 1` on `GL^top(ℂ)`, so `rigSSec ≫ rigSProj = 𝟙`.
* `projSecTPC`, `projSecFixedCompat`: the endomorphism `s ∘ p` of `GL^top(ℂ, 𝕊)`. It has identity label maps, so it
  fixes every zero-reset record (`MayGamma.pushFwd_fix`, `pushMor_fix`) and is the identity on every zero section.
* `isIso_emb_glNat`: every zero-support embedding of the rigid sections of `BGL^top(ℂ)` is an
  isomorphism.
-/

noncomputable section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.ForwardMay
  StableAdams.ConnectiveComplexKTheory.ForwardMay.KSub StableAdams.PolarDeformationRetraction

namespace StableAdams.EtaleHomotopyType.GLGamma

/-- **The basepoint section `GL^top(ℂ) → GL^top(ℂ, 𝕊)`.** -/
def secFunctor : ContPermFunctor glNatContPermCat glContPermCat where
  obMap (n : ℕ) := (⟨n, ptX n⟩ : GOb)
  morMap (f : GLMor) := mkM f.1 (ptX f.1) f.2
  continuous_obMap := continuous_of_discreteTopology (α := ℕ)
  continuous_morMap := continuous_sigma fun i =>
    continuous_sigmaMk.comp ((continuous_const : Continuous fun _ : MatrixUnits i => ptX i).prodMk continuous_id)
  src_morMap _ := rfl
  tgt_morMap (f : GLMor) := by
    change (⟨f.1, actX (ptX f.1) f.2⟩ : GOb) = ⟨f.1, ptX f.1⟩
    rw [actX_ptX]
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl
  obMap_unit := rfl
  obMap_tensor (a b : ℕ) := by
    change (⟨a + b, ptX (a + b)⟩ : GOb) = ⟨a + b, tXs (ptX a) (ptX b)⟩
    rw [GammaBar.tXs_pt]
  morMap_tensor (f g : GLMor) := by
    change mkM (f.1 + g.1) (ptX (f.1 + g.1)) (blockUnits f.1 g.1 (f.2, g.2)) =
      mkM (f.1 + g.1) (tXs (ptX f.1) (ptX g.1)) (blockUnits f.1 g.1 (f.2, g.2))
    rw [GammaBar.tXs_pt]
  morMap_sym (a b : ℕ) := by
    change mkM (a + b) (ptX (a + b)) (sigU a b) = mkM (a + b) (tXs (ptX a) (ptX b)) (sigU a b)
    rw [GammaBar.tXs_pt]

/-- **The section as a graded functor**: basepoints on objects, identity on labels. -/
def secTPC : GradedContPermFunctor glNatTPC glTPC where
  F := secFunctor
  fX i _ := ptX i
  fG _ := MonoidHom.id _
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

theorem secFixedCompat : FixedCompat glNatTPC_constantSymmetry glTPC_constantSymmetry secTPC where
  continuous_fX _ := continuous_const
  continuous_fG _ := continuous_id
  fX_pt _ := rfl
  fX_act i _ g := (actX_ptX (i := i) g).symm
  fX_tX i j _ _ := (GammaBar.tXs_pt i j).symm
  fG_tG _ _ _ _ := rfl
  fG_s i j := by
    rw [GammaSpaceRigidSections.choose_constantSymmetry, GammaSpaceRigidSections.choose_constantSymmetry]
    rfl

/-- **The section as a morphism of Γ-spaces with rigid sections.** -/
def rigSSec : GammaSpaceRigidSections.mayRigSObj glNatTPC_constantSymmetry pointedLabels_glNat ⟶
    GammaSpaceRigidSections.mayRigSObj glTPC_constantSymmetry pointedLabels_GL :=
  GammaSpaceRigidSections.rigSObjPush (hptP := pointedLabels_glNat) (hptQ := pointedLabels_GL) secFixedCompat

/-- `p ∘ s = 1` on `GL^top(ℂ)`. -/
theorem secProj_eq_id : secFunctor.comp projFunctor = ContPermFunctor.id glNatContPermCat := rfl

/-- **`s` followed by `p` is the identity** morphism of Γ-spaces with rigid sections. -/
theorem rigSSec_rigSProj : (show RigSHom rigSNat rigSGL from rigSSec).comp (show RigSHom rigSGL rigSNat from rigSProj) =
    RigSHom.id rigSNat := by
  refine RigSHom.ext (GradedHom.ext ?_)
  change maySingGammaMap secFunctor ≫ maySingGammaMap projFunctor = 𝟙 _
  rw [← maySingGammaMap_comp, secProj_eq_id, maySingGammaMap_id]

/-! ### The endomorphism `s ∘ p` of `GL^top(ℂ, 𝕊)` -/

/-- `s ∘ p` as a graded functor: every sphere coordinate goes to the basepoint, labels are kept. -/
def projSecTPC : GradedContPermFunctor glTPC glTPC where
  F := projFunctor.comp secFunctor
  fX i _ := ptX i
  fG _ := MonoidHom.id _
  obEquiv_obMap _ := rfl
  morEquiv_morMap _ := rfl

theorem projSecFixedCompat : FixedCompat glTPC_constantSymmetry glTPC_constantSymmetry projSecTPC where
  continuous_fX _ := continuous_const
  continuous_fG _ := continuous_id
  fX_pt _ := rfl
  fX_act i _ g := (actX_ptX (i := i) g).symm
  fX_tX i j _ _ := (GammaBar.tXs_pt i j).symm
  fG_tG _ _ _ _ := rfl
  fG_s _ _ := rfl

/-- `p` followed by `s` is the push of `s ∘ p`. -/
theorem rigSProj_rigSSec : (show RigSHom rigSGL rigSNat from rigSProj).comp (show RigSHom rigSNat rigSGL from rigSSec) =
    rigSPush (hptP := pointedLabels_GL) (hptQ := pointedLabels_GL) projSecFixedCompat := by
  refine RigSHom.ext (GradedHom.ext ?_)
  change maySingGammaMap projFunctor ≫ maySingGammaMap secFunctor = maySingGammaMap (projFunctor.comp secFunctor)
  rw [maySingGammaMap_comp]

/-- **`s ∘ p` fixes every zero-reset rigid record**: its restriction to the zero sections is the identity. -/
theorem pushRigidK_projSec_zero {n : ℕ} (J : Vec n) :
    GammaSpaceRigidSections.pushRigidK (hptP := pointedLabels_GL) (hptQ := pointedLabels_GL) projSecFixedCompat (toNG J) (zeroRS n) =
      idF _ :=
  kfext (fun a => Subtype.ext ((GammaSpaceRigidSections.pushOb_eq projSecFixedCompat a.1).trans
      (MayGamma.pushFwd_fix (projSecFixedCompat.toHom (hptP := pointedLabels_GL) (hptQ := pointedLabels_GL))
        (fun _ _ => rfl) _ (MayGamma.zeroRS_grade J) a.1 a.2)))
    fun f => Subtype.ext ((GammaSpaceRigidSections.pushArrF_eq projSecFixedCompat f.1).trans
      (MayGamma.pushMor_fix (projSecFixedCompat.toHom (hptP := pointedLabels_GL) (hptQ := pointedLabels_GL))
        (fun _ _ => rfl) _ (MayGamma.zeroRS_grade J) f.1 f.2.1 f.2.2))

theorem projSec_φ_zero (n : ℕ) (J : Vec n) :
    ((show RigSHom rigSGL rigSNat from rigSProj).comp (show RigSHom rigSNat rigSGL from rigSSec)).φ n J (zeroRS n) =
      𝟙 _ := by
  rw [rigSProj_rigSSec]
  change sdiag.map (GammaSpaceRigidSections.pushRigidK (hptP := pointedLabels_GL) (hptQ := pointedLabels_GL) projSecFixedCompat
    (toNG J) (zeroRS n)).nerveMap = 𝟙 _
  rw [pushRigidK_projSec_zero, nerveMap_idF, sdiag.map_id]

/-! ### The identification -/

/-- Every zero-support embedding of `BGL^top(ℂ)` is an isomorphism. -/
theorem isIso_emb_glNat (n : ℕ) (J : Vec n) : IsIso (rigSNat.emb n J (zeroRS n)) :=
  (mayRigS_allPts glNatTPC_constantSymmetry pointedLabels_glNat (fun _ => inferInstanceAs (Subsingleton PUnit))
    n J).1 (zeroRS n)

end StableAdams.EtaleHomotopyType.GLGamma
