module

public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.Category
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.FrameActionToGrassmannian
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeTransition
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The telescope leg `B_sing 𝒯fr → Sing T`

* **`continuous_padS`**, **`continuous_padT`**: the stage embeddings of the telescope are continuous;
* **`t2_Tel`**, **`ucg_Tel`**: the virtual-rank telescope `T` is Hausdorff and compactly generated;
* **`telFun : 𝒯fr → idCat T`**: the telescope point, as a continuous functor to the identity category (it is constant
  along arrows, `telPt_src_tgt`);
* **`frTelMap : B_sing 𝒯fr ⟶ Sing T`**, via `idSingIso`.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

theorem continuous_ginf_val (k : ℕ) : Continuous fun P : Ginf k => P.1 :=
  Union.continuous_of_stg _ fun N => continuous_padG k N

/-- **The stable placement `padS k` is continuous.** -/
theorem continuous_padS (k : ℕ) : Continuous (padS k) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold padS
  split_ifs
  · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_ginf_val k))
  · exact continuous_const
  · exact continuous_const

/-- **The telescope stage embeddings are continuous.** -/
theorem continuous_padT (k : ℕ) : Continuous (padT k) :=
  continuous_sigma fun n => (continuous_const (y := ((n : ℤ) - k))).prodMk (continuous_padS n)

/-- **The telescope is Hausdorff.** -/
instance t2_Tel : T2Space Tel := Union.t2_Un _ continuous_padT

/-- **The telescope is compactly generated.** -/
instance ucg_Tel : UCompactlyGeneratedSpace.{0} Tel := Union.uCompactlyGenerated_Un _

/-- **The telescope point as a continuous functor `𝒯fr → idCat T`.** -/
def telFun : ContArrowFunctor frCat (idCat Tel) where
  obMap x := telPt (show FrOb from x)
  morMap p := telPt (frSrc (show PushDom from p))
  continuous_obMap := continuous_telPt.comp (continuous_kspace_val (Y := FrOb))
  continuous_morMap := (continuous_telPt.comp (continuous_kspace_val (Y := FrOb))).comp frCat.continuous_src
  src_morMap _ := rfl
  tgt_morMap _ := (telPt_src_tgt _).symm
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- **The telescope leg `B_sing 𝒯fr ⟶ Sing T`.** -/
def frTelMap : frCat.singNerve ⟶ TopCat.toSSet.obj (TopCat.of Tel) :=
  telFun.singNerveMap ≫ (idSingIso (Y := Tel)).hom

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
