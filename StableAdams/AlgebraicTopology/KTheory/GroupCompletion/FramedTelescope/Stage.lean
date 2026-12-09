module

public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.Stabilization
public import StableAdams.AlgebraicTopology.KTheory.Connective.LevelOne.UnitaryBarCoproduct
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.TelescopeLeg
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Comma
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The framed stages `F∞(n) ⋊ U(n) → 𝒯fr`

The frame action category `F∞(n) ⋊ U(n)` (`W_n`) maps to `𝒯fr` at every stage `k`:

* **`framePush_stage`**: pushing a frame along the stage arrow `stageArr k u` is the right action `V ↦ V u`;
* **`frStage k n`**: `V ↦ (k, V)`, `(V, u) ↦ (stageArr k u, V)`;
* **`frStage_forget`**: `frStage k n ⋙ (𝒯fr → 𝒯) = actionProj ⋙ barInc n ⋙ stageT k`, strictly;
* **`frStage_tel`**: `frStage k n ⋙ telFun = qFunctor n ⋙ idMap (stgT k ∘ ι_n)`, strictly: the framed stage lies over
  the stage-`k` inclusion `G∞(n) → T` of the telescope.
-/

noncomputable section

open CategoryTheory Topology StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded StableAdams.PolarDeformationRetraction

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ConnectiveComplexKTheory.HomologicalFibre

theorem eW_self (a : ℕ) : eW a a = 0 := by
  funext i j; simp only [eW, Pi.zero_apply]; split_ifs <;> first | rfl | omega

/-- **Pushing a frame along a stage arrow is the right action.** -/
theorem framePush_stage (k n : ℕ) (u : U n) (W : ℕ → ℕ → ℂ) :
    framePush (stageArr k ⟨n, u⟩) W = mmV n W (valU u) := by
  unfold framePush
  have hN : (stageArr k ⟨n, u⟩).N - (stageArr k ⟨n, u⟩).n = 0 := Nat.sub_self _
  rw [hN, shV_zero, stageArr_alpha, ctV_ctV, show (stageArr k ⟨n, u⟩).n = (stageArr k ⟨n, u⟩).N from rfl,
    eW_self, mmV_zero_left, add_zero]
  rfl

theorem vF_actInf {n : ℕ} (V : Finf n) (u : UG (Fin n)) :
    vF n (actInf V u).1 = mmV n (vF n V.1) (valU (show U n from u)) := by
  funext i j
  simp only [vF, mmV, valU, mext]
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    change ∑ b, V.1 i b * (u : Matrix (Fin n) (Fin n) ℂ) b ⟨j, hj⟩ = _
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [b.2]
  · simp only [hj, ↓reduceDIte]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    simp

variable (k n : ℕ)

/-- The framed stage arrow. -/
def frStageArr (p : Finf n × UG (Fin n)) : PushDom :=
  ⟨(⟨stageArr k ⟨n, p.2⟩, (stageArr_mem k _).1⟩, ⟨n, p.1⟩), rfl⟩

theorem pushD_frStageArr (p : Finf n × UG (Fin n)) :
    pushD (frStageArr k n p) = ⟨n, actInf p.1 p.2⟩ := by
  refine fsig_ext rfl ?_
  change vF _ (pushS _ _ _ _).2.1 = vF n (actInf p.1 p.2).1
  rw [vF_pushS, vF_actInf]
  exact framePush_stage k n p.2 _

theorem continuous_frStageArr : Continuous (frStageArr k n) := by
  have hs : Continuous fun u : UG (Fin n) => stageArr k ⟨n, u⟩ :=
    (stageF k).continuous_morMap.comp (continuous_sigmaMk (σ := fun i => U i))
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (hs.comp continuous_snd) _)
    ((continuous_sigmaMk (σ := fun i => Finf i)).comp continuous_fst)) _

/-- **The framed stage `F∞(n) ⋊ U(n) → 𝒯fr`.** -/
def frStage : ContArrowFunctor (frameAction n).actionCat frCat where
  obMap V := ((0 + k, ⟨n, V⟩) : FrOb)
  morMap p := frStageArr k n (show Finf n × UG (Fin n) from p)
  continuous_obMap := by
    have := (frameAction n).actionCat.cgOb
    exact toK (Y := FrOb) (continuous_const.prodMk (continuous_sigmaMk (σ := fun i => Finf i)))
  continuous_morMap := by
    have := (frameAction n).actionCat.cgMor
    exact toK (Y := PushDom) ((continuous_frStageArr k n).comp continuous_kspace_val)
  src_morMap _ := rfl
  tgt_morMap p := Prod.ext rfl (pushD_frStageArr k n _)
  morMap_ident V := pushDom_ext ((stageF k).morMap_ident n) rfl
  morMap_comp p q h := pushDom_ext ((stageF k).morMap_comp ⟨n, (show Finf n × UG (Fin n) from p).2⟩
    ⟨n, (show Finf n × UG (Fin n) from q).2⟩ rfl) rfl

/-- **The framed stage lies over the stage of `𝒯`.** -/
theorem frStage_forget :
    (frStage k n).comp frForget = ((actionProj (frameAction n)).comp (barInc n)).comp (stageT k) :=
  ContArrowFunctor.ext' rfl rfl

/-- The stage-`k` inclusion `G∞(n) → T`. -/
def stgGC : C(Ginf n, Tel) := ⟨fun P => stgT (0 + k) ⟨n, P⟩,
  (Union.continuous_stg _ _).comp (continuous_sigmaMk (σ := fun i => Ginf i))⟩

/-- **The framed stage lies over the stage-`k` inclusion of `G∞(n)` in the telescope.** -/
theorem frStage_tel : (frStage k n).comp telFun = (qFunctor n).comp (idMap (stgGC k n)) :=
  ContArrowFunctor.ext' rfl rfl

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
