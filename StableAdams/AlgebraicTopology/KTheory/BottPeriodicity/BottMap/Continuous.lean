module

public import StableAdams.AlgebraicTopology.KTheory.AdamsOperation.Telescope.Continuous
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Gluing continuous maps on `L × T` from the chain stages

For a locally compact space `L`, strictly compatible continuous maps on `L × stage` glue to a
continuous map on `L × T` (`glueGL`, **`glueTelL`**) which restricts to the given map on every
stage (`glueTelL_ιT`).
-/

noncomputable section

open Matrix Set Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom unitInterval
open StableAdams.ArithmeticFractureSquare.ClassicalAdams TauCeti

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

/-! ### Gluing on `L × T` -/

section GlueL

variable {L Y : Type*} [TopologicalSpace L] [LocallyCompactSpace L] [TopologicalSpace Y]
  (g : ∀ d k, C(L × YT d k, Y))
  (hg : ∀ d k, (g d (k + 1)).comp ((ContinuousMap.id L).prodMap (eT d k).hom) = g d k)

/-- The slice of the family at `l`. -/
def glueGL (l : L) (d : ℤ) (k : ℕ) : C(YT d k, Y) :=
  ⟨fun y => g d k (l, y), (g d k).continuous.comp (continuous_const.prodMk continuous_id)⟩

omit [LocallyCompactSpace L] in
include hg in
theorem glueGL_compat (l : L) (d : ℤ) (k : ℕ) :
    (glueGL g l d (k + 1)).comp (eT d k).hom = glueGL g l d k :=
  ContinuousMap.ext fun y => congrArg (fun F : C(L × YT d k, Y) => F (l, y)) (hg d k)

include hg in
theorem continuous_glueL : Continuous fun p : L × Tel => glueTelFun (glueGL g p.1) p.2 := by
  have hc : Continuous fun p : Tel × L => glueTelFun (glueGL g p.2) p.1 :=
    tel_prod_continuous_of_stage fun d k => ((g d k).continuous.comp continuous_swap).congr fun p =>
      (glueTelFun_ιT (glueGL g p.2) (glueGL_compat g hg p.2) d k p.1).symm
  exact hc.comp continuous_swap

/-- **Strictly compatible maps on `L × stage` glue to a continuous map on `L × T`.** -/
def glueTelL : C(L × Tel, Y) := ⟨fun p => glueTelFun (glueGL g p.1) p.2, continuous_glueL g hg⟩

theorem glueTelL_ιT (d : ℤ) (k : ℕ) :
    (glueTelL g hg).comp ((ContinuousMap.id L).prodMap (ιT d k).hom) = g d k :=
  ContinuousMap.ext fun p => glueTelFun_ιT (glueGL g p.1) (glueGL_compat g hg p.1) d k p.2

end GlueL

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
