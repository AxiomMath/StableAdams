module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Composition.PointedFiber
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.OrderedSmash.IndexedAppend
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.Parameter
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.IndexedSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.Shuffle StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem paste_fiber_chart {C : Type*} [Category C] {A B D E H Z : C}
    (k : A ⟶ B) (n : B ⟶ D) (r : D ⟶ E) (c : E ⟶ Z)
    (s : A ⟶ H) (a : H ⟶ D) (v : B ⟶ E) (w : H ⟶ Z)
    (h₁ : n ≫ r = v) (h₂ : k ≫ n = s ≫ a) (h₃ : a ≫ r ≫ c = w) :
    k ≫ v ≫ c = s ≫ w := by
  rw [← h₁, Category.assoc n, ← Category.assoc k, h₂, Category.assoc, h₃]

set_option maxHeartbeats 700000 in
theorem nativeMayChartedFiber_spectrum {r q : ℕ} (θ : ⦋r⦌ ⟶ ⦋q⦌) (s : (mayOperatorBar X) _⦋q⦌)
    (j : Fin (ULift.down (mayOperatorBarTagAt X s (θ.toOrderHom 0))).n) :
    let d := mayOperatorBarSkip X s (θ.toOrderHom 0)
    let l := fibL (fun k ↦ d.down.1 k.succ) j.succ
    let A := fun k ↦ nativePowerCotensor X q (nativeMaySlotRank X s k)
    nativeMayChartedFiber X θ s j = indexedSpectrumChart A l ≫ asCofSpectrumMap (nativePointedFiber X θ s j) := by
  intro d l A
  let is := mayOperatorBarFiberRanks X s (θ.toOrderHom 0) j
  let γ : C(simplexParameter q, SM X is.sum) :=
    (mayOperatorBarFiberRanks_sum X s (θ.toOrderHom 0) j).symm ▸ mayOperatorBarFiberLabel X s (θ.toOrderHom 0) j
  let S := fun i ↦ nativePowerCotensor X r i
  let Q := maySingularPower (smallPointed X) is.sum
  let h := mayOperatorBarFiberRank_target X θ s j
  let φ := cotensorRestriction (SSet.stdSimplex.{0}.map θ) Q
  let a := indexedNativePowerOperator X (nativeMaySlotRank X s) l γ
  let β := eqToHom (nativeChartedSlot_tensor X q (nativeMaySlotRank X s) l).symm
  let F := StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra.PointedSSet.fromSimplicialPointed ⋙ symmetricSuspension
  let e := eqToHom (congrArg S h)
  let c := eqToHom (congrArg (nativeChartedSlot X r) h)
  have he : F.map e = c :=
    eqToHom_map F (congrArg S h)
  have hg := maySingularPowerOperator_restrict X θ is γ
  have hc := indexedNativePower_spectrum X (q := q) (nativeMaySlotRank X s) l γ
  have hm : F.map (a ≫ φ ≫ e) = F.map a ≫ F.map φ ≫ F.map e :=
    (F.map_comp a (φ ≫ e)).trans (congrArg (F.map a ≫ ·) (F.map_comp φ e))
  have hf : F.map a ≫ F.map φ ≫ c = F.map (a ≫ φ ≫ e) :=
    (congrArg (fun u ↦ F.map a ≫ F.map φ ≫ u) he.symm).trans hm.symm
  exact paste_fiber_chart (C := CofSp) β (maySingularPowerOperator X is γ) (F.map φ) c
    (indexedSpectrumChart A l) (F.map a) (maySingularPowerOperatorOfSimplex X θ is γ) _ hg hc hf

end StableAdams.EvenPicardSpectrum.MayRectification
