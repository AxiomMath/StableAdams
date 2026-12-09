module

public import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory AlgebraicTopology TauCeti

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

theorem homology_scalar_of_semiconjugacy {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (e : ContinuousMap.HomotopyEquiv A B) (f : C(A, A)) (g : C(B, B))
    (hfg : e.toFun.comp f = g.comp e.toFun) (n k : ℕ)
    (hg : ∀ y, ContinuousMap.singularHomologyMap ℤ n g y = k • y)
    (x : ((singularChains ℤ).obj (TopCat.of A)).homology n) :
    ContinuousMap.singularHomologyMap ℤ n f x = k • x := by
  apply (e.bijective_singularHomologyMap ℤ n).injective
  calc
    ContinuousMap.singularHomologyMap ℤ n e.toFun
        (ContinuousMap.singularHomologyMap ℤ n f x) =
        ContinuousMap.singularHomologyMap ℤ n g
          (ContinuousMap.singularHomologyMap ℤ n e.toFun x) := by
      rw [← ContinuousMap.singularHomologyMap_comp, hfg,
        ContinuousMap.singularHomologyMap_comp]
    _ = k • ContinuousMap.singularHomologyMap ℤ n e.toFun x := hg _
    _ = ContinuousMap.singularHomologyMap ℤ n e.toFun (k • x) := (map_nsmul _ k x).symm

end StableAdams.SuspendedPowerMapDegree
