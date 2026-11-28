module

public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Totient

@[expose] public section

open CategoryTheory
open TauCeti
open TauCeti.TopCat HurewiczOne

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

theorem loopClass_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) {x : X}
    (γ : Path x x) :
    (HomologicalComplex.homologyMap ((singularChains ℤ).map f) 1)
        (H₁AddEquivHomology ℤ X (loopClass ℤ γ)) =
      H₁AddEquivHomology ℤ Y (loopClass ℤ (γ.map f.hom.continuous)) := by
  let K := (singularChains ℤ).obj X
  let L := (singularChains ℤ).obj Y
  let φ := (singularChains ℤ).map f
  have hc : K.d 1 0 (pathChain ℤ γ.toContinuousMap) = 0 := by
    rw [singularChains_d_pathChain]
    simp
  let z := K.moduleCatCyclesMk (pathChain ℤ γ.toContinuousMap) 0 (by simp) hc
  have hz : (K.iCycles 1).hom z = pathChain ℤ γ.toContinuousMap :=
    K.iCycles_moduleCatCyclesMk 1 _ 0 (by simp) hc
  rw [H₁AddEquivHomology_loopClass γ z hz]
  have hm := congrArg (fun g => g.hom z) (HomologicalComplex.homologyπ_naturality φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hm
  rw [hm]
  symm
  apply H₁AddEquivHomology_loopClass
  have hi := congrArg (fun g => g.hom z) (HomologicalComplex.cyclesMap_i φ 1)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hi
  rw [hi, hz, singularChains_map_f_pathChain]
  rfl

end StableAdams.SuspendedPowerMapDegree
