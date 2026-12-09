module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import StableAdams.AlgebraicTopology.SingularHomology.Degree.LoopClass
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup

@[expose] public section

open CategoryTheory
open TauCeti
open TauCeti.TopCat HurewiczOne

noncomputable section

namespace StableAdams.SuspendedPowerMapDegree

theorem exists_loop_homology {X : TopCat.{0}} [PathConnectedSpace X] (x : X)
    (y : ((singularChains ℤ).obj X).homology 1) :
    ∃ γ : Path x x, H₁AddEquivHomology ℤ X (loopClass ℤ γ) = y := by
  obtain ⟨a, rfl⟩ := (hurewiczHomologyAddEquiv x (RingEquiv.refl ℤ)).surjective y
  refine QuotientGroup.induction_on a ?_
  intro g
  obtain ⟨g⟩ := g
  induction g using Path.Homotopic.Quotient.ind with
  | mk γ => exact ⟨γ, (hurewiczHomologyAddEquiv_ofMul_of_mk (RingEquiv.refl ℤ) γ).symm⟩

theorem circle_loopClass_pow (k : ℕ) (γ : Path (1 : Circle) 1) :
    loopClass ℤ (X := TopCat.of Circle) (γ.map (continuous_pow k)) = k • loopClass ℤ (X := TopCat.of Circle) γ := by
  let δ : Path (1 : Circle) 1 :=
    (γ.map (continuous_pow k)).cast (one_pow k).symm (one_pow k).symm
  have hd : Circle.degree δ = Circle.degree (γ.map (continuous_pow k)) :=
    Circle.degree_congr δ _ (fun _ => rfl)
  have hg : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) ^ k := by
    apply (Circle.fundamentalGroupMulEquiv 1).injective
    rw [map_pow, Circle.fundamentalGroupMulEquiv_fromPath,
      Circle.fundamentalGroupMulEquiv_fromPath, hd, Circle.degree_map_pow]
    simp [← ofAdd_nsmul]
  have h := congrArg (hurewicz₁ ℤ (TopCat.of Circle) 1) hg
  rw [map_pow, hurewicz₁_mk, hurewicz₁_mk] at h
  have hc : loopClass ℤ (X := TopCat.of Circle) δ = k • loopClass ℤ (X := TopCat.of Circle) γ := by
    exact congrArg Multiplicative.toAdd h
  have he : loopClass ℤ (X := TopCat.of Circle) (γ.map (continuous_pow k)) =
      loopClass ℤ (X := TopCat.of Circle) δ :=
    loopClass_eq_of_apply_eq (X := TopCat.of Circle) _ δ (fun _ => rfl)
  exact he.trans hc

theorem circle_power_homology (k : ℕ)
    (y : ((singularChains ℤ).obj (TopCat.of Circle)).homology 1) :
    (HomologicalComplex.homologyMap ((singularChains ℤ).map
      (TopCat.ofHom ⟨fun z : Circle => z ^ k, continuous_pow k⟩)) 1) y = k • y := by
  obtain ⟨γ, rfl⟩ := exists_loop_homology (1 : Circle) y
  rw [loopClass_naturality, circle_loopClass_pow, map_nsmul]

end StableAdams.SuspendedPowerMapDegree
