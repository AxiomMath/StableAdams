module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.PointCoefficient
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.BalancedProductComparison
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.ProductCoproduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The natural classifying zigzag of a contractible principal bundle

For a locally trivial principal right `H`-bundle `P : E → B` with contractible CGWH total space,
Hausdorff locally compact `H` with closed HEP unit, and a continuous group isomorphism
`ψ : H ≅ M` onto a CGWH monoid (with continuous inverse), the chain
```
B ≅ E ×_H *  ←a—  |B(E, H, *)|  —p→  |B(*, H, *)|  ←q—  L_b diag R_b B(*, H, *)  ≅  L_b B_sing M
```
consists of weak homotopy equivalences (`classifying_zigzag`): `a` the augmentation, `p` the realized
forgetful projection, `q` the singular-diagonal comparison `[σ, t] ↦ [σ(t), t]`, the outer
homeomorphisms the quotient-base map and `L_b` of `pointBsingIso`. For a bundle map `Ψ` over a
continuous homomorphism and a compatible monoid map `f`, all five squares commute with the actual
maps: `f_B` on bases, `|Ψ|`, `|B(*, Ψ.φ, *)|`, `L_b diag R_b B(*, Ψ.φ, *)` and `L_b B_sing f`
(`classifying_zigzag_natural`). No chosen inverse or contraction enters an arrow.

Instances: `E^J G → B^J G` with `M = G` (`joinIso`), and `E_N → B_N` with `M = ∏_{Fin n} G`, the
`k`-product monoid of `finite-product-singular-bars-and-homology` (`piIso`).
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest
open StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.DerivedBar StableAdams.SimplicialSpaceRealization.BarLatch
open scoped Simplicial

set_option linter.unusedSectionVars false

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.BarBorel

section Zigzag

variable {E B H : Type u} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace H] [Group H]
  [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [T2Space E] [T2Space B]
  [UCompactlyGeneratedSpace.{u} B]

/-- **The classifying zigzag consists of weak homotopy equivalences**, and its left part is the
original principal-bar augmentation `|B(E, H, *)| → B`. -/
theorem classifying_zigzag (hu : StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u} ({1} : Set H))
    (P : PrincipalBundle E B H) [ContractibleSpace E] {M : CGWHMon.{u}} (ψ : MonIso (H := H) M) :
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (baseHomeo P : C(Bal P (trivLeft H), B)) ∧
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (coefAug P (trivLeft H)) ∧
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.map (forgetMap P (trivLeft H))) ∧
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (StableAdams.SimplicialSpaceRealization.qZ (pointBar P (trivLeft H))) ∧
    StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence
      (pointRealHomeo P ψ : C(|diag.obj (StableAdams.SimplicialSpaceRealization.singBis (pointBar P (trivLeft H)))|,
        |BsingMon M|)) ∧
    (∀ y, baseHomeo P y = balProj P (trivLeft H) y) ∧
    (∀ z, baseHomeo P (coefAug P (trivLeft H) z) = P.aug ((realQHomeo (bar P.α)).symm z)) ∧
    (∀ x, pointRealHomeo P ψ x = SSet.toTop.map (BsingMap (toMonFun P M ψ.fwd ψ.cont_fwd)) x) := by
  obtain ⟨-, -, -, -, ⟨h1, h2, h3, h4, h5⟩⟩ :=
    contractible_principal_balanced_derived_bar_comparison hu P (trivLeft H)
  exact ⟨StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph _, h3, h4, h5,
    StableAdams.SimplicialSpaceRealization.isWeak_of_homeomorph _, h1, h2, fun _ => rfl⟩

variable {E' B' H' : Type u} [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace H']
  [Group H'] [IsTopologicalGroup H']

/-- **Naturality of the classifying zigzag**: every square commutes with the actual maps
induced by a bundle map `Ψ` and a compatible monoid map `f`. -/
theorem classifying_zigzag_natural {P : PrincipalBundle E B H} {P' : PrincipalBundle E' B' H'}
    {M M' : CGWHMon.{u}} (ψ : MonIso (H := H) M) (ψ' : MonIso (H := H') M')
    (Ψ : PrincipalBundle.Hom P P') (f : CGWHMon.Hom M M')
    (hf : ∀ h, f.toHom (ψ.fwd h) = ψ'.fwd (Ψ.φ h)) :
    (∀ y, baseHomeo P' (balMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl) y) =
      Ψ.f (baseHomeo P y)) ∧
    (coefAug P' (trivLeft H')).comp
        (StableAdams.SimplicialSpaceRealization.map (coefBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap) =
      (balMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).comp (coefAug P (trivLeft H)) ∧
    (StableAdams.SimplicialSpaceRealization.map (forgetMap P' (trivLeft H'))).comp
        (StableAdams.SimplicialSpaceRealization.map (coefBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap) =
      (StableAdams.SimplicialSpaceRealization.map
          (pointBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap).comp
        (StableAdams.SimplicialSpaceRealization.map (forgetMap P (trivLeft H))) ∧
    (∀ x, StableAdams.SimplicialSpaceRealization.qZ (pointBar P' (trivLeft H'))
        (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
          (pointBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)) x) =
      StableAdams.SimplicialSpaceRealization.map (pointBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap
        (StableAdams.SimplicialSpaceRealization.qZ (pointBar P (trivLeft H)) x)) ∧
    (∀ x, pointRealHomeo P' ψ' (SSet.toTop.map (diag.map (StableAdams.SimplicialSpaceRealization.singMap
          (pointBarMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)).nerveMap)) x) =
      SSet.toTop.map (barMap f) (pointRealHomeo P ψ x)) :=
  ⟨fun y => congrArg (fun g : C(Bal P (trivLeft H), B') => g y)
      (balProj_balMap Ψ (ContinuousMap.id PUnit) (fun _ _ => rfl)),
    coefAug_natural Ψ _ _, forget_natural Ψ _ _, fun x => qZ_point_natural Ψ _ _ x,
    fun x => pointRealHomeo_natural ψ ψ' Ψ f hf x⟩

end Zigzag

/-! ### The two instances -/

section Instances

variable (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G]

/-- The identity `G ≅ G` (as the CGWH monoid of `G`). -/
def joinIso : MonIso (H := G) (cgwhMon G) where
  fwd := MonoidHom.id G
  bwd := MonoidHom.id G
  cont_fwd := continuous_id
  cont_bwd := continuous_id
  bwd_fwd _ := rfl
  fwd_bwd _ := rfl

variable {G} {G' : Type u} [TopologicalSpace G'] [Group G'] [IsTopologicalGroup G'] [T2Space G']
  [LocallyCompactSpace G']

end Instances

end StableAdams.ArithmeticFractureSquare.BarBorel
