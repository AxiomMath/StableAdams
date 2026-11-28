module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.ComplexPoints.SingularCech.TripleDiagonal
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.AnalyticPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import StableAdams.AlgebraicGeometry.Analytification.SimplicialScheme.HypercoverLocalSections
import StableAdams.AlgebraicGeometry.Morphisms.Etale.OverField
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.SingularHypercover.Pointed
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.CechSplitting
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular simplices of schemes étale over `Spec ℂ`

A scheme `Y` étale over `Spec ℂ` is a disjoint union of copies of `Spec ℂ`
(`StableAdams.AlgebraicPermutativeCategories.etale_iff_decomposition`).

* `bijective_ptToScheme`, `discreteTopology_pt`: the `ℂ`-points of `Y` are its points, and the
  analytic point space `Y(ℂ)` is discrete.
* `bijective_simplexComp_alg`: a singular `k`-simplex of `Y(ℂ)` is determined by the connected
  component of `Y` it lies in, and every component occurs. The reasons: `Y` is discrete
  (`discreteTopology_of_etale_field`), its `ℂ`-points are its closed points, which are all its
  points (`pointEquivClosedPoint`), and singular simplices of the discrete space `Y(ℂ)` are
  constant.
* `isIso_singCechComp_app`: for a simplicial scheme `X` over `Spec ℂ` with every `X_k ⟶ Spec ℂ`
  étale, every component map of the singular Čech object is an isomorphism of simplicial sets. The
  terms of that object are the Čech fibre powers of the étale total covers.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.EtaleHomotopyType

namespace AnalyticMiddle

open StableAdams.AlgebraicPermutativeCategories LiftOver HoLim SimplicialRigidHypercover

section points

variable (Y : Over SpecC) [Etale Y.hom]

instance discreteTopology_left : DiscreteTopology Y.left :=
  discreteTopology_of_etale_field Y.hom

/-- **`ℂ`-points of a scheme étale over `ℂ` are its points.** -/
theorem bijective_ptToScheme : Function.Bijective (ptToScheme Y) := by
  let e := pointEquivClosedPoint Y.hom
  have he : ∀ x : Pt Y.hom, ptToScheme Y x = (e x).1 := fun x => by
    change x.1 default = x.1 (IsLocalRing.closedPoint ℂ)
    congr 1
    exact Subsingleton.elim _ _
  refine ⟨fun x y hxy => e.injective (Subtype.ext ?_), fun y => ?_⟩
  · exact (he x).symm.trans (hxy.trans (he y))
  · obtain ⟨x, hx⟩ := e.surjective ⟨y, isClosed_discrete _⟩
    exact ⟨x, by rw [he, hx]⟩

/-- **The analytic point space of a scheme étale over `ℂ` is discrete.** -/
instance discreteTopology_pt : DiscreteTopology (ptFunctor.obj Y) :=
  DiscreteTopology.of_continuous_injective (ptToScheme Y).continuous (bijective_ptToScheme Y).1

/-- Connected components of a discrete scheme are its points. -/
theorem bijective_compOf : Function.Bijective (fun y : Y.left => compOf y) := by
  refine ⟨fun y y' h => ?_, fun c => ConnectedComponents.surjective_coe c⟩
  have h' : connectedComponent y = connectedComponent y' := ConnectedComponents.coe_eq_coe.1 h
  rw [connectedComponent_eq_singleton, connectedComponent_eq_singleton] at h'
  exact Set.singleton_eq_singleton_iff.1 h'

/-- **The component `simplexComp` of a singular simplex is a bijection** for a scheme étale over `ℂ`. -/
theorem bijective_simplexComp_alg (k : SimplexCategoryᵒᵖ) :
    Function.Bijective (StableAdams.AlgebraicPermutativeCategories.simplexComp Y k) := by
  refine ⟨fun σ σ' h => ?_, fun c => ?_⟩
  · have h₁ : simplexAt σ (Classical.arbitrary _) = simplexAt σ' (Classical.arbitrary _) :=
      (bijective_ptToScheme Y).1 ((bijective_compOf Y).1 h)
    have : DiscreteTopology (Pt Y.hom) := discreteTopology_pt Y
    have hc : ∀ (τ : (TopCat.toSSet.obj (ptFunctor.obj Y)).obj k) (q : SimplexCategory.toTop.obj k.unop),
        simplexAt τ q = simplexAt τ (Classical.arbitrary _) := fun τ q =>
      PreconnectedSpace.constant inferInstance (continuous_simplexAt τ)
    refine ULift.ext (ConcreteCategory.hom_ext _ _ fun q => ?_)
    change simplexAt σ q = simplexAt σ' q
    rw [hc σ, hc σ', h₁]
  · obtain ⟨y, rfl⟩ := (bijective_compOf Y).2 c
    obtain ⟨x, rfl⟩ := (bijective_ptToScheme Y).2 y
    exact ⟨constSimplex k x, rfl⟩

end points

/-! ### Simplicial schemes étale over `ℂ` -/

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]
  (hX : ∀ k : SimplexCategoryᵒᵖ, Etale (X.obj k).hom)

omit [∀ n, IsLocallyNoetherian ((Xs X).obj n)] in
include hX in
/-- **Every component map of the singular Čech object is an isomorphism** when `X` is étale over
`ℂ` in every degree. -/
theorem isIso_singCechComp_app (U : SimplicialRigidCover ℂ (Xs X)) :
    IsIso ((SimplicialRigidCover.singCechComp (Xo := X)).app U) := by
  suffices h : ∀ k, IsIso (((SimplicialRigidCover.singCechComp (Xo := X)).app U).app k) from
    NatIso.isIso_of_isIso_app _
  intro k
  have h₁ : Etale (U.arrows.obj k).hom :=
    (inferInstance : Etale (U.cover k.unop).totalMap)
  have h₂ := CechSplitting.etale_base (U.arrows.obj k) k.unop.len
  have := hX k
  have hE : Etale ((SimplicialRigidCover.cechOver U).obj k).hom := by
    have h₃ : Etale (show (U.arrows.obj k).right ⟶ SpecC from (X.obj k).hom) := this
    change Etale (CechFace.base (U.arrows.obj k) k.unop.len ≫
      (show (U.arrows.obj k).right ⟶ SpecC from (X.obj k).hom))
    infer_instance
  rw [isIso_iff_bijective]
  exact @bijective_simplexComp_alg ((SimplicialRigidCover.cechOver U).obj k) hE k

variable (p : ℕ) [Fact p.Prime]

end AnalyticMiddle

end StableAdams.EtaleHomotopyType
