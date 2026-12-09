module


import all TauCeti.Topology.Homotopy.Extension.Basic
public import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.ConeToQuotient
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Measurability.Init
import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.ConeHomotopy
import StableAdams.Topology.Homotopy.Cofibration.ConeQuotient.QuotientHomotopy
import StableAdams.AlgebraicTopology.KTheory.K0.Space.Contractible
import StableAdams.AlgebraicTopology.KTheory.K0.Reduced.Functoriality
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
The conditional HEP homotopy equivalence transports actual finite-projection
reduced K₀, preserving the selected apex and quotient basepoint. In
particular, a cone class acquires a quotient class with the same restriction
to the original compact Hausdorff space.
-/

noncomputable section
namespace StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP

open StableAdams.SphereKTheory.TopologicalMappingCone
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Pullback along the actual HEP inverse produces an additive equivalence
between apex-reduced cone K₀ and infinity-reduced one-point-quotient K₀. -/
def cofiberQuotientReducedKZeroEquiv (A : Set X) (hA : IsClosed A)
    (hne : A.Nonempty) (hHEP : TauCeti.HasHomotopyExtensionProperty A) :
    ReducedKZeroSpace (Space (inclusion A)) (apex (inclusion A)) ≃+
      ReducedKZeroSpace (OnePoint (OpenComplement A)) OnePoint.infty where
  toFun c := ⟨KZeroSpace.map (quotientToCone A hA hne hHEP) c.1, by
    change KZeroSpace.pointEval OnePoint.infty
      (KZeroSpace.map (quotientToCone A hA hne hHEP) c.1) = 0
    erw [KZeroSpace.pointEval_map, quotientToCone_infty]
    exact c.2⟩
  invFun c := ⟨KZeroSpace.map (coneToQuotient A hA) c.1, by
    change KZeroSpace.pointEval (apex (inclusion A))
      (KZeroSpace.map (coneToQuotient A hA) c.1) = 0
    rw [KZeroSpace.pointEval_map, coneToQuotient_apex]
    exact c.2⟩
  left_inv c := by
    apply Subtype.ext
    letI : CompactSpace A := isCompact_iff_compactSpace.mp hA.isCompact
    letI : CompactSpace (Space (inclusion A)) := compactSpace (inclusion A)
    have hhom : KZeroSpace.map (ContinuousMap.id _) =
        KZeroSpace.map ((quotientToCone A hA hne hHEP).comp
          (coneToQuotient A hA)) :=
      KZeroSpace.map_homotopic ⟨coneHomotopy A hA hne hHEP⟩
    calc
      KZeroSpace.map (coneToQuotient A hA)
          (KZeroSpace.map (quotientToCone A hA hne hHEP) c.1) =
        KZeroSpace.map ((quotientToCone A hA hne hHEP).comp
          (coneToQuotient A hA)) c.1 :=
            (DFunLike.congr_fun (KZeroSpace.map_comp
              (coneToQuotient A hA) (quotientToCone A hA hne hHEP)) c.1).symm
      _ = KZeroSpace.map (ContinuousMap.id _) c.1 :=
        congrArg (fun F : KZeroSpace (Space (inclusion A)) →+
          KZeroSpace (Space (inclusion A)) => F c.1) hhom.symm
      _ = c.1 := by rw [KZeroSpace.map_id]; rfl
  right_inv c := by
    apply Subtype.ext
    have hhom : KZeroSpace.map (ContinuousMap.id _) =
        KZeroSpace.map ((coneToQuotient A hA).comp
          (quotientToCone A hA hne hHEP)) :=
      KZeroSpace.map_homotopic ⟨quotientHomotopy A hA hne hHEP⟩
    calc
      KZeroSpace.map (quotientToCone A hA hne hHEP)
          (KZeroSpace.map (coneToQuotient A hA) c.1) =
        KZeroSpace.map ((coneToQuotient A hA).comp
          (quotientToCone A hA hne hHEP)) c.1 :=
            (DFunLike.congr_fun (KZeroSpace.map_comp
              (quotientToCone A hA hne hHEP) (coneToQuotient A hA)) c.1).symm
      _ = KZeroSpace.map (ContinuousMap.id _) c.1 :=
        congrArg (fun F : KZeroSpace (OnePoint (OpenComplement A)) →+
          KZeroSpace (OnePoint (OpenComplement A)) => F c.1) hhom.symm
      _ = c.1 := by rw [KZeroSpace.map_id]; rfl
  map_add' c d := by
    apply Subtype.ext
    exact map_add (KZeroSpace.map (quotientToCone A hA hne hHEP)) c.1 d.1

end StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.ConeSmashHEP
