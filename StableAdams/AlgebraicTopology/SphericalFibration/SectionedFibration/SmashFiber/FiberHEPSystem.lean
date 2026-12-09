module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.FiberDiagram
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SmashFiber.UnionMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.SubcomplexHEPSystem
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Fiber.SingularPieces
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (E : Rig n ⥤ TopCat.{u}) (b : Bse E)

theorem fibre_rangeIncl {S U : Rig n} (h : S.carrier ⊆ U.carrier) :
    rangeIncl (fibreDiagram E b) h =
      Subtype.val ⁻¹' rangeIncl E h := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, rfl⟩
  · rintro ⟨y, hy⟩
    have hp : pr E S y = b := by
      rw [← pr_map E (incl h), hy]
      exact x.2
    exact ⟨⟨y, hp⟩, Subtype.ext hy⟩

variable (F : Rig n ⥤ SSet.{u})

theorem mono_incl {S U : Rig n} (h : S.carrier ⊆ U.carrier) :
    Mono (F.map (incl h)) := by
  have he : F.map (incl h) ≫ F.map (retr h) = 𝟙 _ := by
    have hr : (incl h : S ⟶ U) ≫ retr h = 𝟙 S :=
      RigidSubset.hom_ext (by simp [RigidSubset.incl, RigidSubset.retr])
    rw [← F.map_comp, hr, F.map_id]
  exact mono_of_mono_fac he

theorem realized_rangeIncl {S U : Rig n} (h : S.carrier ⊆ U.carrier) :
    rangeIncl (F ⋙ SSet.toTop) h =
      realizedCarrier (SSet.Subcomplex.range (F.map (incl h))) := by
  have := mono_incl F h
  exact StableAdams.ArithmeticFractureSquare.CanonicalFibreSource.range_realized_map _

theorem exists_fibreSystem (b : Bse (F ⋙ SSet.toTop)) (U : Rig n) :
    ∃ H : HEPSystem (Fib (F ⋙ SSet.toTop) U b),
      ∀ c : Finset (Fin (n + 1)),
        piece (fibreDiagram (F ⋙ SSet.toTop) b) U c ∈ H.good := by
  obtain ⟨k, σ, w, hw, rfl⟩ := StableAdams.GammaSpaceHomotopyTheory.CompactFactor.exists_canon_point b
  let H := slicedSystem (F.map (retr0 U)) σ w hw
  refine ⟨H, fun c ↦ ?_⟩
  by_cases hc : (0 : Fin (n + 1)) ∈ c ∧ c ⊆ U.carrier
  · rw [piece_of _ _ _ hc.1 hc.2, fibre_rangeIncl, realized_rangeIncl]
    exact ⟨SSet.Subcomplex.range (F.map (incl hc.2)), rfl⟩
  · rw [piece, dite_eq_right hc]
    exact H.empty_mem

end StableAdams.SectionedSmashFibration
