module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.SingularReplacement
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.SubcomplexHEPSystem
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Set Topology
open StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.SingularCounitTriad StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.ArithmeticFractureSquare.SharpRetractive StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

theorem range_singular_of_embedding {E B : TopCat.{u}} (f : E ⟶ B)
    (hf : IsEmbedding f) :
    SSet.Subcomplex.range (TopCat.toSSet.map f) = singSub B (Set.range f) := by
  let e : E ≃ₜ Set.range f := hf.toHomeomorph
  ext n s
  rw [mem_singSub_iff]
  constructor
  · rintro ⟨a, rfl⟩ z ⟨t, rfl⟩
    exact ⟨E.toSSetObjEquiv n a t, rfl⟩
  · intro h
    let z : C(_, Set.range f) := ⟨fun t => ⟨B.toSSetObjEquiv n s t, h ⟨t, rfl⟩⟩,
      by fun_prop⟩
    refine ⟨(E.toSSetObjEquiv n).symm ((e.symm : C(Set.range f, E)).comp z), ?_⟩
    apply (B.toSSetObjEquiv n).injective
    rw [toSSetObjEquiv_map, Equiv.apply_symm_apply]
    ext t
    exact congrArg Subtype.val (e.apply_symm_apply (z t))

theorem range_realized_map {K L : SSet.{u}} (f : K ⟶ L) [Mono f] :
    Set.range (SSet.toTop.map f) = realizedCarrier (SSet.Subcomplex.range f) := by
  have eqn : f = SSet.Subcomplex.toRange f ≫ (SSet.Subcomplex.range f).ι := rfl
  rw [eqn, Functor.map_comp]
  change Set.range (SSet.toTop.map (SSet.Subcomplex.range f).ι ∘
    SSet.toTop.map (SSet.Subcomplex.toRange f)) = _
  exact (TopCat.homeoOfIso (SSet.toTop.mapIso (asIso (SSet.Subcomplex.toRange f)))).surjective.range_comp _

theorem singular_piece {m : ℕ} (F : RS m ⥤ SSet.{u}) (U : RS m)
    (c : Finset (Fin (m + 1))) (hc : (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier) :
    piece (singularDiagram F) U c =
      singSub (SSet.toTop.obj (F.obj U)) (realizedCarrier (piece F U c)) := by
  rw [piece_of _ _ _ hc.1 hc.2, piece_of _ _ _ hc.1 hc.2]
  change SSet.Subcomplex.range
    (TopCat.toSSet.map (SSet.toTop.map (F.map (incl hc.2)))) = _
  rw [range_singular_of_embedding _ (ClosedMono.isClosedEmbedding_toTop_map _).isEmbedding,
    range_realized_map]

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
