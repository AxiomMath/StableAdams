module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.WeakEquivalenceOnUnion
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.CoordinateSubspace
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.AttachingSubspacePushout
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.Principalization
open StableAdams.ArithmeticFractureSquare.StrictFibreGluing StableAdams.SimplicialSpaceRealization

noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration

variable {n : ℕ} (D : Rig n ⥤ TopCat.{u}) {S T U : Rig n}

abbrev meet (S T : Rig n) : Rig n :=
  ⟨S.carrier ∩ T.carrier, Finset.mem_inter.2 ⟨S.base_mem, T.base_mem⟩⟩

theorem map_retr_incl (h : S.carrier ⊆ U.carrier) (x : D.obj S) :
    D.map (retr h) (D.map (incl h) x) = x := by
  rw [← ConcreteCategory.comp_apply, ← D.map_comp, incl_comp_retr_self, D.map_id]
  rfl

theorem embedding_incl (h : S.carrier ⊆ U.carrier) :
    IsEmbedding (D.map (incl h)) := by
  have hi : Function.LeftInverse (D.map (retr h)) (D.map (incl h)) := map_retr_incl D h
  exact hi.isEmbedding (D.map (retr h)).hom.continuous (D.map (incl h)).hom.continuous

def rangeIncl (h : S.carrier ⊆ U.carrier) : Set (D.obj U) :=
  Set.range (D.map (incl h))

def rangeHomeo (h : S.carrier ⊆ U.carrier) :
    D.obj S ≃ₜ rangeIncl D h :=
  (embedding_incl D h).toHomeomorph

theorem rangeIncl_inter (hS : S.carrier ⊆ U.carrier) (hT : T.carrier ⊆ U.carrier) :
    rangeIncl D hS ∩ rangeIncl D hT =
      rangeIncl D (S := meet S T) (Finset.inter_subset_left.trans hS) := by
  have eρ : (incl hS : S ⟶ U) ≫ retr hT =
      (retr Finset.inter_subset_left : S ⟶ meet S T) ≫ incl Finset.inter_subset_right :=
    RigidSubset.hom_ext (by
      change S.carrier ∩ T.carrier = (S.carrier ∩ T.carrier) ∩ (S.carrier ∩ T.carrier)
      rw [Finset.inter_self])
  have eT : (incl Finset.inter_subset_right : meet S T ⟶ T) ≫ incl hT =
      incl (Finset.inter_subset_left.trans hS) :=
    RigidSubset.hom_ext (by
      change (S.carrier ∩ T.carrier) ∩ T.carrier = S.carrier ∩ T.carrier
      exact Finset.inter_eq_left.2 Finset.inter_subset_right)
  have eS : (incl Finset.inter_subset_left : meet S T ⟶ S) ≫ incl hS =
      incl (Finset.inter_subset_left.trans hS) :=
    RigidSubset.hom_ext (by
      change (S.carrier ∩ T.carrier) ∩ S.carrier = S.carrier ∩ T.carrier
      exact Finset.inter_eq_left.2 Finset.inter_subset_left)
  ext x
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨D.map (retr Finset.inter_subset_left : S ⟶ meet S T) a, ?_⟩
    have e : D.map (retr Finset.inter_subset_left : S ⟶ meet S T) ≫
        D.map (incl (Finset.inter_subset_left.trans hS)) =
        D.map (incl hS) ≫ D.map (retr hT) ≫ D.map (incl hT) := by
      rw [← D.map_comp, ← D.map_comp, ← D.map_comp, ← Category.assoc,
        eρ, Category.assoc, eT]
    change (D.map (retr Finset.inter_subset_left : S ⟶ meet S T) ≫
      D.map (incl (Finset.inter_subset_left.trans hS))) a = x
    rw [e]
    change D.map (incl hT) (D.map (retr hT) (D.map (incl hS) a)) = x
    rw [ha, ← hb, map_retr_incl]
  · rintro ⟨c, hc⟩
    constructor
    · refine ⟨D.map (incl Finset.inter_subset_left : meet S T ⟶ S) c, ?_⟩
      rw [← ConcreteCategory.comp_apply, ← D.map_comp, eS]
      exact hc
    · refine ⟨D.map (incl Finset.inter_subset_right : meet S T ⟶ T) c, ?_⟩
      rw [← ConcreteCategory.comp_apply, ← D.map_comp, eT]
      exact hc

variable {D} {E : Rig n ⥤ TopCat.{u}} (η : D ⟶ E)

theorem mapsTo_rangeIncl (h : S.carrier ⊆ U.carrier) :
    MapsTo (η.app U) (rangeIncl D h) (rangeIncl E h) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨η.app S x, (ConcreteCategory.congr_hom (η.naturality (incl h)) x).symm⟩

theorem weakOn_rangeIncl (h : S.carrier ⊆ U.carrier)
    (hη : StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence (η.app S).hom) :
    WeakOn (η.app U).hom (rangeIncl D h) (rangeIncl E h) := by
  refine ⟨mapsTo_rangeIncl η h, ?_⟩
  apply isWeak_of_homeo_square (rangeHomeo D h) (rangeHomeo E h) (φ := (η.app S).hom)
  · intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (η.naturality (incl h)) x
  · exact hη

end StableAdams.SectionedSmashFibration
