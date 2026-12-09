module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.CollapseQuotient.Pieces
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.FiniteUnion
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanBaseComparison
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel
open StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.SharpRetractive

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

theorem sharpOn_range {E Z B : SSet.{u}} (p : E ⟶ B) (i : Z ⟶ E) [Mono i]
    (r : Z ⟶ B) (h : i ≫ p = r) (hr : IsSharp r) :
    SharpOn p (SSet.Subcomplex.range i) := by
  apply StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.isSharp_of_iso hr (inv (SSet.Subcomplex.toRange i)) (𝟙 B)
  rw [Category.comp_id, IsIso.inv_comp_eq, SSet.Subcomplex.toRange_ι_assoc]
  exact h.symm

variable {m : ℕ} (F : RS m ⥤ SSet.{u}) (U : RS m)

abbrev projection := F.map (retr (zeroRS_le m U))

theorem inclusion_projection {V : RS m} (h : V.carrier ⊆ U.carrier) :
    F.map (incl h) ≫ projection F U = projection F V := by
  rw [projection, projection, ← F.map_comp]
  congr 1
  apply StableAdams.SectionedFibrationClassification.RigidSubset.hom_ext
  change V.carrier ∩ (zeroRS m).carrier = (zeroRS m).carrier
  exact Finset.inter_eq_right.2 (zeroRS_le m V)

theorem sharp_piece (hsharp : ∀ V : RS m, V.carrier ⊆ U.carrier →
    IsSharp (projection F V)) (c : Finset (Fin (m + 1)))
    (h0 : (0 : Fin (m + 1)) ∈ c) (hc : c ⊆ U.carrier) :
    SharpOn (projection F U) (piece F U c) := by
  rw [piece_of F U c h0 hc]
  exact sharpOn_range _ _ _ (inclusion_projection F U hc) (hsharp ⟨c, h0⟩ hc)

theorem sharp_finite_rigid_union (hsharp : ∀ V : RS m, V.carrier ⊆ U.carrier →
    IsSharp (projection F V)) (s : Finset (Finset (Fin (m + 1))))
    (hs : ∀ c ∈ s, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier) :
    SharpOn (projection F U) (s.sup (piece F U)) := by
  classical
  apply sharpOn_finset_sup
  intro t ht hn
  have hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c ∧ c ⊆ U.carrier :=
    fun c hc => hs c (ht hc)
  rw [inf_piece F U hn hall]
  exact sharp_piece F U hsharp _ (inf_mem_zero fun c hc => (hall c hc).1)
    (inf_sub U hn fun c hc => (hall c hc).2)

variable {G : GradedGamma.{u}} (X : RigS G) {n : ℕ}
  (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m)

end StableAdams.ArithmeticFractureSquare.SharpRetractive
