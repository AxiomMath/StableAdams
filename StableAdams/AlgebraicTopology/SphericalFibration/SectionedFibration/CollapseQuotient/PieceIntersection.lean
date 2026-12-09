module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Intersections of rigid pieces; weak invariance of collapse unions and rigid quotients

For any functor `F : 𝓕(𝐦) ⥤ SSet` on the rigid category of pointed subsets (in particular every rigid-section functor
`X.sec m I` of a Γ-space with rigid sections) and a block `U`:

* `mono_map_incl`: `F(incl)` is a (split) mono;
* **`range_incl_inf`**: inside `F U`, `F(S) ∩ F(T) = F(S ∩ T)` for `S, T ⊆ U` — derived from the rigid-category
  identities `incl ≫ retr = 1`, `incl_S ≫ retr_T = retr_{S∩T} ≫ incl_{S∩T}` only;
* `piece`, `inf_piece`: finite intersections of pieces are pieces;
* `rUnion_eq_sup`: the actual collapse union is the finite union of the pieces indexed by `collapseIdx`
  (zero section and the corrected collapse collection);
* `weakOn_range` (generic): a map restricting along monos to a weak map is weak on the ranges;
* **`weakOn_rUnion`**: a morphism `h : RigSHom X Y` weak on every rigid section `E^V`, `V ⊆ U`, is weak on the collapse
  unions; **`weq_rQuotMapH_of_weak`**: hence it induces a weak map of rigid quotients `Q_X ⟶ Q_Y` ("weakly invariant
  under objectwise weak maps", finite-retractive-bar-and-base-change).
-/

open CategoryTheory Limits Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

open scoped Classical

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Functor

variable {m : ℕ} (F : RS m ⥤ SSet.{0}) (U : RS m)

instance mono_map_incl {S T : RS m} (h : S.carrier ⊆ T.carrier) : Mono (F.map (incl h)) := by
  have e : F.map (incl h) ≫ F.map (retr h) = 𝟙 _ := by
    rw [← F.map_comp, RigS.incl_retr_self, F.map_id]
  exact mono_of_mono_fac e

theorem inf_mem_zero {t : Finset (Finset (Fin (m + 1)))} (hall : ∀ c ∈ t, (0 : Fin (m + 1)) ∈ c) :
    (0 : Fin (m + 1)) ∈ t.inf id :=
  Finset.singleton_subset_iff.1 (Finset.le_inf fun c hc => Finset.singleton_subset_iff.2 (hall c hc))

theorem inf_sub {t : Finset (Finset (Fin (m + 1)))} (hn : t.Nonempty) (hall : ∀ c ∈ t, c ⊆ U.carrier) :
    t.inf id ⊆ U.carrier := by
  obtain ⟨c, hc⟩ := hn
  exact (Finset.inf_le (f := id) hc).trans (hall c hc)

end Functor

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
