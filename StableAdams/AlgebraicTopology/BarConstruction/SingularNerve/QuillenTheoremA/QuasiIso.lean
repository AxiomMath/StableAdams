module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Columns
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.CommaNerveDiagonal
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Rows
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Theorem A for singular nerves, integral homology version

**`quasiIso_singNerveMap_of_acyclic`**: let `Φ : A → B` be a continuous internal functor such that

* the object space of `B` is discrete, and
* for every object `b` of `B`, the singular comma nerve `comCol Φ b` of `b ↓ Φ` (continuous families of strings
  `a₀ → ⋯ → a_j` in `A` with `b → Φ a₀`, over the simplices `Δ^j`) is integrally acyclic.

Then `B_sing Φ : B_sing A → B_sing B` is a quasi-isomorphism of integral simplicial chains, so
`SSet.homologyMap Φ.singNerveMap ℤ q` is an isomorphism in every degree (**`isIso_homologyMap_of_acyclic`**).

The proof uses the two-sided bisimplicial set `twoSided Φ` and its projections.
* `diag (vY Φ)` is a quasi-isomorphism by the row theorem: its rows are over-category nerves.
* `diag (wY Φ)` is a quasi-isomorphism by the column theorem: its columns are disjoint unions over `b` of the
  products of the strings ending at `b` with the comma nerve of `b`.
* The comparison `cmpY Φ` with the identity of `B` intertwines the projections strictly.
* The same facts hold for the identity, where the comma nerves have initial objects.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

theorem diagSSetMap_comp {X Y Z : BisimpSet} (f : X ⟶ Y) (g : Y ⟶ Z) :
    diagSSetMap (f ≫ g) = diagSSetMap f ≫ diagSSetMap g := rfl

/-- **The coordinate form of Theorem A.** -/
theorem quasiIso_sgnMap_of_acyclic [DiscreteTopology B.Ob] (hK : ∀ b : B.Ob, Acyclic (comCol Φ b)) :
    QuasiIso (SSet.chainComplexMap (sgnMap Φ) Zc) := by
  have hv := quasiIso_diag_vY Φ
  have hv1 := quasiIso_diag_vY (ContArrowFunctor.id B)
  have hw := quasiIso_diag_wY Φ hK
  have hw1 := quasiIso_diag_wY (ContArrowFunctor.id B) (acyclic_comCol_id (B := B))
  have hc : QuasiIso (SSet.chainComplexMap (diagSSetMap (cmpY Φ)) Zc) := by
    have e : SSet.chainComplexMap (diagSSetMap (cmpY Φ)) Zc ≫
        SSet.chainComplexMap (diagSSetMap (wY (ContArrowFunctor.id B))) Zc =
        SSet.chainComplexMap (diagSSetMap (wY Φ)) Zc := by
      rw [← cmap_comp, ← diagSSetMap_comp, cmpY_wY]
    have : QuasiIso (SSet.chainComplexMap (diagSSetMap (cmpY Φ)) Zc ≫
        SSet.chainComplexMap (diagSSetMap (wY (ContArrowFunctor.id B))) Zc) := by rw [e]; exact hw
    exact quasiIso_of_comp_right (SSet.chainComplexMap (diagSSetMap (cmpY Φ)) Zc)
      (SSet.chainComplexMap (diagSSetMap (wY (ContArrowFunctor.id B))) Zc)
  have hs : QuasiIso (SSet.chainComplexMap (diagSSetMap (sAMap Φ)) Zc) := by
    have e : SSet.chainComplexMap (diagSSetMap (vY Φ)) Zc ≫ SSet.chainComplexMap (diagSSetMap (sAMap Φ)) Zc =
        SSet.chainComplexMap (diagSSetMap (cmpY Φ)) Zc ≫
          SSet.chainComplexMap (diagSSetMap (vY (ContArrowFunctor.id B))) Zc := by
      rw [← cmap_comp, ← cmap_comp, ← diagSSetMap_comp, ← diagSSetMap_comp, cmpY_vY]
    have : QuasiIso (SSet.chainComplexMap (diagSSetMap (vY Φ)) Zc ≫
        SSet.chainComplexMap (diagSSetMap (sAMap Φ)) Zc) := by rw [e]; infer_instance
    exact quasiIso_of_comp_left (SSet.chainComplexMap (diagSSetMap (vY Φ)) Zc)
      (SSet.chainComplexMap (diagSSetMap (sAMap Φ)) Zc)
  have e : sgnMap Φ = (diagSAIso A).inv ≫ diagSSetMap (sAMap Φ) ≫ (diagSAIso B).hom := rfl
  rw [e, cmap_comp, cmap_comp]
  infer_instance

/-- **Theorem A for singular nerves, integral homology.** -/
theorem quasiIso_singNerveMap_of_acyclic [DiscreteTopology B.Ob] (hK : ∀ b : B.Ob, Acyclic (comCol Φ b)) :
    QuasiIso (SSet.chainComplexMap Φ.singNerveMap Zc) := by
  have h := quasiIso_sgnMap_of_acyclic Φ hK
  have e : Φ.singNerveMap = (sgnIso A).hom ≫ sgnMap Φ ≫ (sgnIso B).inv := by
    rw [← Category.assoc, ← sgnIso_natural, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [e, cmap_comp, cmap_comp]
  infer_instance

/-- **Every integral homology map of `B_sing Φ` is an isomorphism.** -/
theorem isIso_homologyMap_of_acyclic [DiscreteTopology B.Ob] (hK : ∀ b : B.Ob, Acyclic (comCol Φ b)) (q : ℕ) :
    IsIso (SSet.homologyMap Φ.singNerveMap Zc q) := by
  have := quasiIso_singNerveMap_of_acyclic Φ hK
  exact (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_iff _).1 this q)

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
