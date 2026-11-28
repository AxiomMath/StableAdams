module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import Mathlib.Topology.Compactness.DeltaGeneratedSpace
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.UniformSpace.Uniformizable
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroupProduct
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Block sums of permutations and the realized product comparison

* `uniqueContinuousMap`: continuous maps into a one-point space are unique; the singular bar of the
  trivial group has exactly one simplex in every degree.
* `blockPerm σ τ`: the block sum of two permutations, `σ ⊕ τ` on `Fin (m + n)` via
  `finSumFinEquiv`.
* `cgwhProductHomeo_snd`: the second coordinate of the CGWH comparison
  `cgwhProductHomeo : |K × M| ≃ₜ k(|K| × |M|)` is the realized second projection.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory StableAdams.PolarDeformationRetraction StableAdams.SectionedFibrationClassification

namespace StableAdams.ConnectiveComplexKTheory

/-! ### The empty product -/

instance (n : ℕ) : Unique ((barCat PUnit.{1}).Level n) where
  default := (barCat PUnit.{1}).constString PUnit.unit n
  uniq F := barLevel_ext _ _ (funext fun _ => Subsingleton.elim _ _)

instance uniqueContinuousMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [Unique B] :
    Unique C(A, B) where
  default := ContinuousMap.const A default
  uniq f := ContinuousMap.ext fun _ => Subsingleton.elim _ _

instance (Δ : SimplexCategoryᵒᵖ) : Unique ((singBar PUnit.{1}).obj Δ) :=
  have : Unique ((barCat PUnit.{1}).internalNerve.obj Δ) :=
    inferInstanceAs (Unique ((barCat PUnit.{1}).Level _))
  (TopCat.toSSetObjEquiv ((barCat PUnit.{1}).internalNerve.obj Δ) Δ).unique

/-! ### Block sums of permutations -/

/-- The block sum of two permutations: `σ ⊕ τ` on `Fin (m + n)` via `finSumFinEquiv`. -/
abbrev blockPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr σ τ)

/-! ### Realizations -/

section Realized

open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

variable (K M : SSet.{0})

theorem cgwhProductHomeo_snd (z : SSet.toTop.obj (K ⊗ M)) :
    (cgwhProductHomeo K M z : SSet.toTop.obj K × SSet.toTop.obj M).2 = SSet.toTop.map (snd K M) z := by
  rw [cgwhProductHomeo_apply]; rfl

end Realized

end StableAdams.ConnectiveComplexKTheory
