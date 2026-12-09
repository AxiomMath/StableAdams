module

public import TauCeti.AlgebraicTopology.Cellular.Comparison
import all TauCeti.AlgebraicTopology.Cellular.Chains
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Cellular and singular homology of relative CW pairs: the comparison

For a Hausdorff relative CW complex `C` with base `D` in `X`, Tau Ceti's cellular chain complex
`TauCeti.cellularChainComplex C M` has `Hₙ(Xⁿ, Xⁿ⁻¹; M)` in degree `n` and differential the
connecting morphism followed by the projection (`πδ`), and
`TauCeti.cellularSingularHomologyIso` identifies its homology with relative singular homology
`Hₙ(X, A; M)` through the skeletal inclusion on cycles.

This file

* discharges all hypotheses of the comparison for `ModuleCat R` and coefficients `R` (in fact,
  any module), for an arbitrary relative CW complex (any number of cells, any dimension):
  `moduleComparisonIso`, `comparisonIso`;
* identifies the `n`-th cellular chain group with module coefficients `M` with the direct sum
  `cell C n →₀ M` of one copy of `M` per `n`-cell (`cellularChainGroupFinsuppIso`), the summand of
  a cell `j` being `Hₙ(Dⁿ, Sⁿ⁻¹; M) ≅ M` followed by the map induced by the characteristic map of
  `j` (`lsingle_comp_cellularChainGroupFinsuppIso_inv`).

The cellular input is adapted from Tau Ceti.
-/

open CategoryTheory Limits Topology Topology.RelCWComplex TauCeti

universe u v w

namespace StableAdams.ArithmeticFractureSquare.CellularSingular

section Chains

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X}
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] {D' : Set X'}
  {X'' : Type u} [TopologicalSpace X''] [T2Space X''] {D'' : Set X''}
  {C : Set X} [RelCWComplex C D] {C' : Set X'} [RelCWComplex C' D']
  {C'' : Set X''} [RelCWComplex C'' D'']
  {A : Type w} [Category.{v} A] [HasCoproducts.{u} A] [Abelian A] (M : A)

/-- The transports `TauCeti.cellularChainComplex_X` are identities. -/
private lemma eqToHom_cellularChainComplex_X (C : Set X) [RelCWComplex C D] (n : ℕ) :
    eqToHom (cellularChainComplex_X C M n) = 𝟙 (cellularChainGroup C M n) := rfl

/-- The transports `TauCeti.cellularChainComplex_X` are identities. -/
private lemma eqToHom_cellularChainComplex_X_symm (C : Set X) [RelCWComplex C D] (n : ℕ) :
    eqToHom (cellularChainComplex_X C M n).symm = 𝟙 (cellularChainGroup C M n) := rfl

/-- The differential of the cellular chain complex is the cellular differential `πδ`. -/
private lemma cellularChainComplex_d_eq (C : Set X) [RelCWComplex C D] (n : ℕ) :
    (cellularChainComplex C M).d (n + 1) n = cellularDifferential C M n := by
  rw [cellularChainComplex_d, eqToHom_cellularChainComplex_X, eqToHom_cellularChainComplex_X_symm]
  exact (Category.id_comp _).trans (Category.comp_id _)

end Chains

/-! ### Module coefficients -/

section Modules

variable {X : Type u} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  {X' : Type u} [TopologicalSpace X'] [T2Space X'] {D' : Set X'} {C' : Set X'} [RelCWComplex C' D']
  (R : Type u) [CommRing R]

/-- Coproducts of modules indexed by the `m`-cells are exact (any number of cells). -/
instance hasExactColimitsOfShape_discrete_cell (m : ℕ) :
    HasExactColimitsOfShape (Discrete (cell C m)) (ModuleCat.{u} R) := inferInstance

/-- Sequential colimits of modules are exact. -/
instance hasExactColimitsOfShape_nat : HasExactColimitsOfShape ℕ (ModuleCat.{u} R) :=
  inferInstance

/-- For module coefficients the skeletal inclusion `(Xⁿ⁺¹, A) ⟶ (X, A)` induces an isomorphism on
`Hₙ`, with no finiteness or dimension hypothesis on the relative CW complex. -/
instance isIso_singularHomologyMap_skeletonBasePairToComplex_module (M : ModuleCat.{u} R)
    (n : ℕ) :
    IsIso ((skeletonBasePair C (n + 1)).singularHomologyMap
      (skeletonBasePairToComplex C (n + 1)) M n) := inferInstance

/-- **The cellular–singular comparison with module coefficients** `M`:
`Hₙ(cellular C; M) ≅ Hₙ(X, A; M)`.  It is Tau Ceti's `TauCeti.cellularSingularHomologyIso` with all
hypotheses discharged. -/
noncomputable def moduleComparisonIso (M : ModuleCat.{u} R) (n : ℕ) :
    (cellularChainComplex C M).homology n ≅ (complexBasePair C).singularHomology M n :=
  cellularSingularHomologyIso C M n

/-- **The cellular–singular comparison over a commutative ring `R`**, coefficients `R`. -/
noncomputable def comparisonIso (n : ℕ) :
    (cellularChainComplex C (ModuleCat.of R R)).homology n ≅
      (complexBasePair C).singularHomology (ModuleCat.of R R) n :=
  moduleComparisonIso C R (ModuleCat.of R R) n

lemma comparisonIso_eq (n : ℕ) :
    comparisonIso C R n = cellularSingularHomologyIso C (ModuleCat.of R R) n := rfl

/-- The `n`-th cellular chain group with module coefficients `M` is the direct sum `cell C n →₀ M`
of one copy of `M` per `n`-cell. -/
noncomputable def cellularChainGroupFinsuppIso (M : ModuleCat.{u} R) (n : ℕ) :
    cellularChainGroup C M n ≅ ModuleCat.of R (cell C n →₀ M) :=
  cellularChainGroupIso C M n ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (ModuleCat.finsuppCoconeIsColimit R M (cell C n))

/-- **The cell summands are the disk characteristic maps**: the summand `single j` of
`cell C n →₀ M` is `Hₙ(Dⁿ, Sⁿ⁻¹; M) ≅ M` followed by the map induced by the characteristic map of
the cell `j`. -/
theorem lsingle_comp_cellularChainGroupFinsuppIso_inv (M : ModuleCat.{u} R) (n : ℕ)
    (j : cell C n) :
    ModuleCat.ofHom (Finsupp.lsingle j (R := R) (M := M)) ≫
        (cellularChainGroupFinsuppIso C R M n).inv =
      (singularHomologyDiskBoundaryPairIso M n).inv ≫
        TopPair.singularHomologyMap (TopPair.sigmaι (fun _ ↦ diskBoundaryPair.{u} n) j ≫
          (sigmaDiskBoundaryPairIso (cell C n) n).hom ≫ characteristicPairMap C n) M n := by
  have h : ModuleCat.ofHom (Finsupp.lsingle j (R := R) (M := M)) ≫
      ((colimit.isColimit _).coconePointUniqueUpToIso
        (ModuleCat.finsuppCoconeIsColimit R M (cell C n))).inv = Sigma.ι (fun _ : cell C n ↦ M) j :=
    (colimit.isColimit (Discrete.functor fun _ : cell C n ↦ ModuleCat.of R M)).comp_coconePointUniqueUpToIso_inv
      (ModuleCat.finsuppCoconeIsColimit R M (cell C n)) (Discrete.mk j)
  rw [← ι_cellularChainGroupIso_inv]
  exact (Category.assoc _ _ _).symm.trans (h =≫ (cellularChainGroupIso C M n).inv)

end Modules

end StableAdams.ArithmeticFractureSquare.CellularSingular
