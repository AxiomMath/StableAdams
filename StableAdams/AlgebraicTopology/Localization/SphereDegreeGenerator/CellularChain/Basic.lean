module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.RelativeCW
public import StableAdams.AlgebraicTopology.CellularHomology.SingularComparison
import all TauCeti.AlgebraicTopology.Cellular.Chains
import all TauCeti.Topology.CWComplex.Abstract.Classical
import all Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import all Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
public import TauCeti.Topology.CWComplex.Abstract.Classical
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Monoidal.Mon
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The relative cellular complex of a generator

The relative cellular
complex of `j_{s,n,k}` over `R` is `R --(±s)--> R`, hence acyclic (when `s` is a unit of `R`).

Proved here, for the relative CW structure `jRelCW` of `j_{s,n,k}` (read classically through the
Tau Ceti comparison `TopCat.RelativeCWComplex.toRelCWComplex`) and Tau Ceti's cellular chain
complex `jCellular s n k R` (degree `m`: `Hₘ(Xᵐ, Xᵐ⁻¹; R)`, differential the connecting morphism
of the triple of consecutive skeleta):

* `isZero_jCellular_X`: the chain groups vanish outside degrees `n + k` and `n + k + 1`;
* `jCellularIso₁`, `jCellularIso₂`: the chain groups in degrees `n + k` and `n + k + 1` are free
  of rank one, `≅ R` (one cell each, through the characteristic maps);
* `jCellularHomologyIso`: the cellular homology is the relative singular homology
  `Hₘ(B ∧ I^k₊, range j; R)` (the cellular–singular comparison);
* `jCellular_acyclic_of_isIso`: if the only possibly nonzero differential
  `d : C_{n+k+1} → C_{n+k}` is an isomorphism, the complex is acyclic, and
  `jCellular_acyclic_of_degree`: if `d` is multiplication by `±s` under the rank-one
  identifications and `s` is a unit of `R`, the complex is acyclic.

**Not proved here**: `JCellularDifferentialIsDegree s n k R`, that the differential
`d : C_{n+k+1} → C_{n+k}` is multiplication by `ε s` (`ε = ±1`) under `jCellularIso₂`,
`jCellularIso₁`. This is the degree computation of the attaching map of the cylinder cell
(the composite `∂I^{n+k+1} → S₁ → S₁/A ≅ S^n ∧ S^k` collapses all faces but `τ = 1`, where it is
`d_{s,n} ∧ 1`), which needs the homological degree of the pinch-fold map. It is a hypothesis
of `jCellular_acyclic_of_degree` only, and no unconditional statement depends on it.
-/

open CategoryTheory Limits Topology Set TauCeti

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Cellular

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

/-- The classical relative CW structure on `B ∧ I^k₊` relative to the range of `j_{s,n,k}`. -/
abbrev jCW : Topology.RelCWComplex (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
    (range (TopCat.ofHom (SphereDegree.jMap.{u} s n k))) :=
  (jRelCW.{u} s n k).toRelCWComplex

instance t2Space_ofJTarget : T2Space (TopCat.of (SphereDegree.jTarget.{u} s n k)) :=
  t2Space_jTarget.{u} s n k

variable (R : Type) [CommRing R]

/-- **The relative cellular chain complex of `j_{s,n,k}` over `R`.** -/
def jCellular : ChainComplex (ModuleCat.{0} R) ℕ :=
  letI := jCW.{u} s n k
  cellularChainComplex (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (ModuleCat.of R R)

/-- The cellular chain groups vanish outside degrees `n + k` and `n + k + 1`. -/
theorem isZero_jCellular_X {m : ℕ} (h₁ : m ≠ n + k) (h₂ : m ≠ n + k + 1) :
    IsZero ((jCellular.{u} s n k R).X m) := by
  let := jCW.{u} s n k
  have : IsEmpty (Topology.RelCWComplex.cell
      (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) m) :=
    isEmpty_jRelCW_attachCells.{u} s n k h₁ h₂ (not_isMax m)
  exact isZero_cellularChainGroup _ m _

/-- The cellular chain group in degree `n + k` is `R` (one `(n + k)`-cell). -/
@[no_expose] def jCellularIso₁ : (jCellular.{u} s n k R).X (n + k) ≅ ModuleCat.of R R :=
  letI := jCW.{u} s n k
  haveI : Unique (Topology.RelCWComplex.cell
      (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k)) :=
    (jRelCWCells₁.{u} s n k).unique
  CellularSingular.cellularChainGroupFinsuppIso _ R (ModuleCat.of R R) (n + k) ≪≫
    (Finsupp.uniqueLinearEquiv R R default).toModuleIso

/-- The cellular chain group in degree `n + k + 1` is `R` (one `(n + k + 1)`-cell). -/
@[no_expose] def jCellularIso₂ : (jCellular.{u} s n k R).X (n + k + 1) ≅ ModuleCat.of R R :=
  letI := jCW.{u} s n k
  haveI : Unique (Topology.RelCWComplex.cell
      (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (n + k + 1)) :=
    (jRelCWCells₂.{u} s n k).unique
  CellularSingular.cellularChainGroupFinsuppIso _ R (ModuleCat.of R R) (n + k + 1) ≪≫
    (Finsupp.uniqueLinearEquiv R R default).toModuleIso

/-- The cellular homology of `j_{s,n,k}` is the relative singular homology of
`(B ∧ I^k₊, range j)`. -/
def jCellularHomologyIso (m : ℕ) :
    (jCellular.{u} s n k R).homology m ≅
      (letI := jCW.{u} s n k
       complexBasePair (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))).singularHomology
        (ModuleCat.of R R) m :=
  letI := jCW.{u} s n k
  CellularSingular.comparisonIso _ R m

/-- **Acyclicity from the differential.** If the differential `C_{n+k+1} → C_{n+k}` is an
isomorphism, the relative cellular complex of `j_{s,n,k}` is acyclic. -/
theorem jCellular_acyclic_of_isIso
    (h : IsIso ((jCellular.{u} s n k R).d (n + k + 1) (n + k))) :
    ∀ m, IsZero ((jCellular.{u} s n k R).homology m) := by
  intro m
  have hpos : 1 ≤ n + k := by have := NeZero.ne n; omega
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases h₁ : m = n + k
  · subst h₁
    obtain ⟨p, hp⟩ : ∃ p, n + k = p + 1 := ⟨n + k - 1, by omega⟩
    rw [HomologicalComplex.exactAt_iff' _ (n + k + 1) (n + k) p (by simp) (by simp [hp])]
    rw [ShortComplex.exact_iff_epi]
    · exact inferInstanceAs (Epi ((jCellular.{u} s n k R).d (n + k + 1) (n + k)))
    · exact (isZero_jCellular_X.{u} s n k R (m := p) (by omega) (by omega)).eq_of_tgt _ _
  · by_cases h₂ : m = n + k + 1
    · subst h₂
      rw [HomologicalComplex.exactAt_iff' _ (n + k + 2) (n + k + 1) (n + k) (by simp) (by simp)]
      rw [ShortComplex.exact_iff_mono]
      · exact inferInstanceAs (Mono ((jCellular.{u} s n k R).d (n + k + 1) (n + k)))
      · exact (isZero_jCellular_X.{u} s n k R (m := n + k + 2) (by omega) (by omega)).eq_of_src _ _
    · rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_jCellular_X.{u} s n k R h₁ h₂)

/-- **Degree of the attaching map**: the cellular differential of
`j_{s,n,k}` is multiplication by `±s` under the rank-one identifications. -/
def JCellularDifferentialIsDegree : Prop :=
  ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
    (jCellularIso₂.{u} s n k R).inv ≫ (jCellular.{u} s n k R).d (n + k + 1) (n + k) ≫
        (jCellularIso₁.{u} s n k R).hom =
      ModuleCat.ofHom (((ε * s : ℤ) : R) • LinearMap.id)

/-- **Acyclicity, conditional on the degree computation.** If the differential is
multiplication by `±s` and `s` is a unit of `R`, the relative cellular complex is acyclic. -/
theorem jCellular_acyclic_of_degree (hd : JCellularDifferentialIsDegree.{u} s n k R)
    (hs : IsUnit (s : R)) : ∀ m, IsZero ((jCellular.{u} s n k R).homology m) := by
  obtain ⟨ε, hε, hd⟩ := hd
  apply jCellular_acyclic_of_isIso
  have hu : IsUnit (((ε * s : ℤ) : R)) := by
    rw [Int.cast_mul]
    refine IsUnit.mul ?_ hs
    rcases hε with rfl | rfl <;> simp
  obtain ⟨u', hu'⟩ := hu
  let e : ModuleCat.of R R ≅ ModuleCat.of R R :=
    (LinearEquiv.smulOfUnit u').toModuleIso
  have he : e.hom = ModuleCat.ofHom (((ε * s : ℤ) : R) • LinearMap.id) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    change (u' : R) • x = (((ε * s : ℤ) : R) • LinearMap.id) x
    rw [hu']
    rfl
  have key : (jCellular.{u} s n k R).d (n + k + 1) (n + k) =
      (jCellularIso₂.{u} s n k R).hom ≫ e.hom ≫ (jCellularIso₁.{u} s n k R).inv := by
    rw [he, ← hd]
    simp
  rw [key]
  infer_instance

end Cellular

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
