module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CollapsedDifferential
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.AcyclicDegreeOne

import all StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CollapsedDifferential
import all StableAdams.AlgebraicTopology.CellularHomology.SingularComparison
import all Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all Mathlib.CategoryTheory.Limits.HasLimits
import all StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
import all TauCeti.AlgebraicTopology.Cellular.Chains
import all TauCeti.AlgebraicTopology.Cellular.CharacteristicMap
import all TauCeti.AlgebraicTopology.Cellular.Comparison
import all TauCeti.AlgebraicTopology.Cellular.Coproduct
import all TauCeti.AlgebraicTopology.Cellular.Homology
import all TauCeti.AlgebraicTopology.Disk
import all TauCeti.AlgebraicTopology.Singular.DiskSphere
import all TauCeti.AlgebraicTopology.Singular.Triple
import all TauCeti.Topology.Category.TopPair
import all Mathlib.CategoryTheory.Limits.Preserves.Basic
import all TauCeti.AlgebraicTopology.RelativeCellComplex.AttachCells
import all TauCeti.AlgebraicTopology.Singular.Additivity
import all TauCeti.AlgebraicTopology.Singular.Reduced
import all TauCeti.AlgebraicTopology.Singular.ReducedRelative
import all TauCeti.AlgebraicTopology.Singular.Sphere
import all TauCeti.Analysis.Normed.Module.Ball.Homeomorph
import all TauCeti.Analysis.Normed.Module.Ball.Radial.Push
import all TauCeti.Topology.CWComplex.Classical.Skeleton.Neighborhood
import all TauCeti.Topology.Category.TopCat.Fiber
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.DiskGeneratorBaseChange
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.IncidenceTransfer

@[expose] public section

open private cellularChainComplex_d_eq from StableAdams.AlgebraicTopology.CellularHomology.SingularComparison

/-!
# The relative cellular complex of `j_{s,n,k}` is `R --(±s)--> R`

The relative cellular
complex of `j_{s,n,k}` over `R` is `R --s--> R` up to the suspension sign.

`jCellular_differential_isDegree`: for every `s : ℤ`, `n ≥ 1`, `k ≥ 0` with `n + k ≥ 2` (in
particular for every `j ∈ J`, where `n ≥ 2`) and every commutative ring `R : Type`, the
proposition `JCellularDifferentialIsDegree s n k R` holds: under the rank-one identifications
`jCellularIso₂`, `jCellularIso₁` of the cellular chain groups (Tau Ceti's disk generators pushed
forward by the characteristic maps), the cellular differential is multiplication by `ε s` with
`ε = ±1`.

Route (`m = n + k`):
* collapsing the source `range j` and reading the `m`-cell as the top cell of `S^m` gives a map of
  skeletal pairs to the one-cell complex `sphereCW m`; it sends the class of the `m`-cell to the
  class `κ` of the top cell (`cellClass₁_comp_collapsePair`), an isomorphism;
* after the collapse, the attaching map of the `(m+1)`-cell of `j_{s,n,k}` is the degree map
  `d_{s,m}` composed with the attaching map for `j_{1,m,0}` (`attachCollapse_eq`, by the slice
  formula for the pinch-fold), and `d_{s,m}` acts on `H_m(S^m; R)` by `s` (`homologyMap_degreeMap`,
  via the cubical Hurewicz classes); hence the differential of `j_{s,n,k}` is `s` times that of
  `j_{1,m,0}` after the collapse (`cellClass₂_comp_differential_comp_collapsePair`);
* for `j_{1,m,0}`, whose source includes by a homology isomorphism, the integral differential is an
  isomorphism, hence `±1` (`isIso_cellularDifferential_one`, `exists_incidence_of_isIso_Zu`), and
  this transfers to every `R` because coefficient change preserves the ratio of consecutive disk
  generators (`incidence_transfer`, `diskUnit_succ_eq'`).
-/

open CategoryTheory Limits Topology Set TauCeti StableAdams.ArithmeticFractureSquare.IntegralCoeff
  StableAdams.ArithmeticFractureSquare.CellularBaseChange StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW sphereCW

instance uniqueJCWOne₁ (m : ℕ) [NeZero m] :
    Unique (RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) m) :=
  uniqueJCWCell₁.{u} 1 m 0

instance uniqueJCWOne₂ (m : ℕ) [NeZero m] :
    Unique (RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (m + 1)) :=
  uniqueJCWCell₂.{u} 1 m 0

/-- **The incidence number of `j_{1,m,0}` is `±1`** over every commutative ring. -/
theorem incidence_one (R : Type) [CommRing R] (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (ModuleCat.of R R)
          (m + 1) default ≫
        cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
          (ModuleCat.of R R) m =
      ε • cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (ModuleCat.of R R)
          m default := by
  obtain ⟨ε, hε, h⟩ := exists_incidence_of_isIso_Zu
    (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) m
    (isIso_cellularDifferential_one.{u} m)
  exact ⟨ε, hε, incidence_transfer _ R m default default ε h (diskUnit_succ_eq' R m hm)⟩

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW sphereCW

/-- **`Γ_m = ±κ`**: for `j_{1,m,0}` the collapsed differential is `±` the top-cell class. -/
theorem gammaClass_eq_smul (R : Type) [CommRing R] (m : ℕ) [NeZero m] (hm : 2 ≤ m) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ gammaClass.{u} R m =
      ε • cellClass (univ : Set (TopCat.of (CubeSphere m))) (ModuleCat.of R R) m default := by
  obtain ⟨ε, hε, h1⟩ := incidence_one.{u} R m hm
  refine ⟨ε, hε, ?_⟩
  have hg : gammaClass.{u} R m =
      (cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (ModuleCat.of R R)
          (m + 1) default ≫
        cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
          (ModuleCat.of R R) m) ≫
        TopPair.singularHomologyMap (collapsePair.{u} 1 m 0) (ModuleCat.of R R) m :=
    (Category.assoc _ _ _).symm
  have e₁' : cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (ModuleCat.of R R)
        m default ≫ TopPair.singularHomologyMap (collapsePair.{u} 1 m 0) (ModuleCat.of R R) m =
      cellClass (univ : Set (TopCat.of (CubeSphere m))) (ModuleCat.of R R) m default :=
    cellClass₁_comp_collapsePair.{u} 1 m 0 (ModuleCat.of R R) default default
  rw [hg, h1, Linear.smul_comp, e₁']

/-- **The cellular differential of `j_{s,n,k}` is `±s`**: for `n + k ≥ 2` and every commutative
ring `R`, the differential `C_{n+k+1} → C_{n+k}` of the relative cellular complex is
multiplication by `ε s`, `ε = ±1`, under the rank-one identifications by cell classes. -/
theorem cellClass₂_comp_differential (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ) (R : Type) [CommRing R]
    (hnk : 2 ≤ n + k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (ModuleCat.of R R)
          (n + k + 1) default ≫
        cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
          (ModuleCat.of R R) (n + k) =
      (ε * s) • cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
          (ModuleCat.of R R) (n + k) default := by
  obtain ⟨ε, hε, hΓ⟩ := gammaClass_eq_smul.{u} R (n + k) hnk
  refine ⟨ε, hε, ?_⟩
  have e₁ := cellClass₁_comp_collapsePair.{u} s n k (ModuleCat.of R R) default default
  have e₂ := cellClass₂_comp_differential_comp_collapsePair.{u} R s n k hnk
  have hiso : IsIso (TopPair.singularHomologyMap (collapsePair.{u} s n k) (ModuleCat.of R R)
      (n + k)) := by
    have h₁ : IsIso (cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
        (ModuleCat.of R R) (n + k) default) := isIso_cellClass _ R _ _
    have h₂ : IsIso (cellClass (univ : Set (TopCat.of (CubeSphere (n + k))))
        (ModuleCat.of R R) (n + k) default) := isIso_cellClass _ R _ _
    have : TopPair.singularHomologyMap (collapsePair.{u} s n k) (ModuleCat.of R R) (n + k) =
        inv (cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
          (ModuleCat.of R R) (n + k) default) ≫ cellClass (univ : Set (TopCat.of
            (CubeSphere (n + k)))) (ModuleCat.of R R) (n + k) default := by
      rw [← e₁, IsIso.inv_hom_id_assoc]
    rw [this]
    infer_instance
  rw [← cancel_mono (TopPair.singularHomologyMap (collapsePair.{u} s n k) (ModuleCat.of R R)
    (n + k)), Category.assoc, e₂, hΓ, Linear.smul_comp, e₁, smul_smul, mul_comm]

/-- **Degree computation.** For
`n + k ≥ 2` and every commutative ring `R : Type`, the relative cellular complex of `j_{s,n,k}`
is `R --(±s)--> R` under `jCellularIso₂`, `jCellularIso₁`. -/
theorem jCellular_differential_isDegree (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ) (R : Type)
    [CommRing R] (hnk : 2 ≤ n + k) : JCellularDifferentialIsDegree.{u} s n k R := by
  obtain ⟨ε, hε, h⟩ := cellClass₂_comp_differential.{u} s n k R hnk
  refine ⟨ε, hε, ?_⟩
  have i₂ : (jCellularIso₂.{u} s n k R).inv =
      cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (ModuleCat.of R R)
        (n + k + 1) default :=
    uniqueIso_inv_eq_cellClass _ R (n + k + 1)
  have i₁ : (jCellularIso₁.{u} s n k R).inv =
      cellClass (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k))) (ModuleCat.of R R)
        (n + k) default :=
    uniqueIso_inv_eq_cellClass _ R (n + k)
  have hd : (jCellular.{u} s n k R).d (n + k + 1) (n + k) =
      cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} s n k)))
        (ModuleCat.of R R) (n + k) :=
    cellularChainComplex_d_eq _ _ _
  have key : (jCellularIso₂.{u} s n k R).inv ≫ (jCellular.{u} s n k R).d (n + k + 1) (n + k) =
      (ε * s) • (jCellularIso₁.{u} s n k R).inv :=
    (congrArg₂ (· ≫ ·) i₂ hd).trans (h.trans (congrArg _ i₁.symm))
  rw [← Category.assoc, key, Linear.smul_comp, Iso.inv_hom_id]
  ext
  change ((ε * s : ℤ) • (1 : R) : R) = ((ε * s : ℤ) : R) • (1 : R)
  rw [zsmul_eq_mul, smul_eq_mul]

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
