module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Singular homology of the mapping-path space

Supporting API for `path-connected-acyclic-serre-fiber-edge` (mapping-path clause), via
`localization-mapping-path-inputs` and `covering-and-circle-homology-inputs`.

For `f : X ⟶ B` in `TopCat`, the actual mapping-path space `M_f = {(x, γ) : γ 0 = f x}`
(`StableAdams.ArithmeticFractureSquare.PathModels.mappingPath`):

* the constant-path section `X ⟶ M_f` and the projection `M_f ⟶ X` are mutually inverse homotopy
  equivalences: `pr ∘ const = id` on the nose, and `const ∘ pr ≃ id` by shrinking the paths
  (`mappingPathConstPrHomotopy`);
* hence the constant section induces an isomorphism on Mathlib singular homology
  (`isIso_singularHomology_map_mappingPathConst`);
* its composite with the endpoint map `M_f ⟶ B` is `f` (`mappingPathConstTop_comp_endpoint`).
-/

open CategoryTheory Limits AlgebraicTopology
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SerreSS

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels

section Homotopy

variable {X : Type*} {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The constant-path section is a homotopy inverse of the projection**: the homotopy
`(t, (x, γ)) ↦ (x, s ↦ γ (t s))` from `const ∘ pr` to the identity of `M_f`. -/
def mappingPathConstPrHomotopy (f : C(X, Y)) :
    ContinuousMap.Homotopy ((mappingPathConst f).comp (mappingPathPr f))
      (ContinuousMap.id (mappingPath f)) :=
  let Γ : C((I × mappingPath f) × I, Y) :=
    ⟨fun z => z.1.2.1.2 (projI ((z.1.1 : ℝ) * z.2)), by fun_prop⟩
  let K := mappingPathMk f ((mappingPathPr f).comp ContinuousMap.snd) Γ fun z => by
    show z.2.1.2 (projI ((z.1 : ℝ) * ((0 : I) : ℝ))) = f z.2.1.1
    rw [Set.Icc.coe_zero, mul_zero, projI_zero_eq]
    exact z.2.2
  { toFun := K
    continuous_toFun := K.continuous
    map_zero_left := fun q => mappingPath_ext rfl fun s => by
      show q.1.2 (projI (((0 : I) : ℝ) * s)) = f q.1.1
      rw [Set.Icc.coe_zero, zero_mul, projI_zero_eq]
      exact q.2
    map_one_left := fun q => mappingPath_ext rfl fun s => by
      show q.1.2 (projI (((1 : I) : ℝ) * s)) = q.1.2 s
      rw [Set.Icc.coe_one, one_mul, projI_eq rfl] }

end Homotopy

variable {X B : TopCat.{u}} (f : X ⟶ B)

/-- The mapping-path space `M_f` as a topological space. -/
abbrev mappingPathTop : TopCat.{u} := TopCat.of (mappingPath f.hom)

/-- The endpoint map `M_f ⟶ B`, `(x, γ) ↦ γ 1`. -/
abbrev mappingPathEndpoint : mappingPathTop f ⟶ B := TopCat.ofHom (endpointMap f.hom)

/-- The constant-path section `X ⟶ M_f`. -/
abbrev mappingPathConstTop : X ⟶ mappingPathTop f := TopCat.ofHom (mappingPathConst f.hom)

/-- The projection `M_f ⟶ X`. -/
abbrev mappingPathPrTop : mappingPathTop f ⟶ X := TopCat.ofHom (mappingPathPr f.hom)

/-- The endpoint map is a Serre fibration. -/
theorem isSerreFibration_mappingPathEndpoint :
    IsSerreFibration (mappingPathEndpoint f).hom :=
  isSerreFibration_endpointMap f.hom

/-- **The constant section followed by the endpoint is `f`.** -/
theorem mappingPathConstTop_comp_endpoint :
    mappingPathConstTop f ≫ mappingPathEndpoint f = f := by
  ext x
  rfl

variable (R : Type u) [CommRing R]

/-- **The constant-path section induces an isomorphism on singular homology.** -/
theorem isIso_singularHomology_map_mappingPathConst (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)).map
      (mappingPathConstTop f)) := by
  set Hn := (singularHomologyFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R R)
  refine ⟨Hn.map (mappingPathPrTop f), ?_, ?_⟩
  · rw [← Hn.map_comp, ← Hn.map_id]
    rfl
  · rw [← Hn.map_comp, ← Hn.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := mappingPathPrTop f ≫ mappingPathConstTop f) (g := 𝟙 _)
      (mappingPathConstPrHomotopy f.hom) (ModuleCat.of R R) n

end StableAdams.ArithmeticFractureSquare.SerreSS
