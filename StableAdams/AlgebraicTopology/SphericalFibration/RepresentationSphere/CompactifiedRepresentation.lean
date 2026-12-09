module

public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.CellTrivializationDisconnected
public import StableAdams.AlgebraicTopology.SphericalFibration.RepresentationSphere.Orientation
public import Mathlib.Topology.Compactification.OnePoint.Sphere
public import StableAdams.AlgebraicTopology.BarConstruction.BorelConstruction.HomologySphereFiber
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
public import StableAdams.Topology.Algebra.UnitaryGroup.PathConnected
public import TauCeti.AlgebraicTopology.Singular.Sphere
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Measurability.Init
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star.Unitary
public import StableAdams.Topology.Algebra.UnitaryGroup.TorusMonomialTopology
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The compactified standard representation

`CS ι = OnePoint (ι → ℂ)` is the one-point compactification of `ℂ^ι`, the space `𝕊^i` of the
general-linear and normalizer Gamma-spaces (`i = |ι| > 0`).  The group `GL_ι(ℂ)` acts on it by the
continuous extension of the standard representation; we use the right action `x · a = a⁻¹ x`, and
restrict it along continuous homomorphisms `H →* GL_ι(ℂ)` (`csAction`).  This file records

* the stereographic homeomorphism `CS ι ≃ₜ S^{2|ι|}` and the rational homology of `CS ι`;
* the restricted actions of `U(ι)`, `N_ι^c`, and the connecting action of `N_ι^c` through `U(ι)`;
* the invariant open cover `{x ≠ ∞}, {x ≠ 0}` by contractible pieces.
-/

noncomputable section

open CategoryTheory Limits Simplicial Metric TauCeti AlgebraicTopology
  StableAdams.SectionedFibrationClassification Matrix OnePoint

namespace StableAdams.ConnectiveComplexKTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The one-point compactification of `ℂ^ι`. -/
abbrev CS (ι : Type) [Fintype ι] : Type := OnePoint (ι → ℂ)

theorem finrank_real_pi : Module.finrank ℝ (ι → ℂ) + 1 = Fintype.card (Fin (2 * Fintype.card ι + 1)) := by
  rw [Fintype.card_fin, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    Complex.finrank_real_complex, smul_eq_mul]
  ring

/-- **The stereographic homeomorphism** `CS ι ≃ₜ S^{2|ι|}`. -/
def csHomeo (ι : Type) [Fintype ι] [DecidableEq ι] :
    CS ι ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card ι + 1))) 1 :=
  onePointEquivSphereOfFinrankEq finrank_real_pi

instance : TopologicalSpace.MetrizableSpace (CS ι) :=
  (csHomeo ι).isEmbedding.metrizableSpace

instance : T2Space (CS ι) := inferInstance

instance : SequentialSpace (CS ι) := inferInstance

/-! ### Homology -/

section Homology

variable (n : ℕ) (hn : Fintype.card ι = n + 1)

/-- The rational homology of `CS ι` and of the sphere. -/
def csHomologyIso (q : ℕ) :
    (fibreSSet (CS ι)).homology ratCoeff q ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj ratCoeff).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card ι + 1))) 1)) :=
  ratHomologyHomeo (csHomeo ι) q

include hn in
theorem finrank_csSphere :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * Fintype.card ι + 1))) = (2 * n + 2) + 1 := by
  rw [finrank_euclideanSpace, Fintype.card_fin, hn]
  ring

include hn in
/-- **Vanishing** outside degrees `0` and `2|ι|`. -/
theorem isZero_cs (q : ℕ) (h0 : q ≠ 0) (hq : q ≠ 2 * n + 2) :
    IsZero ((fibreSSet (CS ι)).homology ratCoeff q) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact (isZero_reducedSingularHomologyFunctor_sphere_of_ne ratCoeff (finrank_csSphere n hn)
    hq).of_iso ((csHomologyIso (k + 1)).trans
      ((reducedSingularHomologySuccIso ratCoeff k).app _).symm)

/-- The standard orthonormal basis, reindexed. -/
def csBasis : OrthonormalBasis (Fin ((2 * n + 2) + 1)) ℝ
    (EuclideanSpace ℝ (Fin (2 * Fintype.card ι + 1))) :=
  (EuclideanSpace.basisFun (Fin (2 * Fintype.card ι + 1)) ℝ).reindex
    (finCongr (by rw [hn]; ring))

/-- **The top homology** `H_{2|ι|}(CS ι; ℚ) ≅ ℚ`. -/
def csTopIso : (fibreSSet (CS ι)).homology ratCoeff (2 * n + 2) ≅ ratCoeff :=
  csHomologyIso (2 * n + 2) ≪≫
    ((reducedSingularHomologySuccIso ratCoeff (2 * n + 1)).app _).symm ≪≫
      reducedSingularHomologySphereIso ratCoeff (csBasis n hn)

include hn in
theorem pathConnected_cs : PathConnectedSpace (CS ι) := by
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (2 * Fintype.card ι + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_csSphere n hn]
    exact_mod_cast (by omega : 1 < 2 * n + 2 + 1)
  exact (csHomeo ι).symm.surjective.pathConnectedSpace (csHomeo ι).symm.continuous

include hn in
/-- **`H_0`**: the map to a point is an isomorphism. -/
theorem isIso_cs_zero :
    IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (CS ι)))
      ratCoeff 0) := by
  have := pathConnected_cs n hn
  have hε : IsIso ((fibreSSet (CS ι)).homology₀ε ratCoeff) :=
    inferInstanceAs (IsIso ((TopCat.of (CS ι)).singularHomology₀ε ratCoeff))
  have h := SSet.homologyMap_homology₀ε ratCoeff
    (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (CS ι)))
  have : IsIso (SSet.homologyMap (SSet.stdSimplex.isTerminalObj₀.from (fibreSSet (CS ι)))
      ratCoeff 0 ≫ (Δ[0] : SSet.{0}).homology₀ε ratCoeff) := by
    rw [h]; exact hε
  exact IsIso.of_isIso_comp_right _ ((Δ[0] : SSet.{0}).homology₀ε ratCoeff)

end Homology

/-! ### Actions -/

section Actions

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [SequentialSpace H]
  [T2Space H] (ρ : H →* MatGL ι) (hρ : Continuous ρ)

/-- `x · h = ρ(h)⁻¹ x`. -/
def csAct (x : CS ι) (h : H) : CS ι := compactAct (ρ h)⁻¹ x

include hρ in
theorem continuous_csAct : Continuous fun p : CS ι × H => csAct ρ p.1 p.2 :=
  Continuous.compactAct ((hρ.comp continuous_snd).inv) continuous_fst

/-- **The compactified standard representation**, restricted along `ρ`, as CGWH action data. -/
def csAction : ContRightAction (CS ι) H where
  act := csAct ρ
  act_one x := by simp [csAct, compactAct_one]
  act_mul x g h := by
    simp only [csAct, map_mul, _root_.mul_inv_rev]
    rw [compactAct_mul]
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_of_t2 _
  whG := isWeakHausdorff_of_t2 _
  continuous_mul := (pointAction H).continuous_mul
  continuous_act := (continuous_csAct ρ hρ).comp continuous_kspace_val

theorem csAction_act (x : CS ι) (h : H) : (csAction ρ hρ).act x h = compactAct (ρ h)⁻¹ x := rfl

theorem csAct_infty (h : H) : (csAction ρ hρ).act ∞ h = ∞ := rfl

theorem csAct_zero (h : H) : (csAction ρ hρ).act ((0 : ι → ℂ) : CS ι) h = ((0 : ι → ℂ) : CS ι) := by
  rw [csAction_act, compactAct_coe, mulVec_zero]

end Actions

/-- The unitary group as a subgroup of `GL_ι(ℂ)`. -/
abbrev uRho (ι : Type) [Fintype ι] [DecidableEq ι] : UG ι →* MatGL ι := (uLift ι).ρ

/-- The action of `U(ι)` on `CS ι`. -/
abbrev csU (ι : Type) [Fintype ι] [DecidableEq ι] : ContRightAction (CS ι) (UG ι) :=
  csAction (uRho ι) continuous_uLift

/-- The action of `N_ι^c` on `CS ι`. -/
abbrev csN (ι : Type) [Fintype ι] [DecidableEq ι] : ContRightAction (CS ι) (uLift ι).N :=
  csAction ((uRho ι).comp (uLift ι).N.subtype) (continuous_uLift.comp continuous_subtype_val)

/-- **The connecting action**: `N_ι^c` acts on `CS ι` through the path-connected `U(ι)`. -/
def csConnN (ι : Type) [Fintype ι] [DecidableEq ι] : ConnAction (uLift ι).N (CS ι) (csN ι) where
  K := UG ι
  ι := (uLift ι).N.subtype
  ι_cont := continuous_subtype_val
  act := (csU ι).act
  cont := continuous_csAct _ continuous_uLift
  act_one := (csU ι).act_one
  act_mul := (csU ι).act_mul
  compat _ _ := rfl

theorem csU_continuous : Continuous fun p : CS ι × UG ι => (csU ι).act p.1 p.2 :=
  continuous_csAct _ continuous_uLift

theorem csN_continuous : Continuous fun p : CS ι × (uLift ι).N => (csN ι).act p.1 p.2 :=
  continuous_csAct _ (continuous_uLift.comp continuous_subtype_val)

/-! ### The invariant cover -/

/-- `{x ≠ ∞}`. -/
def csV0 (ι : Type) [Fintype ι] : Set (CS ι) := {∞}ᶜ

/-- `{x ≠ 0}`. -/
def csVinf (ι : Type) [Fintype ι] : Set (CS ι) := {((0 : ι → ℂ) : CS ι)}ᶜ

theorem isOpen_csV0 : IsOpen (csV0 ι) := isClosed_singleton.isOpen_compl

theorem isOpen_csVinf : IsOpen (csVinf ι) := isClosed_singleton.isOpen_compl

theorem csV0_union : csV0 ι ∪ csVinf ι = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  by_cases h : x = ∞
  · right; rw [h]; exact OnePoint.infty_ne_coe _
  · left; exact h

/-- The complement of a point is contractible. -/
theorem contractible_cs_compl (x : CS ι) : ContractibleSpace ({x}ᶜ : Set (CS ι)) := by
  have := contractibleSpace_sphere_compl_singleton (csHomeo ι x)
  let e : ({x}ᶜ : Set (CS ι)) ≃ₜ ({csHomeo ι x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ
      (Fin (2 * Fintype.card ι + 1))) 1)) :=
    (csHomeo ι).subtype fun y => by simp
  exact e.contractibleSpace

end StableAdams.ConnectiveComplexKTheory
