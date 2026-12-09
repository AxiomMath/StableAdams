module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
public import StableAdams.Algebra.Homology.ChainComplex.HomologyZero
public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.ThreeRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.PLocalization.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.Grading.FirstHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.SingularUnit
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Low-degree chains of the actual grading comparison

The realization unit transports vanishing back to simplicial chains. In degree
zero, the actual homology map is the coproduct map on connected components.
-/

open CategoryTheory Limits Opposite Simplicial Topology AlgebraicTopology
open HomologicalComplex StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.ModP.Et
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- Vanishing of singular homology of the actual realization transports to simplicial homology. -/
theorem simplicial_homology_isZero_of_realization
    (K : SSet.{u}) (R : Type u) [CommRing R] (k : ℕ)
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) k).obj
      (ModuleCat.of R R)).obj (SSet.toTop.obj K))) :
    IsZero (K.homology (ModuleCat.of R R) k) := by
  let _ := StableAdams.ArithmeticFractureSquare.SimplicialModel.isIso_homologyMap_unit R K k
  have hz : IsZero ((TopCat.toSSet.obj (SSet.toTop.obj K)).homology (ModuleCat.of R R) k) := h
  exact hz.of_iso (asIso (SSet.homologyMap (sSetTopAdj.unit.app K) (ModuleCat.of R R) k))

/-- Every literal localized GL zero Γ-level has zero simplicial first homology. -/
theorem localizedGL_zero_allLevels_simplicial_firstHomology_isZero
    (p : ℕ) [Fact p.Prime] (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0})))
    (n : ℕ) (R : Type 1) [CommRing R] :
    IsZero (((componentwisePLocalization p (glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT)).X.zeroGamma.level n).homology
      (ModuleCat.of R R) 1) :=
  simplicial_homology_isZero_of_realization _ R 1
    (localizedGL_zero_allLevels_firstHomology_isZero p eT n R)

/-- The zeroth homology projection on a vertex agrees with the canonical cycle lift. -/
@[reassoc]
theorem vertex_homologyProjection (K : SSet.{u}) (R : Type u) [Ring R]
    (x : K _⦋0⦌) :
    K.ιChainComplex (R := ModuleCat.of R R) x ≫
        StableAdams.ConnectiveComplexKTheory.HZ.homologyπ₀ (K.chainComplex (ModuleCat.of R R)) =
      (K.chainComplex (ModuleCat.of R R)).liftCycles (K.ιChainComplex x) 0
        (by simp) (by simp) ≫ (K.chainComplex (ModuleCat.of R R)).homologyπ 0 := by
  unfold StableAdams.ConnectiveComplexKTheory.HZ.homologyπ₀
  rw [← Category.assoc]
  congr 1
  apply (cancel_mono ((K.chainComplex (ModuleCat.of R R)).iCycles 0)).1
  simp

/-- The degree-zero homology/component isomorphism is natural for the actual simplicial map. -/
theorem homologyZero_components_naturality
    {K L : SSet.{u}} (f : K ⟶ L) (R : Type u) [Ring R] :
    SSet.homologyMap f (ModuleCat.of R R) 0 ≫ (L.homology₀Iso (ModuleCat.of R R)).hom =
      (K.homology₀Iso (ModuleCat.of R R)).hom ≫
        (sigmaConst.obj (ModuleCat.of R R)).map (TypeCat.ofHom (SSet.mapπ₀ f)) := by
  rw [← cancel_epi (StableAdams.ConnectiveComplexKTheory.HZ.homologyπ₀ (K.chainComplex (ModuleCat.of R R))),
    ← Category.assoc, ← StableAdams.ConnectiveComplexKTheory.HZ.homologyπ₀_naturality
      (SSet.chainComplexMap f (ModuleCat.of R R))]
  apply SSet.chainComplex_hom_ext
  intro x
  simp only [Category.assoc, SSet.ι_chainComplexMap_f_assoc]
  rw [vertex_homologyProjection_assoc, vertex_homologyProjection_assoc]
  simp

/-- A bijection on actual simplicial components gives a zeroth homology isomorphism. -/
theorem homologyZero_isIso_of_components_bijective
    {K L : SSet.{u}} (f : K ⟶ L) (R : Type u) [Ring R]
    (h : Function.Bijective (SSet.mapπ₀ f)) :
    IsIso (SSet.homologyMap f (ModuleCat.of R R) 0) := by
  have : IsIso (TypeCat.ofHom (SSet.mapπ₀ f)) := (isIso_iff_bijective _).2 h
  rw [← isIso_comp_right_iff _ (L.homology₀Iso (ModuleCat.of R R)).hom,
    homologyZero_components_naturality]
  infer_instance

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
