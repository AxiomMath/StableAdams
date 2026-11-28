module

import all Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.Basic.Real.Basic
import all Mathlib.CategoryTheory.Iso
import all TauCeti.AlgebraicTopology.Cellular.Chains
import all TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import all TauCeti.Topology.CWComplex.Abstract.Classical

import all StableAdams.AlgebraicTopology.CellularHomology.SingularComparison
public import StableAdams.AlgebraicTopology.SingularHomology.Coefficients.IntegralComparison
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.Connectivity
import Batteries.Tactic.OpenPrivate
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Collapse
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open private cellularChainComplex_d_eq from StableAdams.AlgebraicTopology.CellularHomology.SingularComparison

/-!
# The generator `j_{1,m,0}` has acyclic relative cellular complex

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`.

For `s = 1` and `k = 0`, the source `range j` of `j_{1,m,0}` is a copy of `S^m`, and the composite
`S^m → range j ⊆ B_{1,m} ∧ I^0₊ → B_{1,m} → S^m` is the degree-one map, the identity. Since
`B_{1,m} ∧ I^0₊ ≃ B_{1,m} ≃ S^m`, the inclusion of the source induces isomorphisms on singular
homology with any coefficients (`isIso_homologyMap_complexBasePair_map`), so the relative singular
homology of `j_{1,m,0}` vanishes, hence so does its relative cellular homology, and the integral
cellular differential is an isomorphism (`isIso_cellularDifferential_one`).
-/

open CategoryTheory Limits Topology Set TauCeti StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.IntegralCoeff

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### Relative homology vanishes when the subspace inclusion is a homology isomorphism -/

section Pair

variable {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (P : TopPair.{0}) (M : A)

theorem isZero_singularHomology_of_isIso
    (h : ∀ q, IsIso (SSet.homologyMap (TopCat.toSSet.map P.map) M q)) (q : ℕ) :
    IsZero (P.singularHomology M q) := by
  have hπ : ∀ q, P.singularHomologyπ M q = 0 := fun q =>
    (P.singularHomology_exact_space M q).epi_f_iff.1 inferInstance
  cases q with
  | zero =>
    have : Epi (P.singularHomologyπ M 0) := inferInstance
    exact IsZero.of_epi_eq_zero _ (hπ 0)
  | succ p =>
    have hδ : P.singularHomologyδ M (p + 1) p = 0 :=
      (P.singularHomology_exact_subspace M (p + 1) p rfl).mono_g_iff.1
        (@IsIso.mono_of_iso _ _ _ _ _ (h p))
    exact (P.singularHomology_exact_relative M (p + 1) p rfl).isZero_X₂ (hπ (p + 1)) hδ

end Pair

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW

section One

variable (m : ℕ) [NeZero m]

/-- The unique point of `I^0`. -/
def cubeZeroPt : Cube 0 := fun i => i.elim0

theorem eq_cubeZeroPt (t : Cube 0) : t = cubeZeroPt := funext fun i => i.elim0

theorem tpt_mem_skeleton_zero (x : CubeSphere m) :
    tpt.{u} 1 m 0 (SphereDegree.i 1 m x) cubeZeroPt ∈
      (RelCWComplex.skeletonLT (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) 0 :
        Set (SphereDegree.jTarget.{u} 1 m 0)) := by
  rw [RelCWComplex.skeletonLT_zero_eq_base]
  exact ⟨srcR.{u} 1 m 0 x cubeZeroPt, jMap_srcR.{u} 1 m 0 x cubeZeroPt⟩

/-- `S^m → range j_{1,m,0}`, `x ↦ [i x, *]`. -/
def srcSphere : C(CubeSphere m,
    (RelCWComplex.skeletonLT (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) 0 :
      Set (SphereDegree.jTarget.{u} 1 m 0))) where
  toFun x := ⟨tpt.{u} 1 m 0 (SphereDegree.i 1 m x) cubeZeroPt, tpt_mem_skeleton_zero.{u} m x⟩
  continuous_toFun := ((continuous_smk.{u} (SphereDegree.bBase 1 m)).comp
    ((SphereDegree.i 1 m).continuous.prodMk continuous_const)).subtype_mk _

theorem srcSphere_bijective : Function.Bijective (srcSphere.{u} m) := by
  constructor
  · intro x x' h
    have h' := congrArg Subtype.val h
    rcases (smk_eq_iff.{u} _).1 h' with ⟨h₁, -⟩ | ⟨h₁, h₂⟩
    · exact i_injective 1 m h₁
    · exact ((i_eq_bBase_iff 1 m x).1 h₁).trans ((i_eq_bBase_iff 1 m x').1 h₂).symm
  · rintro ⟨p, hp⟩
    have hp' : p ∈ range (SphereDegree.jMap.{u} 1 m 0) := by
      rwa [RelCWComplex.skeletonLT_zero_eq_base] at hp
    rcases (mem_range_jMap_iff.{u} 1 m 0 p).1 hp' with h | ⟨b, t, ht, -⟩ | ⟨x, t, h⟩
    · refine ⟨sphereBase m, Subtype.ext ?_⟩
      change tpt.{u} 1 m 0 (SphereDegree.i 1 m (sphereBase m)) cubeZeroPt = p
      rw [h, SphereDegree.i_base]
      exact smk_base.{u} _ _
    · rw [cubeBoundary_zero] at ht
      exact absurd ht (Set.notMem_empty _)
    · refine ⟨x, Subtype.ext ?_⟩
      change tpt.{u} 1 m 0 (SphereDegree.i 1 m x) cubeZeroPt = p
      rw [h, eq_cubeZeroPt t]

/-- The homotopy equivalence `B_{1,m} ∧ I^0₊ ≃ S^m`, on the whole complex. -/
def targetEquiv : ContinuousMap.HomotopyEquiv
    (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) (CubeSphere m) :=
  (Homeomorph.Set.univ (SphereDegree.jTarget.{u} 1 m 0)).toHomotopyEquiv.trans
    ((jTargetHomotopyEquiv.{u} 1 m 0).trans (bHomotopyEquiv 1 m))

theorem targetEquiv_srcSphere (x : CubeSphere m) :
    (targetEquiv.{u} m).toFun ⟨(srcSphere.{u} m x).1, trivial⟩ = x :=
  degreeMap_one m x

end One

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW

section OneHomology

variable (m : ℕ) [NeZero m] {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (M : A)

/-- **The source of `j_{1,m,0}` includes by a homology isomorphism.** -/
theorem isIso_homologyMap_complexBasePair_map (q : ℕ) :
    IsIso (SSet.homologyMap (TopCat.toSSet.map
      (complexBasePair (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))).map) M q) := by
  set P := complexBasePair (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
  let e := (srcSphere.{u} m).continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (srcSphere_bijective.{u} m))
  let fα : TopCat.of (CubeSphere m) ⟶ P.snd := (TopCat.isoOfHomeo e).hom
  let fβ : P.fst ⟶ TopCat.of (CubeSphere m) := TopCat.ofHom (targetEquiv.{u} m).toFun
  have hcomp : fα ≫ P.map ≫ fβ = 𝟙 _ := by
    ext x
    exact targetEquiv_srcSphere.{u} m x
  have h₁ : IsIso (SSet.homologyMap (TopCat.toSSet.map fα) M q) := by
    have : IsIso fα := inferInstance
    exact inferInstanceAs (IsIso ((SSet.homologyFunctor M q).map (TopCat.toSSet.map fα)))
  have h₂ : IsIso (SSet.homologyMap (TopCat.toSSet.map fβ) M q) :=
    ((targetEquiv.{u} m).singularHomologyIso M q).isIso_hom
  have h := congrArg (fun f => SSet.homologyMap (TopCat.toSSet.map f) M q) hcomp
  simp only [Functor.map_comp, SSet.homologyMap_comp, CategoryTheory.Functor.map_id,
    SSet.homologyMap_id] at h
  have : SSet.homologyMap (TopCat.toSSet.map P.map) M q =
      inv (SSet.homologyMap (TopCat.toSSet.map fα) M q) ≫
        inv (SSet.homologyMap (TopCat.toSSet.map fβ) M q) := by
    calc SSet.homologyMap (TopCat.toSSet.map P.map) M q
        = inv (SSet.homologyMap (TopCat.toSSet.map fα) M q) ≫
            (SSet.homologyMap (TopCat.toSSet.map fα) M q ≫
              SSet.homologyMap (TopCat.toSSet.map P.map) M q ≫
                SSet.homologyMap (TopCat.toSSet.map fβ) M q) ≫
              inv (SSet.homologyMap (TopCat.toSSet.map fβ) M q) := by simp
      _ = _ := by rw [h, Category.id_comp]
  rw [this]
  infer_instance

end OneHomology

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

attribute [local instance] jCW

/-- A chain complex concentrated in degrees `p + 1`, `p + 2` with vanishing homology there has an
invertible differential `d_{p+2}`. -/
theorem isIso_d_of_isZero {A : Type*} [Category A] [Abelian A] (K : ChainComplex A ℕ) (p : ℕ)
    (h₀ : IsZero (K.X p)) (h₃ : IsZero (K.X (p + 3))) (h₁ : IsZero (K.homology (p + 1)))
    (h₂ : IsZero (K.homology (p + 2))) : IsIso (K.d (p + 2) (p + 1)) := by
  have hm : Mono (K.d (p + 2) (p + 1)) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (p + 3) (p + 2) (p + 1) (by simp) (by simp)] at h₂
    exact (ShortComplex.exact_iff_mono _ (h₃.eq_of_src _ _)).1 h₂
  have he : Epi (K.d (p + 2) (p + 1)) := by
    rw [← HomologicalComplex.exactAt_iff_isZero_homology,
      HomologicalComplex.exactAt_iff' _ (p + 2) (p + 1) p (by simp) (by simp)] at h₁
    exact (ShortComplex.exact_iff_epi _ (h₀.eq_of_tgt _ _)).1 h₁
  exact isIso_of_mono_of_epi _

section OneIso

variable (m : ℕ) [NeZero m]

theorem isZero_jCW_chainGroup {A : Type*} [Category A] [HasCoproducts.{0} A] [Abelian A] (M : A)
    {q : ℕ} (h₁ : q ≠ m) (h₂ : q ≠ m + 1) :
    IsZero (cellularChainGroup (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) M q) := by
  have : IsEmpty (RelCWComplex.cell (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0))) q) :=
    isEmpty_jRelCW_attachCells.{u} 1 m 0 h₁ h₂ (not_isMax q)
  exact isZero_cellularChainGroup _ q M

/-- **The integral cellular differential of `j_{1,m,0}` is an isomorphism.** -/
theorem isIso_cellularDifferential_one :
    IsIso (cellularDifferential (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
      Zu.{0} m) := by
  set C := (univ : Set (TopCat.of (SphereDegree.jTarget.{u} 1 m 0)))
  have hrel : ∀ q, IsZero ((complexBasePair C).singularHomology Zu.{0} q) :=
    isZero_singularHomology_of_isIso _ _ (isIso_homologyMap_complexBasePair_map.{u} m Zu.{0})
  have hcell : ∀ q, IsZero ((cellularChainComplex C Zu.{0}).homology q) := fun q =>
    (hrel q).of_iso (CellularSingular.moduleComparisonIso C ℤ Zu.{0} q)
  obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by have := NeZero.ne m; omega⟩
  have h := isIso_d_of_isZero (cellularChainComplex C Zu.{0}) p
    (isZero_jCW_chainGroup.{u} (p + 1) Zu.{0} (by omega) (by omega))
    (isZero_jCW_chainGroup.{u} (p + 1) Zu.{0} (by omega) (by omega)) (hcell _) (hcell _)
  rw [cellularChainComplex_d_eq] at h
  exact h

end OneIso

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
