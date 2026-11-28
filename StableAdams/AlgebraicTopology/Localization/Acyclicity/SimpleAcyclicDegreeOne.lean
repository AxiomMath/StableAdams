module

public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import StableAdams.AlgebraicTopology.Postnikov.FiniteTower
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.BottomRow
import Mathlib.Algebra.Order.Star.Int
import StableAdams.AlgebraicTopology.SerreSpectralSequence.EdgeMap.MappingPathHomology
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.ConnectedCover
import StableAdams.AlgebraicTopology.EilenbergMacLane.HomogeneousBarHomology
import StableAdams.AlgebraicTopology.SerreSpectralSequence.Abutment
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Degree one: `H_1(Z; R) = 0` forces `π₁Z ⊗ R = 0`

For the Postnikov tower of a path-connected pointed CW-type `Z` with abelian `π₁` and every commutative
ring `R` in universe `u`, `H_1(Z; R) = 0` implies `R ⊗_ℤ π₁(Z) = 0`
(`subsingleton_tensor_piOneAb`).

Route. The degree-one Hurewicz theorem adapted from Tau Ceti is stated for
`TopCat.{0}` with integral coefficients only, so it is not applicable to `Z : Type u`. Instead the
identification is made through the first stage `P₁ = K(π₁Z, 1)`:
* the unit `u₁ : Z → P₁` is the composite of the homotopy equivalence `Z → M_{u₁}` and the
  endpoint Serre fibration `M_{u₁} → P₁`, whose fibre `Z⟨2⟩` is path connected; the
  Serre bottom-row edge makes `H_1(M_{u₁}; R) → H_1(P₁; R)` surjective, since in degree
  one the bottom row has no outgoing differential (`surjective_serreProj_Hmap_one`); hence
  `H_1(P₁; R) = 0`;
* `H_1(K(A,1); R)` is the first homology of the homogeneous bar complex (`singHomIso`),
  i.e. group homology `H_1(A; R)` with trivial coefficients (`inhomIso`), and Mathlib's
  `groupHomology.H1AddEquivOfIsTrivial` gives `H_1(A; R) ≃ Aᵃᵇ ⊗ R = A ⊗ R`.
This identifies `π₁Z ⊗ R` with a quotient of `H₁(Z; R)`, which is all the argument uses.
-/

open CategoryTheory Limits AlgebraicTopology HomotopicalAlgebra TensorProduct
open StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.PostnikovTower StableAdams.ArithmeticFractureSquare.ConnectedCover
  StableAdams.ArithmeticFractureSquare.FilteredSpectral StableAdams.ArithmeticFractureSquare.SerreSS StableAdams.ArithmeticFractureSquare.SerreSingularTransport
  StableAdams.ArithmeticFractureSquare.HomogeneousBarChains SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory.KanQuillen
open scoped Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.SimpleRAcyclic

variable (R : Type u) [CommRing R]

/-- **In degree one the bottom-row edge is surjective**: for a Serre fibration over a
path-connected base with path-connected fibre over `b₀`, `p_* : H_1(X; R) → H_1(B; R)` is onto. -/
theorem surjective_serreProj_Hmap_one {X B : TopCat.{u}} (p : X ⟶ B)
    [Fibration (TopCat.toSSet.map p)] [PathConnectedSpace B] (b₀ : B)
    [PathConnectedSpace (p.hom ⁻¹' {b₀})] :
    Function.Surjective ((serreProj R p).Hmap 1) := by
  obtain ⟨-, hbij, hrange, -⟩ := serre_bottom_row R p b₀ 1
  have hperm : permPart _ (serreFiltration_firstQuadrant R p) 1 = ⊤ :=
    LinearMap.range_eq_top.2 (rowIncl_succ_surjective (serreFiltration_firstQuadrant R p) le_rfl
      (fun e => E_eq_zero_of_neg (serreFiltration_firstQuadrant R p) (by norm_num) e))
  rw [← LinearMap.range_eq_top, hrange, hperm, Submodule.map_top, LinearMap.range_eq_top]
  exact hbij.2

/-- **The first homology of `K(A, 1)` computes `R ⊗ A`**, in the form used: `H_1(K(A,1); R) = 0`
forces `R ⊗_ℤ A = 0`. -/
theorem subsingleton_tensor_of_isZero_H1_K (A : Type u) [AddCommGroup A]
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj
      (HomogeneousBar.K A))) :
    Subsingleton (R ⊗[ℤ] A) := by
  have h1 : IsZero ((HC R A).homology 1) := h.of_iso (singHomIso R A 1)
  have h2 : IsZero (groupHomology (trivRep R A) 1) :=
    h1.of_iso ((HomologicalComplex.homologyFunctor _ _ 1).mapIso (inhomIso R A)).symm
  have := ModuleCat.subsingleton_of_isZero h2
  have h3 : Subsingleton ((Additive (Group.Abelianization (Multiplicative A))) ⊗[ℤ] R) :=
    (groupHomology.H1AddEquivOfIsTrivial (trivRep R A)).toEquiv.subsingleton_congr.1 this
  let e1 : Additive (Group.Abelianization (Multiplicative A)) ≃ₗ[ℤ] A :=
    (MulEquiv.toAdditive (Group.Abelianization.equivOfComm (H := Multiplicative A)).symm).toIntLinearEquiv
  have h4 : Subsingleton (A ⊗[ℤ] R) :=
    (TensorProduct.congr e1 (LinearEquiv.refl ℤ R)).toEquiv.subsingleton_congr.1 h3
  exact (TensorProduct.comm ℤ R A).toEquiv.subsingleton_congr.2 h4

variable {Z : Type u} [TopologicalSpace Z] [PathConnectedSpace Z] {z₀ : Z}
  (hZ : HasPointedCWType Z z₀) (hab : ∀ a b : π_ 1 Z z₀, a * b = b * a)

/-- **`H_1(Z; R) = 0` forces `H_1(P₁Z; R) = 0`**, through the Serre bottom row of the
mapping-path fibration of `u₁ : Z → P₁Z`. -/
theorem isZero_H1_P_one
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of Z))) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj
      (P hZ hab 1)) := by
  let p := totProjTop hZ hab 0
  have := isKanFibration_toSSet_map p (isSerreFibration_totProj hZ hab 0)
  have := pathConnectedSpace_P hZ hab 1
  have : PathConnectedSpace (p.hom ⁻¹' {base hZ hab (0 + 1)}) := pathConnectedSpace_Cov hZ hab 0
  have hiso := isIso_singularHomology_map_mappingPathConst (TopCat.ofHom (unit hZ hab 1)) R 1
  have hT : IsZero (mathlibH R (TopCat.of (Tot hZ hab 0)) 1) :=
    h.of_iso (@asIso _ _ _ _ _ hiso).symm
  have hTs : Subsingleton (singH R (TopCat.of (Tot hZ hab 0)) 1) :=
    (abutmentEquiv R _ 1).toEquiv.subsingleton_congr.2 (ModuleCat.subsingleton_of_isZero hT)
  have hBs : Subsingleton (singH R (P hZ hab 1) 1) :=
    (surjective_serreProj_Hmap_one R p (base hZ hab (0 + 1))).subsingleton
  have : Subsingleton (mathlibH R (P hZ hab 1) 1) :=
    (abutmentEquiv R _ 1).toEquiv.subsingleton_congr.1 hBs
  exact @ModuleCat.isZero_of_subsingleton _ _ _ this

include hZ in
/-- **Degree one**: if `H_1(Z; R) = 0` then `R ⊗_ℤ π₁(Z, z₀) = 0` (with `π₁` abelian, written
additively as `PiOneAb`). -/
theorem subsingleton_tensor_piOneAb
    (h : IsZero (((singularHomologyFunctor (ModuleCat.{u} R) 1).obj (ModuleCat.of R R)).obj
      (TopCat.of Z))) :
    Subsingleton (R ⊗[ℤ] PiOneAb Z z₀ hab) :=
  subsingleton_tensor_of_isZero_H1_K R _ (isZero_H1_P_one R hZ hab h)

end StableAdams.ArithmeticFractureSquare.SimpleRAcyclic
