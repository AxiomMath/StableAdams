module

public import StableAdams.AlgebraicTopology.Cohomology.Cup.CrossProduct
import all TauCeti.Algebra.Homology.Kronecker
import all TauCeti.Algebra.Homology.Monoidal.Cup
import all TauCeti.Algebra.Homology.Monoidal.Homology.Cross
import all TauCeti.Algebra.Homology.Monoidal.Tensor.Cochain
import all TauCeti.AlgebraicTopology.Cohomology.CrossProduct
import all TauCeti.AlgebraicTopology.Cohomology.Kronecker
import all TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
import all TauCeti.AlgebraicTopology.Singular.CrossProduct
import all TauCeti.AlgebraicTopology.Singular.Shuffle
import all TauCeti.Topology.PathSpace.Moore
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
import Mathlib.CategoryTheory.Monoidal.Mon
import StableAdams.AlgebraicTopology.Cohomology.Cup.Powers
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory HomologicalComplex
open TauCeti
noncomputable section

namespace StableAdams.OddSphereHomotopyType.Rational

theorem homologyCross_kronecker_cup_of_ne
    (A B : ChainComplex (ModuleCat.{0} ℚ) ℕ)
    {M N P : ModuleCat.{0} ℚ} (μ : M ⊗ N ⟶ P)
    (p q r s n : ℕ) (h : p + q = n) (hr : r + s = n) (hne : p ≠ r)
    (a : (A.linearYonedaObj ℚ M).homology r)
    (b : (B.linearYonedaObj ℚ N).homology s) :
    HomologicalComplex.homologyCross A B p q n h ≫
        ChainComplex.kronecker ℚ (HomologicalComplex.tensorObj A B) P n
          (ChainComplex.cup ℚ (𝟙 (HomologicalComplex.tensorObj A B)) μ r s n hr a b) = 0 := by
  obtain ⟨α, rfl⟩ := moduleCat_homologyπ_surjective _ r a
  obtain ⟨β, rfl⟩ := moduleCat_homologyπ_surjective _ s b
  apply homology_tensor_homology_hom_ext A B p q
  rw [ChainComplex.cup_homologyπ, homologyπ_tensorHom_homologyCross_assoc,
    ChainComplex.kronecker_homologyπ, ChainComplex.iCycles_cupCycles]
  erw [ChainComplex.cupCochain_apply]
  simp only [id_f, Category.id_comp]
  rw [cyclesCross_iCycles_assoc]
  erw [ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ h hne]
  simp

theorem singularHomologyCross_kronecker_cross_of_ne
    (X Y : TopCat.{0}) (R S : ModuleCat.{0} ℚ)
    {M N P : ModuleCat.{0} ℚ} (μ : M ⊗ N ⟶ P)
    (p q r s n : ℕ) (h : p + q = n) (hr : r + s = n) (hne : p ≠ r)
    (a : X.singularCohomology R ℚ M r)
    (b : Y.singularCohomology S ℚ N s) :
    TopCat.singularHomologyCross X Y R S p q n h ≫
        (X ⊗ Y).singularKronecker ℚ n (singularCross ℚ X Y μ r s n hr a b) = 0 := by
  let A := (TopCat.toSSet.obj X).chainComplex R
  let B := (TopCat.toSSet.obj Y).chainComplex S
  let E := (TopCat.toSSet.obj (X ⊗ Y)).chainComplex (R ⊗ S)
  let c := singularCross ℚ X Y μ r s n hr a b
  have hEZ := singularEilenbergZilberCohomologyIso_hom_singularCross
    (C := ModuleCat.{0} ℚ) (R := R) (S := S) ℚ X Y μ r s n hr a b
  rw [singularEilenbergZilberCohomologyIso_hom] at hEZ
  have hK := ChainComplex.kronecker_naturality (k := ℚ) (Y := P)
    (TopCat.shuffle X Y R S) n c
  change HomologicalComplex.homologyCross A B p q n h ≫
    homologyMap (TopCat.shuffle X Y R S) n ≫ ChainComplex.kronecker ℚ E P n c = _
  rw [← hK]
  exact (congrArg (fun v => HomologicalComplex.homologyCross A B p q n h ≫
    ChainComplex.kronecker ℚ (HomologicalComplex.tensorObj A B) P n v) hEZ).trans
    (homologyCross_kronecker_cup_of_ne A B μ p q r s n h hr hne a b)

namespace Cohomology

theorem homologyCross_kronecker_cross_zero {X Y : TopCat.{0}} {p q : ℕ} (hq : 0 < q)
    (a : H X (p + q)) (b : H Y 0) :
    homologyCross X Y p q ≫ (X ⊗ Y).singularKronecker ℚ (p + q) (cross (p := p + q) (q := 0) a b) = 0 := by
  let e := coefficientIso (X ⊗ Y)
  let c := singularCross ℚ X Y (λ_ QObj).hom (p + q) 0 (p + q) rfl a b
  have hK := ChainComplex.kronecker_naturality (k := ℚ) (Y := QObj)
    e.inv (p + q) c
  have hcomp : homologyMap e.hom (p + q) ≫ homologyMap e.inv (p + q) = 𝟙 _ := by
    rw [← homologyMap_comp, e.hom_inv_id, homologyMap_id]
  change (TopCat.singularHomologyCross X Y QObj QObj p q (p + q) rfl ≫
    homologyMap e.hom (p + q)) ≫ ChainComplex.kronecker ℚ _ QObj (p + q)
      (homologyMap ((ChainComplex.linearYonedaFunctor ℚ QObj).map e.inv.op) (p + q) c) = _
  erw [hK, Category.assoc, ← Category.assoc (homologyMap e.hom (p + q)),
    hcomp, Category.id_comp]
  exact singularHomologyCross_kronecker_cross_of_ne X Y QObj QObj (λ_ QObj).hom
    p q (p + q) 0 (p + q) rfl rfl (by omega) a b

theorem cup_one_right {X : TopCat.{0}} {n : ℕ} (a : H X n) :
    cup a (one X) = a := by
  exact X.singularCup_constSingularCocycle_right ℚ
    (η := 𝟙 _) (by monoidal) (by monoidal) rfl a

theorem cross_one {X Y : TopCat.{0}} {n : ℕ} (a : H X n) :
    cross a (one Y) = pullback (CartesianMonoidalCategory.fst X Y) n a := by
  rw [cross_eq_cup, pullback_one, cup_one_right]

theorem homologyCross_kronecker_fst_zero {X Y : TopCat.{0}} {p q : ℕ} (hq : 0 < q)
    (a : H X (p + q)) :
    homologyCross X Y p q ≫ (X ⊗ Y).singularKronecker ℚ (p + q)
      (pullback (CartesianMonoidalCategory.fst X Y) (p + q) a) = 0 := by
  rw [← cross_one]
  exact homologyCross_kronecker_cross_zero hq a (one Y)

end Cohomology
end StableAdams.OddSphereHomotopyType.Rational
