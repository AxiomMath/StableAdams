module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.CofibrantReplacement
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Cell.FunctionComplexEssSurj
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.GradingFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two literal level-zero lifts for the derived rank-one comparison κ

The original augmentation of the chosen derived replacement lifts the rank-one inclusion at
`zero`, and a fibrewise homotopy over `one` joins the two transported lifts, lying over the
constant augmented value. Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open HomotopicalAlgebra MorphismProperty
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.GammaSpaceHomotopyTheory
noncomputable section
set_option autoImplicit false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

universe u

open SSet SSet.modelCategoryQuillen in
theorem level_rlp_monomorphisms {E F : Spectrum.{u}} (g : E ⟶ F)
    (hf : Spectrum.IsLevelFibration g) (hw : Spectrum.IsLevelWeakEquivalence g) (n : ℕ) :
    (monomorphisms SSet.{u}).rlp (PtSSet.toSSet.map (g.f n)) := by
  rw [rlp_monomorphisms]
  exact KanQuillen.keyFacts.trivialFibration_of_fibration _ (hf n) (hw n)

theorem exists_lift_of_rlp {L E B : SSet.{u}} (p : E ⟶ B) (hp : (monomorphisms SSet.{u}).rlp p)
    (j : L ⟶ B) : ∃ l : L ⟶ E, l ≫ p = j := by
  let i := (⊥ : L.Subcomplex).ι
  have sq : CommSq ((SSet.Subcomplex.isInitialBot (X := L)).to E) i p j :=
    ⟨(SSet.Subcomplex.isInitialBot (X := L)).hom_ext _ _⟩
  have := hp i (monomorphisms.infer_property i)
  exact ⟨sq.lift, sq.fac_right⟩

/-- The named endpoint inclusions `L → L ⊗ Δ[1]`. -/
noncomputable abbrev endIncl (L : SSet.{u}) (e : Fin 2) : L ⟶ L ⊗ Δ[1] :=
  lift (𝟙 L) (SSet.const (StableAdams.SectionedFibrationClassification.MapInv.vtx e))

theorem exists_fibrewise_homotopy {L E B : SSet.{u}} (p : E ⟶ B)
    (hp : (monomorphisms SSet.{u}).rlp p) (f₀ f₁ : L ⟶ E) (hf : f₀ ≫ p = f₁ ≫ p) :
    ∃ H : L ⊗ Δ[1] ⟶ E, endIncl L 0 ≫ H = f₀ ∧ endIncl L 1 ≫ H = f₁ ∧
      H ≫ p = fst _ _ ≫ f₀ ≫ p := by
  let i := L ◁ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).ι
  have : Mono i := StableAdams.SectionedFibrationClassification.MapInv.mono_whiskerLeft' L _
  have sq : CommSq (StableAdams.SectionedFibrationClassification.MapInv.bdDesc f₀ f₁) i p (fst _ _ ≫ f₀ ≫ p) := ⟨by
    rw [StableAdams.SectionedFibrationClassification.MapInv.bdDesc_comp, ← hf, StableAdams.SectionedFibrationClassification.MapInv.bdDesc_self]⟩
  have := hp i (monomorphisms.infer_property i)
  exact ⟨sq.lift, (StableAdams.SectionedFibrationClassification.MapInv.lift_vtx_bdDesc f₀ f₁ sq.lift sq.fac_left).1,
    (StableAdams.SectionedFibrationClassification.MapInv.lift_vtx_bdDesc f₀ f₁ sq.lift sq.fac_left).2, sq.fac_right⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open RankOneFractureZero DerivedKappa
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ψ" => GammaSpace.nablaMap (GradedHom.f (adams p E eP eS eE e₁ e₃))
set_option quotPrecheck false in
local notation "Xp" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 R₀) ψ
local notation "Rt" => StableAdams.SequentialDerivedCoequalizer.replacementFunctor.obj Xp
local notation "rt" => StableAdams.SequentialDerivedCoequalizer.augmentation.app Xp
local notation "lev" => StableAdams.SequentialDerivedCoequalizer.augmentation_level Xp
local notation "X1" => X₁ p E eP eS eE e₁ e₃
local notation "a1" => f₁ p E eP eS eE e₁ e₃
local notation "i" => incl p E eP eS eE e₁ e₃
set_option quotPrecheck false in
local notation "π₀" => PtSSet.toSSet.map (((rt).app zero).f 0)
set_option quotPrecheck false in
local notation "π₁" => PtSSet.toSSet.map (((rt).app one).f 0)
set_option quotPrecheck false in
local notation "Lt" => PtSSet.toSSet.map (((Rt).map left).f 0)
set_option quotPrecheck false in
local notation "Rr" => PtSSet.toSSet.map (((Rt).map right).f 0)
set_option quotPrecheck false in
local notation "ψ₀" => PtSSet.toSSet.map ((ψ).f 0)

theorem augmentation_zero_rlp : (monomorphisms SSet.{1}).rlp π₀ :=
  level_rlp_monomorphisms ((rt).app zero) (lev zero).1 (lev zero).2 0

theorem augmentation_one_rlp : (monomorphisms SSet.{1}).rlp π₁ :=
  level_rlp_monomorphisms ((rt).app one) (lev one).1 (lev one).2 0

/-- The actual lift of the rank-one inclusion through the original level-zero augmentation. -/
def kappaLift : X1 ⟶ PtSSet.toSSet.obj (((Rt).obj zero).E 0) :=
  Classical.choose (exists_lift_of_rlp π₀ (augmentation_zero_rlp p E eP eS eE e₁ e₃) i)

theorem kappaLift_fac : kappaLift p E eP eS eE e₁ e₃ ≫ π₀ = i :=
  Classical.choose_spec (exists_lift_of_rlp π₀ (augmentation_zero_rlp p E eP eS eE e₁ e₃) i)

local notation "κl" => kappaLift p E eP eS eE e₁ e₃

theorem augmentation_right : Rr ≫ π₁ = π₀ ≫ ψ₀ := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun m => PtSSet.toSSet.map (Spectrum.Hom.f m 0)) ((rt).naturality right)

theorem augmentation_left :
    Lt ≫ π₁ = π₀ ≫ PtSSet.toSSet.map ((𝟙 R₀ : R₀ ⟶ R₀).f 0) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun m => PtSSet.toSSet.map (Spectrum.Hom.f m 0)) ((rt).naturality left)

theorem toSSet_id_f : PtSSet.toSSet.map ((𝟙 R₀ : R₀ ⟶ R₀).f 0) = 𝟙 _ := by
  rw [show (𝟙 R₀ : R₀ ⟶ R₀).f 0 = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]

/-- Both transported lifts lie over the same augmented value `i ≫ ψ₀`. -/
theorem kappaLift_right_over : (κl ≫ Rr) ≫ π₁ = i ≫ ψ₀ := by
  rw [Category.assoc, augmentation_right, ← Category.assoc, kappaLift_fac]

theorem kappaLift_left_over : (a1 ≫ κl ≫ Lt) ≫ π₁ = i ≫ ψ₀ := by
  rw [Category.assoc, Category.assoc, augmentation_left, toSSet_id_f]
  calc
    a1 ≫ κl ≫ π₀ ≫ 𝟙 _ = a1 ≫ κl ≫ π₀ :=
      congrArg (fun f => a1 ≫ κl ≫ f) (Category.comp_id π₀)
    _ = a1 ≫ i := congrArg (a1 ≫ ·) (kappaLift_fac p E eP eS eE e₁ e₃)
    _ = i ≫ ψ₀ := incl_adams p E eP eS eE e₁ e₃

theorem kappaLift_seam : (κl ≫ Rr) ≫ π₁ = (a1 ≫ κl ≫ Lt) ≫ π₁ :=
  (kappaLift_right_over p E eP eS eE e₁ e₃).trans (kappaLift_left_over p E eP eS eE e₁ e₃).symm

/-- The fibrewise homotopy over `one` closing the non-equivariant lift. -/
def kappaHomotopy : X1 ⊗ Δ[1] ⟶ PtSSet.toSSet.obj (((Rt).obj one).E 0) :=
  Classical.choose (exists_fibrewise_homotopy π₁ (augmentation_one_rlp p E eP eS eE e₁ e₃)
    (κl ≫ Rr) (a1 ≫ κl ≫ Lt) (kappaLift_seam p E eP eS eE e₁ e₃))

local notation "Hk" => kappaHomotopy p E eP eS eE e₁ e₃

theorem kappaHomotopy_zero : endIncl X1 0 ≫ Hk = κl ≫ Rr :=
  (Classical.choose_spec (exists_fibrewise_homotopy π₁ (augmentation_one_rlp p E eP eS eE e₁ e₃)
    (κl ≫ Rr) (a1 ≫ κl ≫ Lt) (kappaLift_seam p E eP eS eE e₁ e₃))).1

theorem kappaHomotopy_one : endIncl X1 1 ≫ Hk = a1 ≫ κl ≫ Lt :=
  (Classical.choose_spec (exists_fibrewise_homotopy π₁ (augmentation_one_rlp p E eP eS eE e₁ e₃)
    (κl ≫ Rr) (a1 ≫ κl ≫ Lt) (kappaLift_seam p E eP eS eE e₁ e₃))).2.1

/-- The homotopy holds over the constant augmented value. -/
theorem kappaHomotopy_over : Hk ≫ π₁ = fst X1 Δ[1] ≫ i ≫ ψ₀ :=
  (Classical.choose_spec (exists_fibrewise_homotopy π₁ (augmentation_one_rlp p E eP eS eE e₁ e₃)
    (κl ≫ Rr) (a1 ≫ κl ≫ Lt) (kappaLift_seam p E eP eS eE e₁ e₃))).2.2.trans
      (congrArg (fst X1 Δ[1] ≫ ·) (kappaLift_right_over p E eP eS eE e₁ e₃))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
