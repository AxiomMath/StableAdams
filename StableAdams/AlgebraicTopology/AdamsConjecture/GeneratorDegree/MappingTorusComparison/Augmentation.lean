module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.MappingTorusComparison.Seams
public import StableAdams.AlgebraicTopology.AdamsConjecture.GeneratorDegree.RankOneTorus.Loop
public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.DerivedCoequalizer
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# κ̃ through the torus `desc`, and its three-piece augmentation equality

The interval leg of κ̃ runs the literal replaced interval leg on `[0, 1/2]` and the fibrewise
homotopy in the base on `[1/2, 1]`, with the doubling clock of the archived `Path.trans`. Under
the original augmentation `Ã`, κ̃ equals the archived `compare` after the seam-preserving
reparametrization `reparam`, at the unchanged target `parallelCylinder (𝟙 R₀) ψ`.
Source only; not elaborated. Provenance: fracture-adams κ r956.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
open WalkingParallelPair WalkingParallelPairHom
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SequentialMappingCone.SequentialCone
open scoped unitInterval
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

/-- First half of the clock: `t ↦ 2t`, clamped. -/
def double : C(I, I) :=
  ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t),
    continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)⟩

/-- Second half of the clock: `t ↦ 2t - 1`, clamped. -/
def secondHalf : C(I, I) :=
  ⟨fun t => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * t - 1),
    continuous_projIcc.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)⟩

theorem double_of_half_le {t : I} (h : 1 / 2 ≤ (t : ℝ)) : double t = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 (2 * (t : ℝ))) = 1
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem double_zero : double 0 = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 (2 * 0)) = 0
  rw [mul_zero, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1), max_self]

theorem secondHalf_of_le_half {t : I} (h : (t : ℝ) ≤ 1 / 2) : secondHalf t = 0 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 (2 * (t : ℝ) - 1)) = 0
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

theorem secondHalf_one : secondHalf 1 = 1 := by
  apply Subtype.ext
  change max (0 : ℝ) (min 1 (2 * 1 - 1)) = 1
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, min_self, max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)]

theorem endParam_zero : endParam 0 = 0 := rfl

theorem endParam_one : endParam 1 = 1 := rfl

/-- Two legs agreeing at `1/2`, glued on the doubling clock. -/
def clockGlue {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y] (A B : C(I × K, Y))
    (h : ∀ z, A (1, z) = B (0, z)) : C(I × K, Y) :=
  ⟨fun w => if (w.1 : ℝ) ≤ 1 / 2 then A (double w.1, w.2) else B (secondHalf w.1, w.2), by
    refine Continuous.if_le
      (A.continuous.comp ((double.continuous.comp continuous_fst).prodMk continuous_snd))
      (B.continuous.comp ((secondHalf.continuous.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    rintro ⟨t, z⟩ ht
    change (t : ℝ) = 1 / 2 at ht
    dsimp only
    rw [double_of_half_le ht.ge, secondHalf_of_le_half ht.le]
    exact h z⟩

theorem clockGlue_of_le {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (A B : C(I × K, Y)) (h) {t : I} (ht : (t : ℝ) ≤ 1 / 2) (z : K) :
    clockGlue A B h (t, z) = A (double t, z) := ite_eq_left ht

theorem clockGlue_of_not_le {K Y : Type*} [TopologicalSpace K] [TopologicalSpace Y]
    (A B : C(I × K, Y)) (h) {t : I} (ht : ¬ (t : ℝ) ≤ 1 / 2) (z : K) :
    clockGlue A B h (t, z) = B (secondHalf t, z) := ite_eq_right ht

section Torus

open ClosedMappingTorus

variable {X : Type*} [TopologicalSpace X] (a : C(X, X))

/-- The seam-preserving reparametrization of the torus by the first-half clock. -/
def reparam : C(Torus a, Torus a) :=
  desc a (vertex a) ((cylinder a).comp (double.prodMap (ContinuousMap.id X)))
    (fun x => by
      change cylinder a (double 0, x) = vertex a x
      rw [double_zero, cylinder_zero])
    (fun x => by
      change cylinder a (double 1, x) = vertex a (a x)
      rw [double_of_half_le (t := 1) (by norm_num), cylinder_one])

end Torus

theorem realLeg_comp {L Y Y' : SSet.{1}} (G : L ⊗ Δ[1] ⟶ Y) (g : Y ⟶ Y') (w : I × SSet.toTop.obj L) :
    SSet.toTop.map g (realLeg G w) = realLeg (G ≫ g) w := by
  change SSet.toTop.map g (SSet.toTop.map G _) = SSet.toTop.map (G ≫ g) _
  rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

theorem toTop_comp_apply {X Y Z : SSet.{1}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : SSet.toTop.obj X) :
    SSet.toTop.map (f ≫ g) x = SSet.toTop.map g (SSet.toTop.map f x) := by
  rw [CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.DerivedKappa

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
open AlgebraicGeometry
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop
open StableAdams.SegalSphereSpectrum
open RankOneFractureZero DerivedKappa ClosedMappingTorus

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ e₃ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

local notation "B₀" => GradedGamma.E (RankOneFractureZero.base p E eP eS eE e₁ e₃)
local notation "R₀" => GammaSpace.nabla B₀
local notation "ψ" => GammaSpace.nablaMap (GradedHom.f (adams p E eP eS eE e₁ e₃))
local notation "Xp" => parallelPair (C := StableAdams.SequentialDerivedCoequalizer.Stable.{1}) (𝟙 R₀) ψ
local notation "Rt" => StableAdams.SequentialDerivedCoequalizer.replacementFunctor.obj Xp
local notation "rt" => StableAdams.SequentialDerivedCoequalizer.augmentation.app Xp
local notation "At" => StableAdams.SequentialDerivedCoequalizer.augmentedCylinder.app Xp
local notation "X1" => X₁ p E eP eS eE e₁ e₃
local notation "a1" => f₁ p E eP eS eE e₁ e₃
local notation "a₀" => realizedEnd (f₁ p E eP eS eE e₁ e₃)
local notation "i" => incl p E eP eS eE e₁ e₃
local notation "κl" => kappaLift p E eP eS eE e₁ e₃
local notation "Hk" => kappaHomotopy p E eP eS eE e₁ e₃
local notation "π₀" => PtSSet.toSSet.map (((rt).app zero).f 0)
local notation "π₁" => PtSSet.toSSet.map (((rt).app one).f 0)
local notation "ψ₀" => PtSSet.toSSet.map ((ψ).f 0)
local notation "Lt" => PtSSet.toSSet.map (((Rt).map left).f 0)
local notation "bt" => PtSSet.toSSet.map
  ((StableAdams.FreeSequentialSpectra.base ((Rt).map left) ((Rt).map right)).f 0)
local notation "ht" => PtSSet.toSSet.map
  ((StableAdams.FreeSequentialSpectra.homotopy ((Rt).map left) ((Rt).map right)).f 0)
local notation "b₀" => PtSSet.toSSet.map ((StableAdams.FreeSequentialSpectra.base (𝟙 R₀) ψ).f 0)
local notation "h₀" => PtSSet.toSSet.map ((StableAdams.FreeSequentialSpectra.homotopy (𝟙 R₀) ψ).f 0)
local notation "A₀" => PtSSet.toSSet.map ((At).f 0)
local notation "GA" => kappaIntervalLeg p E eP eS eE e₁ e₃
local notation "GB" => kappaVerticalLeg p E eP eS eE e₁ e₃

/-- The interval leg of κ̃, glued on the doubling clock from the sealed seams. -/
def kappaCylinder := clockGlue (realLeg GA) (realLeg GB) fun z => by
  rw [← endParam_one, ← endParam_zero]
  exact realSeam_half p E eP eS eE e₁ e₃ z

/-- The based comparison κ̃ into level zero of the replaced cylinder. -/
def kappaTilde := desc a₀ (kappaVertex p E eP eS eE e₁ e₃) (kappaCylinder p E eP eS eE e₁ e₃)
  (fun z => by
    rw [kappaCylinder, clockGlue_of_le (t := 0) _ _ _ (by norm_num), double_zero, ← endParam_zero]
    exact realSeam_zero p E eP eS eE e₁ e₃ z)
  (fun z => by
    rw [kappaCylinder, clockGlue_of_not_le (t := 1) _ _ _ (by norm_num), secondHalf_one, ← endParam_one]
    exact realSeam_one p E eP eS eE e₁ e₃ z)

/-! ### The three map equations under the original augmentation -/

theorem augmented_base : bt ≫ A₀ = π₁ ≫ b₀ := by
  refine (CategoryTheory.Functor.map_comp PtSSet.toSSet _ _).symm.trans ?_
  refine Eq.trans ?_ (CategoryTheory.Functor.map_comp PtSSet.toSSet _ _)
  exact congrArg (fun m => PtSSet.toSSet.map (Spectrum.Hom.f m 0))
    (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_structure Xp)

theorem augmented_homotopy :
    ht ≫ A₀ = PtSSet.toSSet.map ((Spectrum.tensorMapLeft ((rt).app zero) Δ[1]).f 0) ≫ h₀ := by
  refine (CategoryTheory.Functor.map_comp PtSSet.toSSet _ _).symm.trans ?_
  refine Eq.trans ?_ (CategoryTheory.Functor.map_comp PtSSet.toSSet _ _)
  exact congrArg (fun m => PtSSet.toSSet.map (Spectrum.Hom.f m 0))
    (StableAdams.SequentialDerivedCoequalizer.augmentedCylinder_interval Xp)

theorem left_over : Lt ≫ π₁ = π₀ :=
  (augmentation_left p E eP eS eE e₁ e₃).trans
    ((congrArg (π₀ ≫ ·) (toSSet_id_f p E eP eS eE e₁ e₃)).trans (Category.comp_id _))

/-- Vertex piece. -/
theorem vertex_augmented : (κl ≫ Lt ≫ bt) ≫ A₀ = i ≫ b₀ := by
  have step1 : (κl ≫ Lt ≫ bt) ≫ A₀ = κl ≫ Lt ≫ (bt ≫ A₀) := by simp only [Category.assoc]
  have step2 : κl ≫ Lt ≫ (bt ≫ A₀) = κl ≫ Lt ≫ (π₁ ≫ b₀) :=
        congrArg (fun m => κl ≫ Lt ≫ m) (augmented_base p E eP eS eE e₁ e₃)
  have step3 : κl ≫ Lt ≫ (π₁ ≫ b₀) = κl ≫ (Lt ≫ π₁) ≫ b₀ := congrArg (κl ≫ ·) (Category.assoc _ _ _).symm
  have step4 : κl ≫ (Lt ≫ π₁) ≫ b₀ = κl ≫ π₀ ≫ b₀ := congrArg (fun m => κl ≫ m ≫ b₀) (left_over p E eP eS eE e₁ e₃)
  have step5 : κl ≫ π₀ ≫ b₀ = i ≫ b₀ := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ b₀) (kappaLift_fac p E eP eS eE e₁ e₃))
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5))))

/-- First-half piece. -/
theorem intervalLeg_augmented :
    GA ≫ A₀ = (i ▷ Δ[1]) ≫ levelSmash R₀ ≫ h₀ := by
  have step1 : GA ≫ A₀ = (κl ▷ Δ[1]) ≫ levelSmash ((Rt).obj zero) ≫ (ht ≫ A₀) :=
        (Category.assoc _ _ _).trans (congrArg ((κl ▷ Δ[1]) ≫ ·) (Category.assoc _ _ _))
  have step2 : (κl ▷ Δ[1]) ≫ levelSmash ((Rt).obj zero) ≫ (ht ≫ A₀) = (κl ▷ Δ[1]) ≫ levelSmash ((Rt).obj zero) ≫
          (PtSSet.toSSet.map ((Spectrum.tensorMapLeft ((rt).app zero) Δ[1]).f 0) ≫ h₀) :=
        congrArg (fun m => (κl ▷ Δ[1]) ≫ levelSmash ((Rt).obj zero) ≫ m)
          (augmented_homotopy p E eP eS eE e₁ e₃)
  have step3 : (κl ▷ Δ[1]) ≫ levelSmash ((Rt).obj zero) ≫
          (PtSSet.toSSet.map ((Spectrum.tensorMapLeft ((rt).app zero) Δ[1]).f 0) ≫ h₀) = (κl ▷ Δ[1]) ≫ (levelSmash ((Rt).obj zero) ≫
          PtSSet.toSSet.map ((Spectrum.tensorMapLeft ((rt).app zero) Δ[1]).f 0)) ≫ h₀ :=
        congrArg ((κl ▷ Δ[1]) ≫ ·) (Category.assoc _ _ _).symm
  have step4 : (κl ▷ Δ[1]) ≫ (levelSmash ((Rt).obj zero) ≫
          PtSSet.toSSet.map ((Spectrum.tensorMapLeft ((rt).app zero) Δ[1]).f 0)) ≫ h₀ = (κl ▷ Δ[1]) ≫ ((π₀ ▷ Δ[1]) ≫ levelSmash R₀) ≫ h₀ :=
        congrArg (fun m => (κl ▷ Δ[1]) ≫ m ≫ h₀) (levelSmash_natural ((rt).app zero))
  have step5 : (κl ▷ Δ[1]) ≫ ((π₀ ▷ Δ[1]) ≫ levelSmash R₀) ≫ h₀ = ((κl ≫ π₀) ▷ Δ[1]) ≫ levelSmash R₀ ≫ h₀ :=
        ((congrArg ((κl ▷ Δ[1]) ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ levelSmash R₀ ≫ h₀) (comp_whiskerRight _ _ _).symm)
  have step6 : ((κl ≫ π₀) ▷ Δ[1]) ≫ levelSmash R₀ ≫ h₀ = (i ▷ Δ[1]) ≫ levelSmash R₀ ≫ h₀ :=
        congrArg (fun m => (m ▷ Δ[1]) ≫ levelSmash R₀ ≫ h₀) (kappaLift_fac p E eP eS eE e₁ e₃)
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans (step6)))))

/-- Second-half piece. -/
theorem verticalLeg_augmented :
    GB ≫ A₀ = fst X1 Δ[1] ≫ i ≫ ψ₀ ≫ b₀ := by
  have step1 : GB ≫ A₀ = Hk ≫ (bt ≫ A₀) := Category.assoc _ _ _
  have step2 : Hk ≫ (bt ≫ A₀) = Hk ≫ (π₁ ≫ b₀) := congrArg (Hk ≫ ·) (augmented_base p E eP eS eE e₁ e₃)
  have step3 : Hk ≫ (π₁ ≫ b₀) = (Hk ≫ π₁) ≫ b₀ := (Category.assoc _ _ _).symm
  have step4 : (Hk ≫ π₁) ≫ b₀ = (fst X1 Δ[1] ≫ i ≫ ψ₀) ≫ b₀ :=
        congrArg (· ≫ b₀) (kappaHomotopy_over p E eP eS eE e₁ e₃)
  have step5 : (fst X1 Δ[1] ≫ i ≫ ψ₀) ≫ b₀ = fst X1 Δ[1] ≫ i ≫ ψ₀ ≫ b₀ := by simp only [Category.assoc]
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5))))

/-! ### The three-piece equality at the unchanged target -/

theorem kappaTilde_augmented :
    (Spectrum.realMap At 0).f.comp (kappaTilde p E eP eS eE e₁ e₃) =
      (compare p E eP eS eE e₁ e₃).comp (reparam a₀) := by
  apply ContinuousMap.ext
  intro w
  induction w using Quot.ind with
  | mk w =>
    rcases w with z | ⟨t, z⟩
    · change SSet.toTop.map A₀ (SSet.toTop.map (κl ≫ Lt ≫ bt) z) =
        SSet.toTop.map b₀ (SSet.toTop.map i z)
      exact (toTop_comp_apply _ _ z).symm.trans
        ((congrArg (fun m => SSet.toTop.map m z) (vertex_augmented p E eP eS eE e₁ e₃)).trans
          (toTop_comp_apply _ _ z))
    · change SSet.toTop.map A₀ (kappaCylinder p E eP eS eE e₁ e₃ (t, z)) =
        compare p E eP eS eE e₁ e₃ (cylinder a₀ (double t, z))
      by_cases firstHalf : (t : ℝ) ≤ 1 / 2
      · rw [kappaCylinder, clockGlue_of_le _ _ _ firstHalf]
        refine (realLeg_comp GA A₀ (double t, z)).trans
          ((congrArg (fun G => realLeg G (double t, z)) (intervalLeg_augmented p E eP eS eE e₁ e₃)).trans
            ((realLeg_whisker i (levelSmash R₀ ≫ h₀) (double t, z)).trans ?_))
        rfl
      · rw [kappaCylinder, clockGlue_of_not_le _ _ _ firstHalf, double_of_half_le (le_of_lt (not_le.1 firstHalf)),
          cylinder_one]
        refine (realLeg_comp GB A₀ (secondHalf t, z)).trans
          ((congrArg (fun G => realLeg G (secondHalf t, z)) (verticalLeg_augmented p E eP eS eE e₁ e₃)).trans
            ((realLeg_fst (i ≫ ψ₀ ≫ b₀) (secondHalf t, z)).trans ?_))
        change SSet.toTop.map (i ≫ ψ₀ ≫ b₀) z =
          SSet.toTop.map b₀ (SSet.toTop.map i (SSet.toTop.map a1 z))
        have hc : i ≫ ψ₀ ≫ b₀ = a1 ≫ i ≫ b₀ :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ b₀) (incl_adams p E eP eS eE e₁ e₃).symm).trans (Category.assoc _ _ _))
        rw [hc, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply]

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.RankOneFractureMappingTorus
