module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.BlockHomotopy.BaseSideFunctors
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two sides of the block homotopy HU as continuous internal functors

For a pointed `d : 𝐦 → 𝐧`, a grade `I`, `s ≠ 0` with nonempty preimage, and the block `T_s`:

* `barGamResF`: the internal functor of restricted Γ map `barGamRes` (`barGamResF_sn`);
* **`rigU`** = `cmpDHFun I T_s ; retr ; barGamRes` with `rigU_end`: `mayRigNat ≫ ulift L = ulift (B_sing rigU)`;
* **`mayU`** = `fdJ ; catCast ; cmpDHFun (d_* I) (d_I T_s) ; catCast` with `mayU_end`:
  `L ≫ tgtCmp = ulift (B_sing mayU)`.

These are the endpoints of HU in `clause3HC_glDiskRigidSections_of_secCyl`.
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory
  StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.PolarDeformationRetraction
open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU.GLTop StableAdams.ArithmeticFractureSquare.FdCoord
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType
  StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison AnalyticMiddle

attribute [local irreducible] ContArrowCat.internalNerve TopCat.toSSet ContArrowFunctor.nerveMap
  StableAdams.AlgebraicPermutativeCategories.realizedData

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

private theorem comp_cast_sn {A B C D E : ContArrowCat.{0}} (Φ : ContArrowFunctor A B) (h₁ : B = C)
    (Ψ : ContArrowFunctor C D) (h₂ : D = E)
    (e : StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (StableAdams.SimplicialSpaceRealization.singBis B.internalNerve) =
      StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.diag.obj (StableAdams.SimplicialSpaceRealization.singBis C.internalNerve)) :
    (Φ.comp ((catCast h₁).comp (Ψ.comp (catCast h₂)))).singNerveMap =
      (dsing Φ ≫ eqToHom e) ≫ Ψ.singNerveMap ≫ eqToHom (congrArg ContArrowCat.singNerve h₂) := by
  subst h₁ h₂
  simp only [ContArrowFunctor.singNerveMap_comp, catCast_singNerveMap, eqToHom_refl, Category.comp_id,
    Category.id_comp]
  rfl

private theorem ulift_comp_cast {X Y Z W : SSet.{0}} {φ : X ⟶ W} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z = W}
    (e : φ = f ≫ g ≫ eqToHom h)
    (h' : SSet.uliftFunctor.{1, 0}.obj Z = SSet.uliftFunctor.{1, 0}.obj W) :
    SSet.uliftFunctor.{1, 0}.map f ≫ SSet.uliftFunctor.{1, 0}.map g ≫ eqToHom h' =
      SSet.uliftFunctor.{1, 0}.map φ := by
  subst h e
  simp

variable {m n : ℕ}

/-- The internal functor of the restricted Γ map. -/
def barGamResF (e : Fin m → Option (Fin n)) (J : Fin m → ℕ) (u : Fin n) :
    ContArrowFunctor (rigidGL m J (gPre e u)).actionCat (rigidGL n (gamI e J) {u}).actionCat :=
  actHomFunctor _ _ (Prod.map (resX (gamX e J) (Finset.subset_univ _) (gam_hP e J u)) 1)
    ((continuous_resX (gamX e J) (continuous_gamX e J) (Finset.subset_univ _) (gam_hP e J u)).prodMap
      (continuous_one_plus e J)) ((gamGrp e J).prodMap 1) ((continuous_gamGrp e J).prodMap (continuous_one_plus e J))
    (barRes_equiv (gamX e J) 1 (gamGrp e J) (gam_equiv e J) (Finset.subset_univ _) (gam_hP e J u))

theorem barGamResF_sn (e : Fin m → Option (Fin n)) (J : Fin m → ℕ) (u : Fin n) :
    (barGamResF e J u).singNerveMap = barGamRes e J u := rfl

variable (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) {s : Fin (n + 1)} (hs : s ≠ 0)

/-- **The rigid side of HU**: `cmpDHFun I T_s ; retr ; barGamRes`. -/
def rigU : ContArrowFunctor (actDR I (blockRS d s)).actionCat
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).actionCat :=
  (cmpDHFun I (blockRS d s)).comp ((retrF (rJ I) (svF (blockRS d s).carrier) (rG d hs)).comp
    (barGamResF (ptD d.toFun) (rJ I) (s.pred hs)))

theorem rigU_sn : (rigU d I hs).singNerveMap = (cmpDHFun I (blockRS d s)).singNerveMap ≫ rL d I hs :=
  (ContArrowFunctor.singNerveMap_comp _ _).trans
    (congrArg ((cmpDHFun I (blockRS d s)).singNerveMap ≫ ·) (ContArrowFunctor.singNerveMap_comp _ _))

/-- **The rigid endpoint of HU**: `mayRigNat ≫ ulift L = ulift (B_sing rigU)`. -/
theorem rigU_end : (mayRigNat I).app (blockRS d s) ≫ (rigData d I hs).ulift.L =
    SSet.uliftFunctor.{1, 0}.map (rigU d I hs).singNerveMap :=
  ((congrArg SSet.uliftFunctor.{1, 0}.map (rigU_sn d I hs)).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _)).symm

variable (hne : ∃ t, t ≠ 0 ∧ d.toFun t = s)

theorem hcatJU : (StableAdams.ArithmeticFractureSquare.ModP.Et.actJ (imgGrading (vecI I) (toPtMap d))
      (dI (vecI I) (toPtMap d) (nz (blockRS d s).carrier))).actionCat =
    (actDR (MonoidGamma.push d I) (imageRS d I (blockRS d s))).actionCat :=
  congrArg₂ (fun J U => (StableAdams.ArithmeticFractureSquare.ModP.Et.actJ J U).actionCat) (vecI_push d I) (nz_imageRS d I (blockRS d s))

include hne in
theorem hcatRU : (rigidGL n (Iv (MonoidGamma.push d I)) (Sv (imageRS d I (blockRS d s)))).actionCat =
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).actionCat :=
  congrArg₂ (fun J A => (rigidGL n J A).actionCat) (gamI_eq d I).symm (Sv_image_blockRS d I hs hne)

include hne in
/-- **The realized side of HU**: the realized May map, then the D-side comparison at the target. -/
def mayU : ContArrowFunctor (actDR I (blockRS d s)).actionCat
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) {s.pred hs}).actionCat :=
  (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)).comp ((catCast (hcatJU d I)).comp
    ((cmpDHFun (MonoidGamma.push d I) (imageRS d I (blockRS d s))).comp (catCast (hcatRU d I hs hne))))

include hne in
theorem mayU_sn : (mayU d I hs hne).singNerveMap =
    (dsing (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (blockRS d s).carrier)) ≫
      eqToHom (dobj_cast d I (blockRS d s))) ≫
      (cmpDHFun (MonoidGamma.push d I) (imageRS d I (blockRS d s))).singNerveMap ≫
        eqToHom (congrArg ContArrowCat.singNerve (hcatRU d I hs hne)) :=
  comp_cast_sn _ (hcatJU d I) _ (hcatRU d I hs hne) (dobj_cast d I (blockRS d s))

/-- **The realized endpoint of HU**: `L ≫ tgtCmp = ulift (B_sing mayU)`. -/
theorem mayU_end : (glMayData d I (blockRS d s)).L ≫ tgtCmp d I hs hne =
    SSet.uliftFunctor.{1, 0}.map (mayU d I hs hne).singNerveMap :=
  show glLiftU d I (blockRS d s) ≫ mayCmpU (MonoidGamma.push d I) (imageRS d I (blockRS d s)) ≫
      eqToHom (ulift_cast (gamI_eq d I).symm (Sv_image_blockRS d I hs hne)) = _ from
    ulift_comp_cast (mayU_sn d I hs hne) _

end StableAdams.SectionedFibrationClassification.FracQ
