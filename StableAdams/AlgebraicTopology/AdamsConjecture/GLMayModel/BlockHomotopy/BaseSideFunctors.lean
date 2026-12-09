module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.RigidBundleTargetComparison
public import StableAdams.AlgebraicTopology.BarConstruction.TwoSided.CGWH.ConjugationTransformation
public import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.ULiftHomotopy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rigid side of the base homotopy HB as a continuous internal functor

For a pointed `d : 𝐦 → 𝐧` and a grade `I`:

* `baseGamF`, `retrF`: the internal functors whose singular nerves are Matrix/`baseGam` and
  `rigidRetrGL` (`baseGamF_sn`, `retrF_sn`);
* **`rigG`**: `cmpDHFun I 0 ; retr ; baseGam`, with `rigG_sn` (its singular nerve is
  `mayCmpU`-component `≫ rL0`), `rigG_ob_plus`, `rigG_lab_plus` (trivial GL⁺ coordinates) and `rigG_lab_fst`
  (the `GL^J` labels are `gamGrp ∘ labD`).
-/

open CategoryTheory MonoidalCategory Simplicial StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
  StableAdams.ConnectiveComplexKTheory.GammaBar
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

/-- The internal functor of the base Γ map. -/
def baseGamF (e : Fin m → Option (Fin n)) (J : Fin m → ℕ) :
    ContArrowFunctor (rigidGL m J ∅).actionCat (rigidGL n (gamI e J) ∅).actionCat :=
  actHomFunctor _ _ (Prod.map (fun _ => bpt n (gamI e J) ∅) 1) (continuous_const.prodMap (continuous_one_plus e J))
    ((gamGrp e J).prodMap 1) ((continuous_gamGrp e J).prodMap (continuous_one_plus e J)) (baseGam_equiv e J)

theorem baseGamF_sn (e : Fin m → Option (Fin n)) (J : Fin m → ℕ) : (baseGamF e J).singNerveMap = baseGam e J := rfl

/-- The internal functor of the rigid retraction. -/
def retrF (J : Fin m → ℕ) (S R : Finset (Fin m)) :
    ContArrowFunctor (rigidGL m J S).actionCat (rigidGL m J R).actionCat :=
  actHomFunctor _ _ (Prod.map (rigidRetrX S R) id) ((continuous_rigidRetrX S R).prodMap continuous_id)
    (MonoidHom.id _) continuous_id (rigidRetrGL_equiv S R)

theorem retrF_sn (J : Fin m → ℕ) (S R : Finset (Fin m)) : (retrF J S R).singNerveMap = rigidRetrGL (I := J) S R := rfl

variable (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)

/-- **The rigid side of HB**: `cmpDHFun I 0 ; retr ; baseGam`. -/
def rigG : ContArrowFunctor (actDR I (zeroRS m)).actionCat (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat :=
  (cmpDHFun I (zeroRS m)).comp ((retrF (rJ I) (svF (zeroRS m).carrier) ∅).comp (baseGamF (ptD d.toFun) (rJ I)))

theorem rigG_sn : (rigG d I).singNerveMap = (cmpDHFun I (zeroRS m)).singNerveMap ≫ rL0 d I := by
  exact (ContArrowFunctor.singNerveMap_comp _ _).trans
    (congrArg ((cmpDHFun I (zeroRS m)).singNerveMap ≫ ·) (ContArrowFunctor.singNerveMap_comp _ _))

theorem rigG_ob_plus (c : (actDR I (zeroRS m)).actionCat.Ob) : (show _ × _ from (rigG d I).obMap c).2 = 1 := rfl

theorem rigG_lab_plus (f : (actDR I (zeroRS m)).actionCat.Mor) : (lab _ ((rigG d I).morMap f)).2 = 1 := rfl

theorem rigG_lab_fst (f : (actDR I (zeroRS m)).actionCat.Mor) :
    (lab _ ((rigG d I).morMap f)).1 = gamGrp (ptD d.toFun) (rJ I) (lab _ ((cmpDHFun I (zeroRS m)).morMap f)).1 := rfl

theorem hcatJ : (StableAdams.ArithmeticFractureSquare.ModP.Et.actJ (imgGrading (vecI I) (toPtMap d))
      (dI (vecI I) (toPtMap d) (nz (zeroRS m).carrier))).actionCat =
    (actDR (MonoidGamma.push d I) (imageRS d I (zeroRS m))).actionCat :=
  congrArg₂ (fun J U => (StableAdams.ArithmeticFractureSquare.ModP.Et.actJ J U).actionCat) (vecI_push d I) (nz_imageRS d I (zeroRS m))

theorem hcatR : (rigidGL n (Iv (MonoidGamma.push d I)) (Sv (imageRS d I (zeroRS m)))).actionCat =
    (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat :=
  congrArg₂ (fun J A => (rigidGL n J A).actionCat) (gamI_eq d I).symm (Sv_image_zero d I)

/-- **The realized side of HB**: the realized May map `fdJ`, then the D-side comparison at the target. -/
def mayG : ContArrowFunctor (actDR I (zeroRS m)).actionCat (rigidGL n (gamI (ptD d.toFun) (rJ I)) ∅).actionCat :=
  (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (zeroRS m).carrier)).comp ((catCast (hcatJ d I)).comp
    ((cmpDHFun (MonoidGamma.push d I) (imageRS d I (zeroRS m))).comp (catCast (hcatR d I))))

theorem mayG_sn : (mayG d I).singNerveMap =
    (dsing (StableAdams.ArithmeticFractureSquare.ModP.Et.fdJ (vecI I) (toPtMap d) (nz (zeroRS m).carrier)) ≫ eqToHom (dobj_cast d I (zeroRS m))) ≫
      (cmpDHFun (MonoidGamma.push d I) (imageRS d I (zeroRS m))).singNerveMap ≫
        eqToHom (congrArg ContArrowCat.singNerve (hcatR d I)) :=
  comp_cast_sn _ (hcatJ d I) _ (hcatR d I) (dobj_cast d I (zeroRS m))

variable {s : Fin (n + 1)} (hs : s ≠ 0)

/-- **The realized endpoint of HB**: `L0 ≫ baseCmp = ulift (B_sing mayG)`. -/
theorem mayG_end : (glMayData d I (blockRS d s)).L0 ≫ baseCmp d I hs = SSet.uliftFunctor.{1, 0}.map (mayG d I).singNerveMap :=
  show glLiftU d I (zeroRS m) ≫ mayCmpU (MonoidGamma.push d I) (imageRS d I (zeroRS m)) ≫
      eqToHom (ulift_cast (gamI_eq d I).symm (Sv_image_zero d I)) = _ from
    ulift_comp_cast (mayG_sn d I) _

/-- **The rigid endpoint of HB**: `mayRigNat ≫ ulift L0 = ulift (B_sing rigG)`. -/
theorem rigG_end : (mayRigNat I).app (zeroRS m) ≫ (rigData d I hs).ulift.L0 =
    SSet.uliftFunctor.{1, 0}.map (rigG d I).singNerveMap :=
  ((congrArg SSet.uliftFunctor.{1, 0}.map (rigG_sn d I)).trans (SSet.uliftFunctor.{1, 0}.map_comp _ _)).symm

/-- **HB from a continuous natural transformation `mayG ⇒ rigG`**. -/
def HBof (τ : ContArrowFunctor.ContNatTrans (mayG d I) (rigG d I)) :
    (glMayF I).obj (zeroRS m) ⊗ Δ[1] ⟶ (rigData d I hs).ulift.B' :=
  uliftHtpy τ.singHomotopy

theorem HBof_ι₀ (τ : ContArrowFunctor.ContNatTrans (mayG d I) (rigG d I)) :
    SSet.ι₀ ≫ HBof d I hs τ = (glMayData d I (blockRS d s)).L0 ≫ baseCmp d I hs :=
  (uliftHtpy_ι₀ τ.singHomotopy).trans (mayG_end d I hs).symm

theorem HBof_ι₁ (τ : ContArrowFunctor.ContNatTrans (mayG d I) (rigG d I)) :
    SSet.ι₁ ≫ HBof d I hs τ = (mayRigNat I).app (zeroRS m) ≫ (rigData d I hs).ulift.L0 :=
  (uliftHtpy_ι₁ τ.singHomotopy).trans (rigG_end d I hs).symm

end StableAdams.SectionedFibrationClassification.FracQ
