module

public import StableAdams.AlgebraicTopology.FractureSquare.UniverseLift.FracturePullbackFunctor
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.LocalizedZigzagSpan
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GeneralLinear
public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.StructureMap
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.GLBasepointSection
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.SectionedFibrationClassification.RigidSubset
open StableAdams.EtaleHomotopyType.GLGamma StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ArithmeticFractureSquare.Coherent
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc
open StableAdams.SectionedSmashFibration

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.Coherent

private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev F (p : ℕ) [Fact p.Prime] : SSet.{1} ⥤ SSet.{1} := SR ⋙ pUFunctor p

private abbrev bglFiber (n : ℕ) (I : Vec n) : SSet.{0} :=
  StableAdams.AlgebraicPermutativeCategories.RankLocal.fib dimHom (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) I

private abbrev bglBottom (n : ℕ) (I : Vec n) : SSet.{0} :=
  (rigSNat.sec n I).obj (zeroRS n)

private abbrev bglLiftBottom (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) : SSet.{1} :=
  ((componentwisePLocalization p (rigULF.obj bglNatRigid)).X.sec n I).obj (zeroRS n)

private def prelocalBottomIso (n : ℕ) (I : Vec n) : bglFiber n I ≅ bglBottom n I := by
  letI := isIso_emb_glNat n I
  exact (asIso (rigSNat.emb n I (zeroRS n))).symm

private abbrev fiberAction {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (I : Vec m) : bglFiber m I ⟶ bglFiber n (MonoidGamma.push d I) :=
  StableAdams.AlgebraicPermutativeCategories.RankLocal.fibMap dimHom d I (MonoidGamma.push d I) rfl

private theorem prelocalBottomIso_natural {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)
    (I : Vec m) :
    fiberAction d I ≫ (prelocalBottomIso n (MonoidGamma.push d I)).hom =
      (prelocalBottomIso m I).hom ≫ SectionMaps.baseAct rigSNat d I := by
  letI := isIso_emb_glNat m I
  letI := isIso_emb_glNat n (MonoidGamma.push d I)
  apply (cancel_mono (rigSNat.emb n (MonoidGamma.push d I) (zeroRS n))).1
  change (fiberAction d I ≫ inv (rigSNat.emb n (MonoidGamma.push d I) (zeroRS n))) ≫
      rigSNat.emb n (MonoidGamma.push d I) (zeroRS n) =
    (inv (rigSNat.emb m I (zeroRS m)) ≫ SectionMaps.baseAct rigSNat d I) ≫
      rigSNat.emb n (MonoidGamma.push d I) (zeroRS n)
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc]
  have h : SectionMaps.baseAct rigSNat d I ≫ rigSNat.emb n (MonoidGamma.push d I) (zeroRS n) =
      rigSNat.emb m I (zeroRS m) ≫ BGLnatGraded.fiberAct d I := by
    rw [SectionMaps.baseAct, Category.assoc]
    exact rigSNat.lift_zero_emb d I
  rw [h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rfl

private theorem plBaseAct (p : ℕ) [Fact p.Prime] (A : RigSObj.{1}) {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    SectionMaps.baseAct (componentwisePLocalization p A).X d I = (F p).map (SectionMaps.baseAct A.X d I) := by
  change (F p).map ((Psi A).map (liftC d I (zeroRS m))) ≫
      (F p).map ((Psi A).map
        (rigC (MonoidGamma.push d I) (incl (SectionMaps.image_zero_le d I)))) = _
  have hf := Psi_lift A d I (zeroRS m)
  have hg := Psi_rig A (MonoidGamma.push d I) (incl (SectionMaps.image_zero_le d I))
  calc
    _ = (F p).map (A.X.lift d I (zeroRS m)) ≫
        (F p).map ((A.X.sec n (MonoidGamma.push d I)).map
          (incl (SectionMaps.image_zero_le d I))) := by rw [hf, hg]
    _ = _ := ((F p).map_comp (A.X.lift d I (zeroRS m))
      ((A.X.sec n (MonoidGamma.push d I)).map (incl (SectionMaps.image_zero_le d I)))).symm

private theorem bglLiftBottom_action (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    SectionMaps.baseAct (componentwisePLocalization p (rigULF.obj bglNatRigid)).X d I =
      (F p).map (U.map (SectionMaps.baseAct rigSNat d I)) := by
  rw [plBaseAct]
  refine congrArg (fun f : U.obj (bglBottom m I) ⟶ U.obj (bglBottom n (MonoidGamma.push d I)) =>
    (F p).map f) ?_
  exact (U.map_comp (rigSNat.lift d I (zeroRS m))
    ((rigSNat.sec n (MonoidGamma.push d I)).map (incl (SectionMaps.image_zero_le d I)))).symm

def liftedBGLNatLocalizedSection (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) :
    U.obj ((pUFunctor.{0} p).obj (bglFiber n I)) ⟶ bglLiftBottom p n I :=
  (arithmeticPLocLift p).app (bglFiber n I) ≫
    (F p).map (U.map (prelocalBottomIso n I).hom)

theorem liftedBGLNatLocalizedSection_weak (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) :
    SSetW.IsWeakEquivalence (liftedBGLNatLocalizedSection p n I) :=
  (arithmeticPLocLift_weak p _).comp (SSetW.isWeakEquivalence_of_isIso _)

theorem liftedBGLNatLocalizedSection_natural (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    U.map ((pUFunctor.{0} p).map (fiberAction d I)) ≫
      liftedBGLNatLocalizedSection p n (MonoidGamma.push d I) =
    liftedBGLNatLocalizedSection p m I ≫ SectionMaps.baseAct (componentwisePLocalization p (rigULF.obj bglNatRigid)).X d I := by
  have h : U.map ((pUFunctor.{0} p).map (fiberAction d I)) ≫
      (arithmeticPLocLift p).app (bglFiber n (MonoidGamma.push d I)) =
    (arithmeticPLocLift p).app (bglFiber m I) ≫ (F p).map (U.map (fiberAction d I)) :=
    (arithmeticPLocLift p).naturality (fiberAction d I)
  unfold liftedBGLNatLocalizedSection
  rw [← Category.assoc, h, Category.assoc, bglLiftBottom_action, Category.assoc]
  rw [← (F p).map_comp, ← (F p).map_comp, ← U.map_comp, ← U.map_comp,
    prelocalBottomIso_natural]

def liftedBLocPositiveSection (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n)
    (hI : I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    U.obj (StableAdams.AlgebraicPermutativeCategories.RankLocal.fib (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p))
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) I) ⟶ bglLiftBottom p n I :=
  U.map (StableAdams.AlgebraicPermutativeCategories.RankLocal.fibIso dimHom (pUFunctor.{0} p) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) I hI).inv ≫
    liftedBGLNatLocalizedSection p n I

theorem liftedBLocPositiveSection_weak (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n)
    (hI : I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    SSetW.IsWeakEquivalence (liftedBLocPositiveSection p n I hI) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp (liftedBGLNatLocalizedSection_weak p n I)

private abbrev bLocFiber (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) : SSet.{0} :=
  StableAdams.AlgebraicPermutativeCategories.RankLocal.fib (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p)) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) I

private abbrev bLocFiberAction (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    bLocFiber p m I ⟶ bLocFiber p n (MonoidGamma.push d I) :=
  StableAdams.AlgebraicPermutativeCategories.RankLocal.fibMap (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p)) d I
    (MonoidGamma.push d I) rfl

private abbrev bLocIso (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n)
    (hI : I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    (pUFunctor.{0} p).obj (bglFiber n I) ≅ bLocFiber p n I :=
  StableAdams.AlgebraicPermutativeCategories.RankLocal.fibIso dimHom (pUFunctor.{0} p) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) I hI

private theorem bLocIso_inv_natural (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)
    (hI : I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m))
    (hJ : MonoidGamma.push d I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    bLocFiberAction p d I ≫ (bLocIso p n _ hJ).inv =
      (bLocIso p m I hI).inv ≫ (pUFunctor.{0} p).map (fiberAction d I) := by
  have hf : (bLocIso p m I hI).hom ≫ bLocFiberAction p d I =
      (pUFunctor.{0} p).map (fiberAction d I) ≫ (bLocIso p n _ hJ).hom :=
    StableAdams.AlgebraicPermutativeCategories.RankLocal.fibIncl_natural dimHom (pUFunctor.{0} p) d I _ rfl hI hJ
  apply (cancel_epi (bLocIso p m I hI).hom).1
  rw [← Category.assoc, hf, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

theorem liftedBLocPositiveSection_natural (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m)
    (hI : I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of m))
    (hJ : MonoidGamma.push d I ≠ StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)) :
    U.map (bLocFiberAction p d I) ≫ liftedBLocPositiveSection p n (MonoidGamma.push d I) hJ =
      liftedBLocPositiveSection p m I hI ≫ SectionMaps.baseAct (componentwisePLocalization p (rigULF.obj bglNatRigid)).X d I := by
  unfold liftedBLocPositiveSection
  rw [← Category.assoc, ← U.map_comp, bLocIso_inv_natural p d I hI hJ, U.map_comp,
    Category.assoc, liftedBGLNatLocalizedSection_natural, ← Category.assoc]

end StableAdams.ArithmeticFractureSquare.Coherent
