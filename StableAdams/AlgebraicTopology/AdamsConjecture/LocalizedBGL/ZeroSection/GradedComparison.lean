module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.FiberComparison
public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZeroGradeSubsingleton
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.GradedGammaSpace
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare.ModP.Et
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

private abbrev source (p : ℕ) [Fact p.Prime] : GradedGamma.{1} := liftedBLocGraded p

private abbrev target (p : ℕ) [Fact p.Prime] : GradedGamma.{1} :=
  (componentwisePLocalization p (rigULF.obj bglNatRigid)).X.zeroGraded

section FiberDesc

variable {G H : GradedGamma.{1}} (φ : ∀ n I, G.fiber n I ⟶ H.fiber n I)

private def fiberDescVal (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) : (H.E.obj.obj (FinPt.of n)).obj K :=
  ((φ n (G.grade n K x)).app K ⟨x, rfl⟩).1

private theorem fiberDescVal_grade (n : ℕ) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    H.grade n K (fiberDescVal φ n K x) = G.grade n K x :=
  ((φ n _).app K ⟨x, rfl⟩).2

private theorem fiberDescVal_apply (n : ℕ) (I : Vec n) (K : SimplexCategoryᵒᵖ)
    (x : (G.fiber n I).obj K) : fiberDescVal φ n K x.1 = ((φ n I).app K x).1 := by
  rcases x with ⟨x, rfl⟩
  rfl

private def fiberDescAt (n : ℕ) (h0 : LSub (H.fiber n (zv (FinPt.of n)))) :
    G.E.obj.obj (FinPt.of n) ⟶ H.E.obj.obj (FinPt.of n) where
  app K := ⟨fiberDescVal φ n K, by
    let gPt := ((G.E.obj.obj (FinPt.of n)).obj K).point
    let hPt := ((H.E.obj.obj (FinPt.of n)).obj K).point
    have hg : G.grade n K gPt = zv (FinPt.of n) := grade_point G n K
    have hh : H.grade n K hPt = zv (FinPt.of n) := grade_point H n K
    exact congrArg Subtype.val ((h0 K).elim
      (⟨fiberDescVal φ n K gPt, (fiberDescVal_grade φ n K gPt).trans hg⟩ :
        (H.fiber n (zv (FinPt.of n))).obj K)
      ⟨hPt, hh⟩)⟩
  naturality K L θ := Pointed.Hom.ext (funext fun x => by
    let I := G.grade n K x
    let s : (G.fiber n I).obj K := ⟨x, rfl⟩
    let t := (G.fiber n I).map θ s
    change fiberDescVal φ n L t.1 =
      ((H.E.obj.obj (FinPt.of n)).map θ).toFun (fiberDescVal φ n K s.1)
    rw [fiberDescVal_apply φ n I L t, fiberDescVal_apply φ n I K s]
    exact congrArg Subtype.val (NatTrans.naturality_apply (φ n I) θ s))

private def fiberDesc (h0 : ∀ n, LSub (H.fiber n (zv (FinPt.of n))))
    (hAct : ∀ {m n} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m),
      G.fiberAct d I ≫ φ n (MonoidGamma.push d I) = φ m I ≫ H.fiberAct d I) :
    GradedHom G H where
  f := ObjectProperty.homMk {
    app Y := fiberDescAt φ Y.n (h0 Y.n)
    naturality {Y Z} d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => by
      let I := G.grade Y.n K x
      let s : (G.fiber Y.n I).obj K := ⟨x, rfl⟩
      let t := (G.fiberAct d I).app K s
      change fiberDescVal φ Z.n K t.1 = H.E.act d K (fiberDescVal φ Y.n K s.1)
      rw [fiberDescVal_apply φ Z.n (MonoidGamma.push d I) K t,
        fiberDescVal_apply φ Y.n I K s]
      exact congrArg Subtype.val (RigS.appEq (hAct d I) K s))) }
  grade_f n K x := fiberDescVal_grade φ n K x

private theorem fiberDesc_fiberMap
    (h0 : ∀ n, LSub (H.fiber n (zv (FinPt.of n))))
    (hAct : ∀ {m n} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m),
      G.fiberAct d I ≫ φ n (MonoidGamma.push d I) = φ m I ≫ H.fiberAct d I)
    (n : ℕ) (I : Vec n) : (fiberDesc φ h0 hAct).fiberMap n I = φ n I :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x =>
    Subtype.ext (fiberDescVal_apply φ n I K x))

end FiberDesc

def liftedBLocToZero (p : ℕ) [Fact p.Prime] : GradedHom (source p) (target p) :=
  fiberDesc (liftedBLocFiberComparison p) (localizedBGLNatZeroGradeFiber_lsub p)
    (liftedBLocFiberComparison_natural p)

theorem liftedBLocToZero_fiberMap (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) :
    (liftedBLocToZero p).fiberMap n I = liftedBLocFiberComparison p n I :=
  fiberDesc_fiberMap _ _ _ n I

theorem liftedBLocToZero_levelWeak (p : ℕ) [Fact p.Prime] :
    GammaSpace.IsLevelWeakEquivalence (liftedBLocToZero p).f.hom := by
  apply StableAdams.ConnectiveComplexKTheory.MayGamma.GradedHom.level_weak
  intro n I
  rw [liftedBLocToZero_fiberMap]
  exact liftedBLocFiberComparison_weak p n I

end StableAdams.ArithmeticFractureSquare.Coherent
