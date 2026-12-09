module

public import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.PositiveGradeSection
import all StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
import Batteries.Tactic.OpenPrivate
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankZeroFiber
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.GradedGammaSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZeroGradeSubsingleton
import Std.Internal.Order.Automation

@[expose] public section

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ConnectiveComplexKTheory.KGeom
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.RigidReedyU
open StableAdams.ArithmeticFractureSquare.RigidReedyU.PLoc StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS
open StableAdams.SectionedSmashFibration
open private zeroSectionToFiber from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan
open private isIso_zeroSectionToFiber from StableAdams.AlgebraicTopology.AdamsConjecture.LocalizedBGL.ZeroSection.ZigzagSpan

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace StableAdams.ArithmeticFractureSquare.Coherent

private abbrev U := SSet.uliftFunctor.{1, 0}

private abbrev zeroVec (n : ℕ) : Vec n :=
  StableAdams.AlgebraicPermutativeCategories.RankLocal.zv (M := ℕ) (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n)

private abbrev BLocBase (p : ℕ) [Fact p.Prime] : GradedGamma.{0} :=
  ofOverNat (Over.mk (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p)))

abbrev liftedBLocGraded (p : ℕ) [Fact p.Prime] : GradedGamma.{1} :=
  ggUL (BLocBase p)

private abbrev target (p : ℕ) [Fact p.Prime] :=
  (componentwisePLocalization p (rigULF.obj bglNatRigid)).X

private def blocZeroFiberMap (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (liftedBLocGraded p).fiber n (zeroVec n) ⟶ (target p).zeroGraded.fiber n (zeroVec n) :=
  SSet.stdSimplex.isTerminalObj₀.from _ ≫ ptMap (target p).zeroGraded n

def liftedBLocFiberComparison (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) :
    (liftedBLocGraded p).fiber n I ⟶ (target p).zeroGraded.fiber n I :=
  if h : I = zeroVec n then
    eqToHom (congrArg ((liftedBLocGraded p).fiber n) h) ≫ blocZeroFiberMap p n ≫
      eqToHom (congrArg ((target p).zeroGraded.fiber n) h.symm)
  else
    (fibUL (BLocBase p) n I).inv ≫ liftedBLocPositiveSection p n I h ≫
      zeroSectionToFiber (target p) n I

private theorem blocZeroFiberMap_isIso (p : ℕ) [Fact p.Prime] (n : ℕ) :
    IsIso (blocZeroFiberMap p n) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro K
  have h0 : Subsingleton (((BLocBase p).fiber n (zeroVec n)).obj K) :=
    (StableAdams.AlgebraicPermutativeCategories.RankLocal.fib_locRank_zero_unique (L := pUFunctor.{0} p) dimHom
      (StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) K).1
  letI : Subsingleton (((liftedBLocGraded p).fiber n (zeroVec n)).obj K) :=
    ⟨fun x y => Subtype.ext (ULift.ext
      (congrArg Subtype.val (h0.elim
        (⟨x.1.down, x.2⟩ : ((BLocBase p).fiber n (zeroVec n)).obj K)
        ⟨y.1.down, y.2⟩)))⟩
  letI : Subsingleton (((target p).zeroGraded.fiber n (zeroVec n)).obj K) :=
    localizedBGLNatZeroGradeFiber_lsub p n K
  refine (isIso_iff_bijective _).2 ⟨fun x y _ => Subsingleton.elim x y, ?_⟩
  intro z
  exact ⟨⟨⟨none⟩, rfl⟩, Subsingleton.elim _ z⟩

theorem liftedBLocFiberComparison_weak (p : ℕ) [Fact p.Prime] (n : ℕ) (I : Vec n) :
    SSetW.IsWeakEquivalence (liftedBLocFiberComparison p n I) := by
  by_cases hI : I = zeroVec n
  · subst I
    have := blocZeroFiberMap_isIso p n
    simpa [liftedBLocFiberComparison] using
      SSetW.isWeakEquivalence_of_isIso (blocZeroFiberMap p n)
  · letI := isIso_zeroSectionToFiber (target p) n I
    rw [liftedBLocFiberComparison, dite_eq_right hI]
    exact (SSetW.isWeakEquivalence_of_isIso (fibUL (BLocBase p) n I).inv).comp
      ((liftedBLocPositiveSection_weak p n I hI).comp
        (SSetW.isWeakEquivalence_of_isIso (zeroSectionToFiber (target p) n I)))

private theorem blocBase_fiberAct {m n : ℕ} (p : ℕ) [Fact p.Prime]
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    (BLocBase p).fiberAct d I =
      StableAdams.AlgebraicPermutativeCategories.RankLocal.fibMap (StableAdams.AlgebraicPermutativeCategories.RankLocal.bRank (pUFunctor.{0} p)) d I
        (MonoidGamma.push d I) rfl := rfl

private theorem bottom_zeroFiber_act {G : GradedGamma.{1}} (X : RigS G)
    {m n : ℕ} (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    SectionMaps.baseAct X d I ≫ zeroSectionToFiber X n (MonoidGamma.push d I) =
      zeroSectionToFiber X m I ≫ X.zeroGraded.fiberAct d I :=
  NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => by
    apply Subtype.ext
    apply Subtype.ext
    have e : SectionMaps.baseAct X d I ≫ X.emb n (MonoidGamma.push d I) (zeroRS n) =
        X.emb m I (zeroRS m) ≫ G.fiberAct d I := by
      rw [SectionMaps.baseAct, Category.assoc]
      exact X.lift_zero_emb d I
    change ((SectionMaps.baseAct X d I ≫ X.emb n (MonoidGamma.push d I) (zeroRS n)).app K x).1 =
      ((X.emb m I (zeroRS m) ≫ G.fiberAct d I).app K x).1
    exact congrArg Subtype.val (RigS.appEq e K x))

theorem liftedBLocFiberComparison_natural (p : ℕ) [Fact p.Prime] {m n : ℕ}
    (d : StableAdams.GammaSpaceHomotopyTheory.FinPt.of m ⟶ StableAdams.GammaSpaceHomotopyTheory.FinPt.of n) (I : Vec m) :
    (liftedBLocGraded p).fiberAct d I ≫ liftedBLocFiberComparison p n (MonoidGamma.push d I) =
    liftedBLocFiberComparison p m I ≫ (target p).zeroGraded.fiberAct d I := by
  by_cases hJ : MonoidGamma.push d I = zeroVec n
  · refine NatTrans.ext (funext fun K => ConcreteCategory.hom_ext _ _ fun x => ?_)
    have h : LSub ((target p).zeroGraded.fiber n (MonoidGamma.push d I)) := by
      rw [hJ]
      exact localizedBGLNatZeroGradeFiber_lsub p n
    exact (h K).elim _ _
  · have hI : I ≠ zeroVec m := fun e =>
      hJ (e ▸ StableAdams.AlgebraicPermutativeCategories.RankLocal.push_zv d)
    rw [liftedBLocFiberComparison, dite_eq_right hJ, liftedBLocFiberComparison, dite_eq_right hI]
    have hf : (liftedBLocGraded p).fiberAct d I ≫ (fibUL (BLocBase p) n _).inv =
        (fibUL (BLocBase p) m I).inv ≫ U.map ((BLocBase p).fiberAct d I) := by
      change (ggUL (BLocBase p)).fiberAct d I ≫ (fibUL (BLocBase p) n _).inv = _
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact fibUL_act (BLocBase p) d I
    calc
      _ = (fibUL (BLocBase p) m I).inv ≫
          U.map ((BLocBase p).fiberAct d I) ≫
          liftedBLocPositiveSection p n (MonoidGamma.push d I) hJ ≫
          zeroSectionToFiber (target p) n (MonoidGamma.push d I) := by
        simpa only [Category.assoc] using congrArg (fun f =>
          f ≫ liftedBLocPositiveSection p n (MonoidGamma.push d I) hJ ≫
            zeroSectionToFiber (target p) n (MonoidGamma.push d I)) hf
      _ = (fibUL (BLocBase p) m I).inv ≫ liftedBLocPositiveSection p m I hI ≫
          SectionMaps.baseAct (target p) d I ≫
          zeroSectionToFiber (target p) n (MonoidGamma.push d I) := by
        have e : U.map ((BLocBase p).fiberAct d I) ≫
            liftedBLocPositiveSection p n (MonoidGamma.push d I) hJ =
          liftedBLocPositiveSection p m I hI ≫ SectionMaps.baseAct (target p) d I := by
          rw [blocBase_fiberAct]
          exact liftedBLocPositiveSection_natural p d I hI hJ
        simpa only [Category.assoc] using congrArg (fun f =>
          (fibUL (BLocBase p) m I).inv ≫ f ≫
            zeroSectionToFiber (target p) n (MonoidGamma.push d I))
          e
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun f =>
          (fibUL (BLocBase p) m I).inv ≫ liftedBLocPositiveSection p m I hI ≫ f)
          (bottom_zeroFiber_act (target p) d I)

end StableAdams.ArithmeticFractureSquare.Coherent
