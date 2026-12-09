module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SuspensionSpectrum.Levels
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PicardMap.LocalSphereInvertible
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory MonoidalCategory Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.CBar StableAdams.ConnectiveComplexKTheory.ContData
open StableAdams.SectionedFibrationClassification.SymSp StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
open StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification

private theorem levelZero_nat {A B : PointedSSet.{0}} (f : A ⟶ B) :
    (evSpectrum 0).map ((freeSpectrum 0).map f) ≫ (freeZeroLevelZeroIso B).hom =
      (freeZeroLevelZeroIso A).hom ≫ f := by
  change ((freeSpectrum 0).map f).hom.natTrans.app (FiniteBijection.mk 0) ≫ _ = _
  unfold freeZeroLevelZeroIso
  simp only [Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [reassoc_of% freeZeroLevelIso_natural 0 f, whisker_exchange_assoc, leftUnitor_naturality]

private abbrev F := PointedSSet.fromSimplicialPointed
private abbrev T := PointedSSet.toSimplicialPointed
private abbrev L := F ⋙ freeSpectrum 0 ⋙ evSpectrum 0 ⋙ T

def nativeSuspendedLevelZeroIso (A : PtSSet.{0}) : L.obj A ≅ A :=
  T.mapIso (freeZeroLevelZeroIso (F.obj A)) ≪≫ PointedSSet.counitIso.app A

private theorem levelZero_square {A B : PtSSet.{0}} (f : A ⟶ B) :
    L.map f ≫ (nativeSuspendedLevelZeroIso B).hom = (nativeSuspendedLevelZeroIso A).hom ≫ f := by
  let e : (freeSpectrum 0 ⋙ evSpectrum 0) ≅ 𝟭 _ :=
    NatIso.ofComponents freeZeroLevelZeroIso (fun f => levelZero_nat f)
  let t := Functor.isoWhiskerLeft F (Functor.isoWhiskerRight e T)
  exact ((t ≪≫ PointedSSet.counitIso).hom.naturality f)


variable (X : PtSSet.{1}) [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((toSSet.obj X).obj U)]

open StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement StableAdams.GammaSpaceHomotopyTheory.KanQuillen

private abbrev realLevel (W : PtTop.{0}) := rp (L.obj (PtTop.sing W))
private abbrev readZero (W : PtTop.{0}) : realLevel W ⟶ W :=
  rmap (nativeSuspendedLevelZeroIso (PtTop.sing W)).hom ≫ epsP W

variable (p : ℕ) [Fact p.Prime] (m : ℕ)
private abbrev J := singularLocalTwoSphere p
private abbrev W := commonRealPointed (J p) m
private abbrev Z := realLevel (W p m)
private abbrev G := Additive (HomotopyGroup (Fin (2*m+2)) (Z p m).X (Z p m).pt)

open StableAdams.GammaSpaceHomotopyTheory.Spectrum

private abbrev q := ((2*m+2 : ℕ) : ℤ)

private abbrev seq := forgetSeq.obj (asCofSpectrum (PtTop.sing (W p m))).obj

end StableAdams.EvenPicardSpectrum.MayRectification
