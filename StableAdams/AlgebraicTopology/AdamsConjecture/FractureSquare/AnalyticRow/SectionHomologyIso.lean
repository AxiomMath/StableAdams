module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.StraighteningSectionHomology
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningRows
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.EtaleRowGaloisEquivariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

noncomputable section

namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (hpq : p ≠ q) (R : Type 1) [CommRing R] (k : ℕ) (n : ℕ) (J : Vec n) (S : RS n)

def hatAn1_sourceHomologyIso :
    NH R k (((hatAn1 p E).X.sec n J).obj S) ≅ NH R k ((rigSObjAnU.X.sec n J).obj S) :=
  normalizedHatSourceHomologyIso R k (unitAnU p) (iotaTopRigSCU p E)
    (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _)
    n J S

theorem hatAn1_sourceHomologyIso_equivariant :
    nH R k ((secNat (psiHatAn1 p E) n J).app S) ≫ (hatAn1_sourceHomologyIso p E hpq R k n J S).hom =
      (hatAn1_sourceHomologyIso p E hpq R k n J S).hom ≫
        nH R k ((secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J).app S) :=
  normalizedHatSourceHomologyIso_equivariant R k (unitAnU p) (iotaTopRigSCU p E)
    (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _)
    n J S _ _ _ (psiAnU_unit p q (Fact.out : q.Prime).pos) (iotaTopU_frob_psiAn p E)

variable
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))

def hatAn_stageHomologyIso :
    NH R k (((hatAn p E eP eS eE e₁).X.sec n J).obj S) ≅
      NH R k (((hatAn1 p E).X.sec n J).obj S) :=
  normalizedHatSourceHomologyIso R k (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (isEquiv_rigZ hz e₁ eE) (fun _ _ => dsub_collapse rfl _) (rowS_dsub_zero eE)
    n J S

theorem hatAn_stageHomologyIso_equivariant :
    nH R k ((secNat (psiHatAn p E eP eS eE e₁) n J).app S) ≫
        (hatAn_stageHomologyIso p E R k n J S eP eS eE e₁ hz).hom =
      (hatAn_stageHomologyIso p E R k n J S eP eS eE e₁ hz).hom ≫
        nH R k ((secNat (psiHatAn1 p E) n J).app S) :=
  normalizedHatSourceHomologyIso_equivariant R k (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (isEquiv_rigZ hz e₁ eE) (fun _ _ => dsub_collapse rfl _) (rowS_dsub_zero eE)
    n J S _ _ _ (psiHatAn1_kapAn1 p E eP eS eE) (rigZ_gal p (E.ψ⁻¹ : Gal ℂ) e₁ eE).symm

def hatAn_sourceHomologyIso :
    NH R k (((hatAn p E eP eS eE e₁).X.sec n J).obj S) ≅ NH R k ((rigSObjAnU.X.sec n J).obj S) :=
  hatAn_stageHomologyIso p E R k n J S eP eS eE e₁ hz ≪≫ hatAn1_sourceHomologyIso p E hpq R k n J S

theorem hatAn_sourceHomologyIso_equivariant :
    nH R k ((secNat (psiHatAn p E eP eS eE e₁) n J).app S) ≫
        (hatAn_sourceHomologyIso p E hpq R k n J S eP eS eE e₁ hz).hom =
      (hatAn_sourceHomologyIso p E hpq R k n J S eP eS eE e₁ hz).hom ≫
        nH R k ((secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J).app S) := by
  simp only [hatAn_sourceHomologyIso, Iso.trans_hom]
  rw [← Category.assoc, hatAn_stageHomologyIso_equivariant, Category.assoc,
    hatAn1_sourceHomologyIso_equivariant, Category.assoc]

end StableAdams.RankOneFiberDegree
