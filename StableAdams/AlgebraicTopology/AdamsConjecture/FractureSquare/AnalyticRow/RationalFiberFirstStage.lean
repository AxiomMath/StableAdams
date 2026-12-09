module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Straightening
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.StraighteningNaturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.ArithmeticFractureSquare.ModP.Et.Straighten StableAdams.ArithmeticFractureSquare.PointNerve
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.FullDomain StableAdams.AlgebraicPermutativeCategories.GradedPermCat
open StableAdams.AlgebraicPermutativeCategories.EtGamma StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.ArithmeticFractureSquare.TeichFrob StableAdams.ArithmeticFractureSquare.RigidReedyU.AdamsTop

noncomputable section
set_option autoImplicit false
namespace StableAdams.RankOneFiberDegree

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (hpq : p ≠ q) (R : Type 1) [CommRing R] (k n : ℕ) (J : Vec n) {S T : RS n} (ρ : S ⟶ T)
  [SimplyConnectedSpace (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj T))]
  (bN : rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T))
  (bA : rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj T))

def hatAn1_rationalFibreHomologyIso :
    diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj ((hatAn1 p E).X.sec n J)) ρ bN ≅
      diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj (rigSObjAnU.X.sec n J)) ρ bA := by
  let _ := normalizedHatRationalMid_sc (unitAnU p) n J T
  let _ := normalizedHatRationalHat_sc (unitAnU p) (iotaTopRigSCU p E)
    (isEquiv_iotaTopRigSCU p E hpq) n J T
  let bH : rationalSourceRealization.obj
      ((hat (secNat (unitAnU p) n J) (secNat (iotaTopRigSCU p E) n J)).obj T) :=
    Classical.choice inferInstance
  let bM : rationalSourceRealization.obj ((mid (secNat (unitAnU p) n J)).obj T) :=
    Classical.choice inferInstance
  exact normalizedHatRationalFibreHomologyIso (unitAnU p) (iotaTopRigSCU p E)
    (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _)
    n J T R k ρ bN bH bM bA

theorem hatAn1_rationalFibreHomologyIso_equivariant :
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj (rigSObjAnU.X.sec n J)).obj T) :=
      inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj T)))
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj ((hatAn1 p E).X.sec n J)).obj T) :=
      normalizedHatRationalNormalized_sc (unitAnU p) (iotaTopRigSCU p E)
        (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _) n J T
    diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map (secNat (psiHatAn1 p E) n J)) ρ bN bN ≫
      (hatAn1_rationalFibreHomologyIso p E hpq R k n J ρ bN bA).hom =
    (hatAn1_rationalFibreHomologyIso p E hpq R k n J ρ bN bA).hom ≫
      diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map
        (secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J)) ρ bA bA := by
  let _ := normalizedHatRationalMid_sc (unitAnU p) n J T
  let _ := normalizedHatRationalHat_sc (unitAnU p) (iotaTopRigSCU p E)
    (isEquiv_iotaTopRigSCU p E hpq) n J T
  let bH : rationalSourceRealization.obj
      ((hat (secNat (unitAnU p) n J) (secNat (iotaTopRigSCU p E) n J)).obj T) :=
    Classical.choice inferInstance
  let bM : rationalSourceRealization.obj ((mid (secNat (unitAnU p) n J)).obj T) :=
    Classical.choice inferInstance
  exact normalizedHatRationalFibreHomologyIso_equivariant (unitAnU p) (iotaTopRigSCU p E)
    (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _)
    n J ρ R k _ _ _ (psiAnU_unit p q (Fact.out : q.Prime).pos) (iotaTopU_frob_psiAn p E)
    bN bH bM bA

end StableAdams.RankOneFiberDegree
