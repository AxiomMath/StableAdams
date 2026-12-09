module

public import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.NormalizedStraighteningRows
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AdamsOperation
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Straightening
import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.EtaleRowGaloisEquivariance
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
  (R : Type 1) [CommRing R] (k n : ℕ) (J : Vec n) {S T : RS n} (ρ : S ⟶ T)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  [SimplyConnectedSpace (rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T))]
  (bN : rationalSourceRealization.obj (((hatAn p E eP eS eE e₁).X.sec n J).obj T))
  (bA : rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T))

def hatAn_stageRationalFibreHomologyIso :
    diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj ((hatAn p E eP eS eE e₁).X.sec n J)) ρ bN ≅
      diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj ((hatAn1 p E).X.sec n J)) ρ bA := by
  let _ := normalizedHatRationalMid_sc (kapAn1 p E eP eS eE) n J T
  let _ := normalizedHatRationalHat_sc (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (isEquiv_rigZ hz e₁ eE) n J T
  let bH : rationalSourceRealization.obj
      ((hat (secNat (kapAn1 p E eP eS eE) n J) (secNat (rigZ _ e₁ eE) n J)).obj T) :=
    Classical.choice inferInstance
  let bM : rationalSourceRealization.obj ((mid (secNat (kapAn1 p E eP eS eE) n J)).obj T) :=
    Classical.choice inferInstance
  exact normalizedHatRationalFibreHomologyIso (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (isEquiv_rigZ hz e₁ eE) (fun _ _ => dsub_collapse rfl _) (rowS_dsub_zero eE)
    n J T R k ρ bN bH bM bA

theorem hatAn_stageRationalFibreHomologyIso_equivariant :
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj ((hatAn1 p E).X.sec n J)).obj T) :=
      inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T)))
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj ((hatAn p E eP eS eE e₁).X.sec n J)).obj T) :=
      normalizedHatRationalNormalized_sc (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
        (isEquiv_rigZ hz e₁ eE) (fun _ _ => dsub_collapse rfl _) (rowS_dsub_zero eE) n J T
    diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map
        (secNat (psiHatAn p E eP eS eE e₁) n J)) ρ bN bN ≫
      (hatAn_stageRationalFibreHomologyIso p E R k n J ρ eP eS eE e₁ hz bN bA).hom =
    (hatAn_stageRationalFibreHomologyIso p E R k n J ρ eP eS eE e₁ hz bN bA).hom ≫
      diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map (secNat (psiHatAn1 p E) n J)) ρ bA bA := by
  let _ := normalizedHatRationalMid_sc (kapAn1 p E eP eS eE) n J T
  let _ := normalizedHatRationalHat_sc (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (isEquiv_rigZ hz e₁ eE) n J T
  let bH : rationalSourceRealization.obj
      ((hat (secNat (kapAn1 p E eP eS eE) n J) (secNat (rigZ _ e₁ eE) n J)).obj T) :=
    Classical.choice inferInstance
  let bM : rationalSourceRealization.obj ((mid (secNat (kapAn1 p E eP eS eE) n J)).obj T) :=
    Classical.choice inferInstance
  exact normalizedHatRationalFibreHomologyIso_equivariant (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
    (isEquiv_rigZ hz e₁ eE) (fun _ _ => dsub_collapse rfl _) (rowS_dsub_zero eE)
    n J ρ R k _ _ _ (psiHatAn1_kapAn1 p E eP eS eE) (rigZ_gal p (E.ψ⁻¹ : Gal ℂ) e₁ eE).symm
    bN bH bM bA

end StableAdams.RankOneFiberDegree
