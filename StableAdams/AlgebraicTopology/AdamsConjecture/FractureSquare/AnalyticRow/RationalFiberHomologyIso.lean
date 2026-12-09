module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalFiberFirstStage
public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.AnalyticRow.RationalFiberSecondStage
import Mathlib.Tactic.TypeStar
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

private theorem comp_equivariant {C : Type*} [Category C] {X Y Z : C}
    (e : X ≅ Y) (d : Y ≅ Z) (fX : X ⟶ X) (fY : Y ⟶ Y) (fZ : Z ⟶ Z)
    (he : fX ≫ e.hom = e.hom ≫ fY) (hd : fY ≫ d.hom = d.hom ≫ fZ) :
    fX ≫ (e ≪≫ d).hom = (e ≪≫ d).hom ≫ fZ := by
  simp only [Iso.trans_hom]
  rw [← Category.assoc, he, Category.assoc, hd, ← Category.assoc]

variable (p : ℕ) [Fact p.Prime] {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q)
  (hpq : p ≠ q) (R : Type 1) [CommRing R] (k n : ℕ) (J : Vec n) {S T : RS n} (ρ : S ⟶ T)
  (eP : Vtx (ptsF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p)))
  (eS : Vtx (setF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (eE e₁ : Vtx (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  (hz : ZWeak (etF (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) ⋙
    ihom (etC ℂ (StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor₀ p) (constSpec ℂ))))
  [SimplyConnectedSpace (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj T))]
  (bN : rationalSourceRealization.obj (((hatAn p E eP eS eE e₁).X.sec n J).obj T))
  (bA : rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj T))

def hatAn_rationalFibreHomologyIso :
    diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj ((hatAn p E eP eS eE e₁).X.sec n J)) ρ bN ≅
      diagramFibreHomology R k ((rationalDiagramFunctor (RS n)).obj (rigSObjAnU.X.sec n J)) ρ bA := by
  let _ : SimplyConnectedSpace (rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T)) :=
    normalizedHatRationalNormalized_sc (unitAnU p) (iotaTopRigSCU p E)
      (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _) n J T
  let b1 : rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T) :=
    Classical.choice inferInstance
  exact hatAn_stageRationalFibreHomologyIso p E R k n J ρ eP eS eE e₁ hz bN b1 ≪≫
    hatAn1_rationalFibreHomologyIso p E hpq R k n J ρ b1 bA

theorem hatAn_rationalFibreHomologyIso_equivariant :
    letI : SimplyConnectedSpace (rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T)) :=
      normalizedHatRationalNormalized_sc (unitAnU p) (iotaTopRigSCU p E)
        (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _) n J T
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj (rigSObjAnU.X.sec n J)).obj T) :=
      inferInstanceAs (SimplyConnectedSpace (rationalSourceRealization.obj ((rigSObjAnU.X.sec n J).obj T)))
    letI : SimplyConnectedSpace (((rationalDiagramFunctor (RS n)).obj ((hatAn p E eP eS eE e₁).X.sec n J)).obj T) :=
      normalizedHatRationalNormalized_sc (kapAn1 p E eP eS eE) (rigZ _ e₁ eE)
        (isEquiv_rigZ hz e₁ eE) (fun _ _ => dsub_collapse rfl _) (rowS_dsub_zero eE) n J T
    diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map
        (secNat (psiHatAn p E eP eS eE e₁) n J)) ρ bN bN ≫
      (hatAn_rationalFibreHomologyIso p E hpq R k n J ρ eP eS eE e₁ hz bN bA).hom =
    (hatAn_rationalFibreHomologyIso p E hpq R k n J ρ eP eS eE e₁ hz bN bA).hom ≫
      diagramFibreMap R k ((rationalDiagramFunctor (RS n)).map
        (secNat (psiAnRigSU q (Fact.out : q.Prime).pos) n J)) ρ bA bA := by
  let _ : SimplyConnectedSpace (rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T)) :=
    normalizedHatRationalNormalized_sc (unitAnU p) (iotaTopRigSCU p E)
      (isEquiv_iotaTopRigSCU p E hpq) (fun _ _ => dsub_collapse rfl _) (fun _ _ => dsub_collapse rfl _) n J T
  let b1 : rationalSourceRealization.obj (((hatAn1 p E).X.sec n J).obj T) :=
    Classical.choice inferInstance
  exact comp_equivariant
    (hatAn_stageRationalFibreHomologyIso p E R k n J ρ eP eS eE e₁ hz bN b1)
    (hatAn1_rationalFibreHomologyIso p E hpq R k n J ρ b1 bA) _ _ _
    (hatAn_stageRationalFibreHomologyIso_equivariant p E R k n J ρ eP eS eE e₁ hz bN b1)
    (hatAn1_rationalFibreHomologyIso_equivariant p E hpq R k n J ρ b1 bA)

end StableAdams.RankOneFiberDegree
