module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.LocalizedFiberComparison
public import StableAdams.AlgebraicTopology.Localization.Rationalization.FiberSequence
public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

variable {E B : TopCat.{u}} (q : E ⟶ B) (b : B)

def rationalStrictFibreComparison :
    C(rationalRealization.obj (TopCat.toSSet.obj (fiberTop q b)),
      fiber (endpointMap (rationalRealization.map (TopCat.toSSet.map q)).hom)
        (aU (TopCat.toSSet.obj B) (realPt _ (strictFibreSingularBase b)))) :=
  cmp' (rationalRealization.map (strictFibreSingularInclusion q b)).hom
    (rationalRealization.map (TopCat.toSSet.map q)).hom
    (aU (TopCat.toSSet.obj B)) (realPt _ (strictFibreSingularBase b))
    (rationalCompletion_zero_of_const _ _ _ (strictFibreSingular_zero q b)).2

theorem rationalStrictFibreComparison_weak (hq : IsSerreFibration q.hom)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B] [SimplyConnectedSpace (fiberTop q b)] :
    IsCubicalWeakEquivalence (rationalStrictFibreComparison q b) := by
  let Fq := fiberTop q b
  let jK := strictFibreSingularInclusion q b
  let pK := TopCat.toSSet.map q
  let xB := strictFibreSingularBase b
  obtain ⟨f₀⟩ := (inferInstance : Nonempty Fq)
  let xF : (TopCat.toSSet.obj Fq) _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm f₀
  let _ := sc_sing Fq
  let _ := sc_sing E
  let _ := sc_sing B
  have hF := pi01_of_sc (TopCat.toSSet.obj Fq)
  have hE := pi01_of_sc (TopCat.toSSet.obj E)
  have hB := pi01_of_sc (TopCat.toSSet.obj B)
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact rationalCompletion_fibre_const jK pK xF xB (strictFibreSingular_zero q b)
    hF.1 hF.2 hE.1 hE.2 hB.1 hB.2 (singularStrictFibreComparison_weak 2 q b hq)

def rationalStrictFibreHomologyIso (R : Type u) [CommRing R] (k : ℕ)
    (hq : IsSerreFibration q.hom)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B] [SimplyConnectedSpace (fiberTop q b)] :
    NH R k (TopCat.toSSet.obj (rationalRealization.obj (TopCat.toSSet.obj (fiberTop q b)))) ≅
      homotopyFibreHomology R k (rationalRealization.map (TopCat.toSSet.map q)).hom
        (aU (TopCat.toSSet.obj B) (realPt _ (strictFibreSingularBase b))) :=
  weakSingularHomologyIso R k (TopCat.ofHom (rationalStrictFibreComparison q b))
    (rationalStrictFibreComparison_weak q b hq)

@[simp] theorem rationalStrictFibreHomologyIso_hom (R : Type u) [CommRing R] (k : ℕ)
    (hq : IsSerreFibration q.hom)
    [SimplyConnectedSpace E] [SimplyConnectedSpace B] [SimplyConnectedSpace (fiberTop q b)] :
    (rationalStrictFibreHomologyIso q b R k hq).hom =
      nH R k (TopCat.toSSet.map (TopCat.ofHom (rationalStrictFibreComparison q b))) := rfl

end StableAdams.RankOneFiberDegree
