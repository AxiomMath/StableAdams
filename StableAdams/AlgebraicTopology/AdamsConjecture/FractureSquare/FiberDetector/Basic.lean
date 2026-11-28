module

public import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.RationalFiber.Basic
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.LocalizedGLOfSimplyConnected
import StableAdams.AlgebraicTopology.ClassifyingSpace.Unitary.GLInclusionRealization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.FiberDetector.FiberHomologyMonoInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.ModP StableAdams.ArithmeticFractureSquare.SimplicialModel
open StableAdams.ArithmeticFractureSquare.RigidReedyU StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop

noncomputable section
set_option autoImplicit false
universe u
namespace StableAdams.RankOneFiberDegree

def HasAFSRationalFibreDetector (R : Type u) [CommRing R] (k : ℕ)
    {A B : RigSObj.{u}} (κ : A ⟶ B) (n : ℕ) (J : Vec n) (S : RS n) : Prop :=
  SimplyConnectedSpace (SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n))) ∧
    ∃ hQ : SimplyConnectedSpace (rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))),
      letI := hQ
      ∀ (x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
        (z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n))),
        Mono (afsRationalFibreHomologyMap R k κ n J S x z)

theorem hasAFSRationalFibreDetector_iff (R : Type u) [CommRing R] (k : ℕ)
    {A B A' B' : RigSObj.{u}} {κ : A ⟶ B} {κ' : A' ⟶ B'}
    (a : A ⟶ A') (b : B ⟶ B') (sq : a ≫ κ' = κ ≫ b)
    (ha : RigSObj.IsEquiv a) (hAFS : RigSObj.IsEquiv (afsHom a b sq))
    (n : ℕ) (J : Vec n) (S : RS n) :
    HasAFSRationalFibreDetector R k κ n J S ↔ HasAFSRationalFibreDetector R k κ' n J S := by
  have hA := sc_iff_of_topWE (TopWE.of_weq
    (A := SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)))
    (B := SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)))
    (realizedSectionMap (afsHom a b sq) n J (zeroRS n)).hom
    (StableAdams.ConnectiveComplexKTheory.isCubicalWeakEquivalence_toTop_map _ (hAFS n J (zeroRS n))))
  have hQ := sc_iff_of_topWE (TopWE.of_weq
    (A := rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)))
    (B := rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n)))
    (rationalSourceSectionMap a n J (zeroRS n)).hom
    (rationalSourceSectionMap_weak_of_isEquiv a ha n J (zeroRS n)))
  constructor
  · rintro ⟨hAX, hQX, hm⟩
    let _ := hAX
    let _ := hQX
    let hAY := hA.mp hAX
    let hQY := hQ.mp hQX
    refine ⟨hAY, hQY, ?_⟩
    intro y w
    let x : SSet.toTop.obj (((afsObj κ).X.sec n J).obj (zeroRS n)) := Classical.choice inferInstance
    let z : rationalSourceRealization.obj ((A.X.sec n J).obj (zeroRS n)) := Classical.choice inferInstance
    exact (afsRationalFibreHomologyMap_mono_iff_of_isEquiv R k a b sq ha hAFS n J S x y z w).mp (hm x z)
  · rintro ⟨hAY, hQY, hm⟩
    let _ := hAY
    let _ := hQY
    let hAX := hA.mpr hAY
    let hQX := hQ.mpr hQY
    refine ⟨hAX, hQX, ?_⟩
    intro x z
    let y : SSet.toTop.obj (((afsObj κ').X.sec n J).obj (zeroRS n)) := Classical.choice inferInstance
    let w : rationalSourceRealization.obj ((A'.X.sec n J).obj (zeroRS n)) := Classical.choice inferInstance
    exact (afsRationalFibreHomologyMap_mono_iff_of_isEquiv R k a b sq ha hAFS n J S x y z w).mpr (hm y w)

end StableAdams.RankOneFiberDegree
