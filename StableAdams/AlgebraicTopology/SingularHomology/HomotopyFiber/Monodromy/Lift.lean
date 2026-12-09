module

public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import StableAdams.Topology.CWComplex.Whitehead.WeakEquivalenceLifting
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.FaceComparison
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.PathPullback
import StableAdams.Tactic.Extensions

@[expose] public section

/-! The homology of the endpoint of a specified lift with a prescribed initial map. -/

open CategoryTheory Simplicial HomotopicalAlgebra
open StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel
open scoped unitInterval

noncomputable section
universe u

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {X E B : TopCat.{u}} (p : E ⟶ B) {x y : B} (γ : Path x y)
  (L : C(X × I, E)) (hL : ∀ z, p (L z) = γ z.2)

/-- The endpoint of the supplied family in the strict target fibre. -/
def fibreLiftEndpoint : X ⟶ fiberTop p y :=
  TopCat.ofHom ⟨fun z => ⟨L (z, 1), (hL (z, 1)).trans γ.target⟩,
    Continuous.subtype_mk (L.continuous.comp (continuous_id.prodMk continuous_const)) _⟩

private def fibreLiftSpanHomotopy (f : X ⟶ fiberTop p x) (h₀ : ∀ z, L (z, 0) = (f z).val) :
    (f ≫ topFibreIncl p γ.toContinuousMap 0 γ.source).hom.Homotopy
      (fibreLiftEndpoint p γ L hL ≫ topFibreIncl p γ.toContinuousMap 1 γ.target).hom where
  toFun z := ⟨(ULift.up z.1, L (z.2, z.1)), (hL (z.2, z.1)).symm⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_uliftUp.comp continuous_fst).prodMk
      (L.continuous.comp (continuous_snd.prodMk continuous_fst))) _
  map_zero_left z := Subtype.ext (Prod.ext rfl (h₀ z))
  map_one_left _ := rfl

/-- In homology the prescribed lift applies the monodromy of its own path
after the indicated initial map. -/
theorem fibreLiftEndpoint_homology (R : Type u) [CommRing R] (k : ℕ)
    [Fibration (TopCat.toSSet.map p)]
    (f : X ⟶ fiberTop p x) (h₀ : ∀ z, L (z, 0) = (f z).val) :
    nH R k (TopCat.toSSet.map (fibreLiftEndpoint p γ L hL)) =
      nH R k (TopCat.toSSet.map f) ≫ (monodromy R k p γ).hom := by
  let i₁ := topFibreIncl p γ.toContinuousMap 1 γ.target
  let i₀ := topFibreIncl p γ.toContinuousMap 0 γ.source
  let H := fibreLiftSpanHomotopy p γ L hL f h₀
  apply (cancel_mono (nH R k (TopCat.toSSet.map i₁))).1
  have e := nH_eq_of_homologyMap_eq R k
    (SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet H) (ModuleCat.of R R) k)
  change nH R k (TopCat.toSSet.map (f ≫ i₀)) =
    nH R k (TopCat.toSSet.map (fibreLiftEndpoint p γ L hL ≫ i₁)) at e
  rw [Functor.map_comp, nH_comp, Functor.map_comp, nH_comp] at e
  have hm : (monodromy R k p γ).hom ≫ nH R k (TopCat.toSSet.map i₁) =
      nH R k (TopCat.toSSet.map i₀) :=
    monodromy'_hom_comp_topSpan p γ.toContinuousMap R k γ.source γ.target
  rw [Category.assoc, hm]
  exact e.symm

section HomotopyFibre

variable {A B : TopCat.{u}} (a : A ⟶ B) {b c : B} (δ : Path b c)

local notation "π" => TopCat.ofHom (endpointMap a.hom)

private def homotopyFibrePathLift :=
  endpointMapLift a.hom (fiberTopι π b).hom
    (δ.toContinuousMap.comp ⟨Prod.snd, continuous_snd⟩) (fun z => δ.source.trans z.property.symm)

/-- The actual map from the endpoint fibre over `b` to that over `c`
obtained by appending the given path. -/
def homotopyFibrePathEndpoint : fiberTop π b ⟶ fiberTop π c :=
  let lift := homotopyFibrePathLift a δ
  fibreLiftEndpoint π δ lift.val (DFunLike.congr_fun lift.property.2)

end HomotopyFibre

end StableAdams.RankOneFiberDegree
