module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
public import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.Monodromy
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Topology.Homotopy.TopCat.ToSSet
import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.FaceComparison
import StableAdams.AlgebraicTopology.LocalCoefficient.SerreFibration.PathPullback
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Transport of constant-path insertions along a specified track

A family of maps into the total space lying over a specified path gives
a family in the pullback of the mapping-path fibration. Its endpoint
maps therefore differ by the homology monodromy of that path.
-/

open CategoryTheory Simplicial HomotopicalAlgebra StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.PathModels
open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

variable {F E B : Type u} [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]
  (p : C(E, B)) (β : C(I, B))
  (track : C(F × I, E)) (h : ∀ z, p (track z) = β z.2)

/-- The constant-path insertion associated to a time slice of the track. -/
def homotopyFibreTrackEnd (t : I) : C(F, fiber (endpointMap p) (β t)) :=
  cmp₀ ⟨fun x => track (x, t), track.continuous.comp (continuous_id.prodMk continuous_const)⟩ p (β t)
    (fun x => h (x, t))

/-- The specified edge transports the two literal constant-path insertions. -/
theorem homotopyFibreTrack_monodromy (R : Type u) [CommRing R] (n : ℕ) :
    let q := TopCat.ofHom (endpointMap p)
    let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
    nH R n (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreTrackEnd p β track h 0))) ≫
      (monodromy' R n q β rfl rfl).hom =
    nH R n (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreTrackEnd p β track h 1))) := by
  let q := TopCat.ofHom (endpointMap p)
  let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
  let j (t : I) : TopCat.of F ⟶ fiberTop q (β t) :=
    TopCat.ofHom (homotopyFibreTrackEnd p β track h t)
  let i₀ := topFibreIncl q β 0 rfl
  let i₁ := topFibreIncl q β 1 rfl
  have H : (j 0 ≫ i₀).hom.Homotopy (j 1 ≫ i₁).hom := by
    refine
      { toFun := fun z => ⟨(ULift.up z.1, mappingPathConst p (track (z.2, z.1))), (h (z.2, z.1)).symm⟩
        continuous_toFun := Continuous.subtype_mk
          ((continuous_uliftUp.comp continuous_fst).prodMk
            ((mappingPathConst p).continuous.comp
              (track.continuous.comp (continuous_snd.prodMk continuous_fst)))) _
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }
  have hs :
      nH R n (TopCat.toSSet.map (j 0 ≫ i₀)) = nH R n (TopCat.toSSet.map (j 1 ≫ i₁)) :=
    nH_eq_of_homologyMap_eq R n
      (SSet.Homotopy.congr_homologyMap (TopCat.Homotopy.toSSet H) (ModuleCat.of R R) n)
  rw [TopCat.toSSet.map_comp, nH_comp, TopCat.toSSet.map_comp, nH_comp] at hs
  change nH R n (TopCat.toSSet.map (j 0)) ≫ (monodromy' R n q β rfl rfl).hom =
    nH R n (TopCat.toSSet.map (j 1))
  apply (cancel_mono (nH R n (TopCat.toSSet.map i₁))).mp
  rw [Category.assoc, monodromy'_hom_comp_topSpan]
  exact hs

/-- The same track end, with its anchor named by an endpoint equality. -/
def homotopyFibreTrackEndAt (t : I) (b : B) (ht : β t = b) :
    C(F, fiber (endpointMap p) b) :=
  cmp₀ ⟨fun x => track (x, t), track.continuous.comp (continuous_id.prodMk continuous_const)⟩ p b
    (fun x => (h (x, t)).trans ht)

/-- The track identity with both endpoint fibres specified. -/
theorem homotopyFibreTrack_monodromy_at (R : Type u) [CommRing R] (n : ℕ)
    (b₀ b₁ : B) (h₀ : β 0 = b₀) (h₁ : β 1 = b₁) :
    let q := TopCat.ofHom (endpointMap p)
    let : Fibration (TopCat.toSSet.map q) := isKanFibration_toSSet_map q (isSerreFibration_endpointMap p)
    nH R n (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreTrackEndAt p β track h 0 b₀ h₀))) ≫
      (monodromy' R n q β h₀ h₁).hom =
    nH R n (TopCat.toSSet.map (TopCat.ofHom (homotopyFibreTrackEndAt p β track h 1 b₁ h₁))) := by
  subst b₀
  subst b₁
  exact homotopyFibreTrack_monodromy p β track h R n


end StableAdams.RankOneFiberDegree
