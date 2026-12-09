module

public import StableAdams.AlgebraicTopology.SingularHomology.HomotopyFiber.Continuation.SerreFibrationSquare
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.ComparisonZigzag.RowLadderCospan
import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.KanFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-! A map of simply connected Serre rows acts trivially on a weak-point fibre. -/

open CategoryTheory HomotopicalAlgebra StableAdams.ArithmeticFractureSquare
open StableAdams.ArithmeticFractureSquare.RigidReedyU.FibTr
open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.SerreSingularTransport StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
universe u

namespace StableAdams.RankOneFiberDegree

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

private def pointMap (X T : TopCat.{u}) [Unique T] : X ⟶ T :=
  TopCat.ofHom (ContinuousMap.const X default)

private theorem pointMap_weak_of_topWE {X T : TopCat.{u}} [Unique T] (h : TopWE X T) :
    IsCubicalWeakEquivalence (pointMap X T).hom := by
  have hcases {Y Z : TopCat.{u}} (e : TopWE Y Z) :
      IsCubicalWeakEquivalence (pointMap Y T).hom ↔
        IsCubicalWeakEquivalence (pointMap Z T).hom := by
    induction e with
    | rel Y Z he =>
      obtain ⟨f, hf⟩ := he
      have hh : (pointMap Z T).hom.comp f = (pointMap Y T).hom :=
        ContinuousMap.ext fun _ => Subsingleton.elim _ _
      rw [← hh]
      exact ⟨StableAdams.ArithmeticFractureSquare.ModP.Et.isCubicalWeakEquivalence_of_comp_right hf, fun h => h.comp hf⟩
    | refl Y => rfl
    | symm Y Z _ ih => exact ih.symm
    | trans Y Z W _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  apply (hcases h).mpr
  have hi : (pointMap T T).hom = ContinuousMap.id T :=
    ContinuousMap.ext fun _ => Subsingleton.elim _ _
  rw [hi]
  exact isCubicalWeakEquivalence_id T

/-- At a specified anchor whose strict fibre has the weak type of a point, every
endomorphism of the Serre row acts as the identity on anchored homology. -/
theorem anchoredStrictFibreMap_eq_id_of_weakPoint (R : Type u) [CommRing R] (k : ℕ)
    {E B : TopCat.{u}} {p : E ⟶ B} (hp : IsSerreFibration p.hom)
    [Fibration (TopCat.toSSet.map p)] [SimplyConnectedSpace B]
    (a : E ⟶ E) (c : B ⟶ B) (sq : a ≫ p = p ≫ c) (b : B)
    {W : TopCat.{u}} [Unique W] (hw : TopWE (fiberTop p b) W) :
    anchoredStrictFibreMap R k a c sq b b = 𝟙 _ := by
  let T : TopCat.{u} := TopCat.of PUnit
  let t : T := PUnit.unit
  let a₀ := pointMap E T
  let c₀ := pointMap B T
  let Q : T ⟶ T := 𝟙 T
  let hQ : IsSerreFibration Q.hom := isSerreFibration_id T
  let _ : Fibration (TopCat.toSSet.map Q) := isKanFibration_toSSet_map _ hQ
  let _ : SimplyConnectedSpace T := inferInstanceAs (SimplyConnectedSpace PUnit)
  let s : a₀ ≫ Q = p ≫ c₀ := ConcreteCategory.hom_ext _ _ fun _ => rfl
  let D := anchoredStrictFibreMap R k a₀ c₀ s b t
  let G := anchoredStrictFibreMap (p := Q) (p' := Q) R k (𝟙 T) (𝟙 T) rfl t t
  let h₁ : a ≫ a₀ = a₀ ≫ 𝟙 T := ConcreteCategory.hom_ext _ _ fun _ => rfl
  let h₂ : c ≫ c₀ = c₀ ≫ 𝟙 T := ConcreteCategory.hom_ext _ _ fun _ => rfl
  have h : anchoredStrictFibreMap R k a c sq b b ≫ D = D ≫ G :=
    anchoredStrictFibreMap_square R k hp hp hQ hQ
      a c sq a₀ c₀ s a₀ c₀ s (𝟙 T) (𝟙 T) rfl h₁ h₂ b b t t
  let _ : Unique (fiberTop Q t) := ⟨⟨⟨t, rfl⟩⟩, fun _ => Subtype.ext rfl⟩
  have hu : TopWE (fiberTop p b) (fiberTop Q t) :=
    hw.trans (TopWE.of_homeo (Homeomorph.homeomorphOfUnique _ _))
  let d := fiberTopMap a₀ c₀ s b
  have he : d = pointMap (fiberTop p b) (fiberTop Q t) := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    rfl
  have hd : IsCubicalWeakEquivalence d.hom := he ▸ pointMap_weak_of_topWE hu
  let I := weakSingularHomologyIso R k d hd
  have hD : IsIso D := by
    change IsIso (I.hom ≫ (orientationContinuation R k Q t t).hom)
    infer_instance
  have hG : G = 𝟙 _ := by
    have hmap : fiberTopMap (p := Q) (p' := Q) (𝟙 T) (𝟙 T) rfl t = 𝟙 _ :=
      ConcreteCategory.hom_ext _ _ fun _ => Subtype.ext rfl
    change nH R k (TopCat.toSSet.map (fiberTopMap _ _ _ _)) ≫
      (orientationContinuation R k Q t t).hom = _
    rw [hmap, TopCat.toSSet.map_id, nH_id, orientationContinuation_self,
      Iso.refl_hom, Category.comp_id]
  apply (cancel_mono D).mp
  rw [h, hG, Category.comp_id, Category.id_comp]

end StableAdams.RankOneFiberDegree
