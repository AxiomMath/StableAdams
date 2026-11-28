module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Symmetry
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Left-factor homotopies of smashes and their effect on homotopy groups

* `homotopyLeft`: a based homotopy `f ≃ g` rel `{a₀}` gives a based homotopy
  `f ∧ 1 ≃ g ∧ 1 : A ∧ B → A' ∧ B` (the mirror of `TopSmashBasedHomotopy.homotopyRight`);
* `basedLoopMap_homotopic`: postcomposition of a generalized loop with based-homotopic maps gives the same
  class in `π_N` (`StableAdams.GammaSpaceHomotopyTheory.basedLoopMap`, the map used by the stable groups).
-/

open CategoryTheory Topology unitInterval
open scoped Topology.Homotopy

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SmashRot

open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification

universe u

/-- The kification is compactly generated. -/
instance kSpace_ucg (Y : Type u) [TopologicalSpace Y] : UCompactlyGeneratedSpace.{u} (StableAdams.GammaSpaceHomotopyTheory.KSpace Y) :=
  uCompactlyGeneratedSpace_of_continuous_maps fun f h =>
    continuous_from_compactlyGenerated (X := Y) f fun S g =>
      h S ⟨g, StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace_compHaus S g⟩

variable {A A' B : Type u} [TopologicalSpace A] [TopologicalSpace A'] [TopologicalSpace B]
  {a₀ : A} {a₀' : A'} (b₀ : B)

/-- The left map `f ∧ 1`. -/
def leftMap (f : C(A, A')) (hf : f a₀ = a₀') : C(TopSmash a₀ b₀, TopSmash a₀' b₀) :=
  ⟨TopSmash.map f (ContinuousMap.id B) hf rfl, TopSmash.continuous_map _ _ _ _⟩

lemma leftMap_base (f : C(A, A')) (hf : f a₀ = a₀') :
    leftMap b₀ f hf (smashBase a₀ b₀) = smashBase a₀' b₀ := by
  change TopSmash.mk (kPair (f a₀) b₀) = _
  rw [hf]

/-- The underlying function of the left homotopy. -/
def homotopyLeftFn {f g : C(A, A')} (hf : f a₀ = a₀')
    (H : f.HomotopyRel g {a₀}) (p : I × TopSmash a₀ b₀) : TopSmash a₀' b₀ :=
  Quot.lift (fun z : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) ↦
    (TopSmash.mk (kPair (H (p.1, (show A × B from z).1)) (show A × B from z).2) :
      TopSmash a₀' b₀)) (by
        intro z z' h
        apply TopSmash.mk_eq_of_wedge
        · rcases h.1 with hz | hz
          · exact Or.inl (by rw [hz, H.eq_fst _ (Set.mem_singleton a₀), hf])
          · exact Or.inr hz
        · rcases h.2 with hz | hz
          · exact Or.inl (by rw [hz, H.eq_fst _ (Set.mem_singleton a₀), hf])
          · exact Or.inr hz) p.2

/-- **Left homotopy of smashes.** -/
def homotopyLeft {f g : C(A, A')} (hf : f a₀ = a₀') (hg : g a₀ = a₀')
    (H : f.HomotopyRel g {a₀}) :
    (leftMap b₀ f hf).HomotopyRel (leftMap b₀ g hg) {smashBase a₀ b₀} where
  toFun := homotopyLeftFn b₀ hf H
  continuous_toFun := by
    have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I (StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B))
    have hraw : Continuous (fun p : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) × I ↦
        (TopSmash.mk (kPair (H (p.2, (show A × B from p.1).1))
          (show A × B from p.1).2) : TopSmash a₀' b₀)) := by
      have hp := (continuous_ofKSpace (A × B)).comp
        (continuous_fst : Continuous (Prod.fst : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) × I → StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B)))
      exact TopSmash.continuous_mk.comp
        (continuous_toKSpace (Z := StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) × I) (Y := A' × B) _
          ((H.continuous.comp (continuous_snd.prodMk hp.fst)).prodMk hp.snd))
    exact (isQuotientMap_quot_mk.continuous_lift_prod_left
      (g := fun p : TopSmash a₀ b₀ × I ↦ homotopyLeftFn b₀ hf H (p.2, p.1)) hraw).comp continuous_swap
  map_zero_left z := by
    induction z using Quot.ind with | mk z => ?_
    change TopSmash.mk (kPair (H (0, (show A × B from z).1)) (show A × B from z).2) = _
    rw [H.apply_zero]
    rfl
  map_one_left z := by
    induction z using Quot.ind with | mk z => ?_
    change TopSmash.mk (kPair (H (1, (show A × B from z).1)) (show A × B from z).2) = _
    rw [H.apply_one]
    rfl
  prop' t z hz := by
    obtain rfl := Set.mem_singleton_iff.mp hz
    change TopSmash.mk (kPair (H (t, a₀)) b₀) = _
    rw [H.eq_fst _ (Set.mem_singleton a₀)]
    rfl

/-! ### Effect on homotopy groups -/

/-- Postcomposition with based-homotopic maps gives the same class. -/
theorem basedLoopMap_homotopic {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*}
    {x : X} {y : Y} {F G : C(X, Y)} (hF : F x = y) (hG : G x = y) (H : F.HomotopyRel G {x})
    (p : Ω^ N X x) :
    (⟦basedLoopMap F hF p⟧ : HomotopyGroup N Y y) = ⟦basedLoopMap G hG p⟧ := by
  refine Quotient.sound ⟨?_⟩
  refine
    { toFun := fun q => H (q.1, p q.2)
      continuous_toFun := H.continuous.comp (continuous_fst.prodMk (p.1.continuous.comp continuous_snd))
      map_zero_left := fun s => H.apply_zero (p s)
      map_one_left := fun s => H.apply_one (p s)
      prop' := fun t s hs => ?_ }
  have hps : p s = x := GenLoop.boundary p s hs
  change H (t, p s) = F (p s)
  rw [hps, H.eq_fst _ (Set.mem_singleton x)]

variable {ι : Type} [Finite ι] [DecidableEq ι] [Nonempty ι] (i j : ι) (hij : i ≠ j)
  {B₀ : Type} [TopologicalSpace B₀] (c₀ : B₀)

end StableAdams.ConnectiveComplexKTheory.SymStab.SmashRot
