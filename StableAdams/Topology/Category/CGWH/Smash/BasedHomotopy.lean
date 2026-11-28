module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Associator
public import StableAdams.Topology.Homotopy.Telescope.Basic
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import StableAdams.Tactic.Extensions

@[expose] public section

open Topology unitInterval

universe u

namespace StableAdams.SectionedFibrationClassification.TopSmashBasedHomotopy

open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.Telescope

variable {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
  (a₀ : A) {b₀ : B} {c₀ : C}

def rightMap (f : C(B, C)) (hf : f b₀ = c₀) : C(TopSmash a₀ b₀, TopSmash a₀ c₀) :=
  ⟨TopSmash.map (ContinuousMap.id A) f rfl hf, TopSmash.continuous_map _ _ _ _⟩

theorem rightMap_base (f : C(B, C)) (hf : f b₀ = c₀) :
    rightMap a₀ f hf (smashBase a₀ b₀) = smashBase a₀ c₀ := by
  change TopSmash.mk (kPair a₀ (f b₀)) = _
  rw [hf]

def homotopyFn {f g : C(B, C)} (hf : f b₀ = c₀)
    (H : f.HomotopyRel g {b₀}) (p : I × TopSmash a₀ b₀) : TopSmash a₀ c₀ :=
  Quot.lift (fun z : KSpace (A × B) ↦
    (TopSmash.mk (kPair (show A × B from z).1 (H (p.1, (show A × B from z).2))) :
      TopSmash a₀ c₀)) (by
        intro z z' h
        apply TopSmash.mk_eq_of_wedge
        · rcases h.1 with hz | hz
          · exact Or.inl hz
          · exact Or.inr (by rw [hz, H.eq_fst _ (Set.mem_singleton b₀), hf])
        · rcases h.2 with hz | hz
          · exact Or.inl hz
          · exact Or.inr (by rw [hz, H.eq_fst _ (Set.mem_singleton b₀), hf])) p.2

def homotopyRight {f g : C(B, C)} (hf : f b₀ = c₀) (hg : g b₀ = c₀)
    (H : f.HomotopyRel g {b₀}) :
    (rightMap a₀ f hf).HomotopyRel (rightMap a₀ g hg) {smashBase a₀ b₀} where
  toFun := homotopyFn a₀ hf H
  continuous_toFun := by
    have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I (KSpace (A × B))
    have hraw : Continuous (fun p : KSpace (A × B) × I ↦
        (TopSmash.mk (kPair (show A × B from p.1).1
          (H (p.2, (show A × B from p.1).2))) : TopSmash a₀ c₀)) := by
      have hp := (continuous_ofKSpace (A × B)).comp
        (continuous_fst : Continuous (Prod.fst : KSpace (A × B) × I → KSpace (A × B)))
      exact TopSmash.continuous_mk.comp
        (continuous_toKSpace (Z := KSpace (A × B) × I) (Y := A × C) _
          (hp.fst.prodMk (H.continuous.comp (continuous_snd.prodMk hp.snd))))
    exact (isQuotientMap_quot_mk.continuous_lift_prod_left
      (g := fun p : TopSmash a₀ b₀ × I ↦ homotopyFn a₀ hf H (p.2, p.1)) hraw).comp continuous_swap
  map_zero_left z := by
    induction z using Quot.ind with | mk z => ?_
    change TopSmash.mk (kPair (show A × B from z).1 (H (0, (show A × B from z).2))) = _
    rw [H.apply_zero]
    rfl
  map_one_left z := by
    induction z using Quot.ind with | mk z => ?_
    change TopSmash.mk (kPair (show A × B from z).1 (H (1, (show A × B from z).2))) = _
    rw [H.apply_one]
    rfl
  prop' t z hz := by
    obtain rfl := Set.mem_singleton_iff.mp hz
    change TopSmash.mk (kPair a₀ (H (t, b₀))) = _
    rw [H.eq_fst _ (Set.mem_singleton b₀)]
    rfl

theorem homotopyRight_mk {f g : C(B, C)} (hf : f b₀ = c₀) (hg : g b₀ = c₀)
    (H : f.HomotopyRel g {b₀}) (t : I) (a : A) (b : B) :
    homotopyRight a₀ hf hg H (t, TopSmash.mk (kPair a b)) =
      TopSmash.mk (kPair a (H (t, b))) := rfl

def rightEquiv (e : BasedHomotopyEquiv B C b₀ c₀) :
    BasedHomotopyEquiv (TopSmash a₀ b₀) (TopSmash a₀ c₀)
      (smashBase a₀ b₀) (smashBase a₀ c₀) where
  toFun := rightMap a₀ e.toFun e.map_base
  invFun := rightMap a₀ e.invFun e.inv_map_base
  map_base := rightMap_base a₀ e.toFun e.map_base
  inv_map_base := rightMap_base a₀ e.invFun e.inv_map_base
  left := (homotopyRight a₀ (by change e.invFun (e.toFun b₀) = b₀; rw [e.map_base, e.inv_map_base])
    rfl e.left).cast (by
      ext z
      induction z using Quot.ind with | mk z => rfl) (by
      ext z
      induction z using Quot.ind with | mk z => rfl)
  right := (homotopyRight a₀ (by change e.toFun (e.invFun c₀) = c₀; rw [e.inv_map_base, e.map_base])
    rfl e.right).cast (by
      ext z
      induction z using Quot.ind with | mk z => rfl) (by
      ext z
      induction z using Quot.ind with | mk z => rfl)

theorem rightEquiv_toFun (e : BasedHomotopyEquiv B C b₀ c₀) :
    (rightEquiv a₀ e).toFun = rightMap a₀ e.toFun e.map_base := rfl

end StableAdams.SectionedFibrationClassification.TopSmashBasedHomotopy
