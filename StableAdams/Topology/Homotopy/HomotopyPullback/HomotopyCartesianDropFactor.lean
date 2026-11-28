module

public import StableAdams.Topology.Homotopy.HomotopyPullback.HomotopyCartesianPairing
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubicalPredicate
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Dropping point factors from a product homotopy-cartesian square

For the paired product square `pair_square a b hsq` (shared source arrow `f : X → Y`, arrows `f' r : X' r → Y' r`, strict maps
`(a r, b r)`), and an injection `ρ : ι' → ι` such that every factor `r` outside the range of `ρ` has `X' r` and
`Y' r` subsingleton with `X' r` nonempty:

* `restrictHomeo`: `∏_r T r ≃ₜ ∏_{r'} T (ρ r')` when the factors off the range of `ρ` are points;
* **`isOrdHomotopyCartesian_pair_iff_sub`**: the product square over `ι` is homotopy cartesian iff the product
  square of the subfamily `ρ` is (the path fibres of the dropped factors are points, so the two pairings of fibre
  maps differ by the homeomorphism `restrictHomeo`).
-/

open StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval Topology

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

universe uι uι' u₁ u₂ u₃ u₄ uT

section Restrict

variable {ι : Type uι} {ι' : Type uι'} (ρ : ι' → ι) (hρ : Function.Injective ρ) (T : ι → Type uT)
  [∀ r, TopologicalSpace (T r)] (hu : ∀ r, r ∉ Set.range ρ → Subsingleton (T r) ∧ Nonempty (T r))

/-- The product of the factors off the range of `ρ` is a point. -/
@[instance_reducible] def uniqueOff : Unique (∀ i : {x // ¬ x ∈ Set.range ρ}, T i) where
  default i := (hu i.1 i.2).2.some
  uniq _ := funext fun i => (hu i.1 i.2).1.elim _ _

open Classical in
/-- **Restriction to a subfamily is a homeomorphism when the other factors are points.** -/
def restrictHomeo : (∀ r, T r) ≃ₜ ∀ r', T (ρ r') :=
  letI := uniqueOff ρ T hu
  ((Homeomorph.piEquivPiSubtypeProd (fun x => x ∈ Set.range ρ) T).trans (Homeomorph.prodUnique _ _)).trans
    (Homeomorph.piCongrLeft (Y := fun j : {x // x ∈ Set.range ρ} => T j.1) (Equiv.ofInjective ρ hρ)).symm

theorem restrictHomeo_apply (z : ∀ r, T r) (r' : ι') : restrictHomeo ρ hρ T hu z r' = z (ρ r') := rfl

end Restrict

section Square

variable {ι : Type uι} {ι' : Type uι'} {X : Type u₁} {Y : Type u₂} {X' : ι → Type u₃} {Y' : ι → Type u₄}
  [TopologicalSpace X] [TopologicalSpace Y] [∀ r, TopologicalSpace (X' r)] [∀ r, TopologicalSpace (Y' r)]
  {f : C(X, Y)} {f' : ∀ r, C(X' r, Y' r)}
  (a : ∀ r, C(X, X' r)) (b : ∀ r, C(Y, Y' r)) (hsq : ∀ r, (f' r).comp (a r) = (b r).comp f)

/-- The path fibre of a map between points is a point. -/
theorem pathFiber_point {A : Type u₃} {B : Type u₄} [TopologicalSpace A] [TopologicalSpace B] (g : C(A, B))
    (y : B) (hA : Subsingleton A) (hB : Subsingleton B) (hn : Nonempty A) :
    Subsingleton (pathFiber g y) ∧ Nonempty (pathFiber g y) := by
  have : Subsingleton C(I, B) := ⟨fun γ δ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩
  refine ⟨⟨fun u v => Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))⟩, ?_⟩
  obtain ⟨x⟩ := hn
  exact ⟨⟨(x, ContinuousMap.const _ y), Subsingleton.elim _ _, rfl⟩⟩

/-- **Point factors can be dropped from a product homotopy-cartesian square.** -/
theorem isOrdHomotopyCartesian_pair_iff_sub (ρ : ι' → ι) (hρ : Function.Injective ρ)
    (hu : ∀ r, r ∉ Set.range ρ → Subsingleton (X' r) ∧ Subsingleton (Y' r) ∧ Nonempty (X' r)) :
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian f (StableAdams.ArithmeticFractureSquare.Serre.piMap f') (ContinuousMap.pi a)
        (ContinuousMap.pi b) (pair_square a b hsq) ↔
      StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.IsOrdHomotopyCartesian f (StableAdams.ArithmeticFractureSquare.Serre.piMap fun r' => f' (ρ r'))
        (ContinuousMap.pi fun r' => a (ρ r')) (ContinuousMap.pi fun r' => b (ρ r'))
        (pair_square (fun r' => a (ρ r')) (fun r' => b (ρ r')) (fun r' => hsq (ρ r'))) := by
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isOrdHomotopyCartesian_iff, StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isOrdHomotopyCartesian_iff]
  refine forall_congr' fun y => ?_
  rw [StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical,
    StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison.isWeakHomotopyEquivalence_iff_isCubical, weq_ordDerivedFibreMap_iff_pair a b hsq y,
    weq_ordDerivedFibreMap_iff_pair (fun r' => a (ρ r')) (fun r' => b (ρ r')) (fun r' => hsq (ρ r')) y]
  have hP : ∀ r, r ∉ Set.range ρ →
      Subsingleton (pathFiber (f' r) (b r y)) ∧ Nonempty (pathFiber (f' r) (b r y)) := fun r hr =>
    pathFiber_point (f' r) (b r y) (hu r hr).1 (hu r hr).2.1 (hu r hr).2.2
  have e : ((restrictHomeo ρ hρ (fun r => pathFiber (f' r) (b r y)) hP :
      C(∀ r, pathFiber (f' r) (b r y), ∀ r', pathFiber (f' (ρ r')) (b (ρ r') y))).comp
        (hofibPair a b hsq (fun r => (rfl : b r y = b r y)))) =
      hofibPair (fun r' => a (ρ r')) (fun r' => b (ρ r')) (fun r' => hsq (ρ r'))
        (fun r' => (rfl : b (ρ r') y = b (ρ r') y)) := ContinuousMap.ext fun _ => rfl
  have h1 := isCubicalWeakEquivalence_homeomorph (restrictHomeo ρ hρ (fun r => pathFiber (f' r) (b r y)) hP)
  constructor
  · intro h
    rw [← e]
    exact h1.comp h
  · intro h
    rw [← e] at h
    exact IsCubicalWeakEquivalence.of_comp h1 h

end Square

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
