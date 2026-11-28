module

public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.HomotopyFiberCriterion
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Realization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Loops from a homotopy cartesian square with contractible corner

Let

```
A --a--> Y
|p       |q
Z --f--> D
```

be a strict square of spaces which is homotopy cartesian in the ordinary sense
(`RestrictedEndRoofComparison.IsOrdHomotopyCartesian`), with `Z` a single point mapping to `d₀`, and `Y` weakly
contractible (some point inclusion `u : X₀ → Y` of a one-point space is a weak homotopy
equivalence, with `q (u y₀) = d₀`). If `H : A × I → Y` is a homotopy from the constant map at
`u y₀` to `a`, then the loop map `x ↦ (t ↦ q (H (x, t)))`, `A → Ω_{d₀} D`, is a weak homotopy
equivalence (`isWeakHomotopyEquivalence_loop`).

Proof: the comparison `A → Z ×ʰ_D Y` (weak by hypothesis) is homotopic to the composite of the
loop map with `Ω_{d₀} D ≅ Z ×_D M_{q u} → Z ×_D M_q`; the second map is the base change of the
weak equivalence of mapping-path spaces induced by `u` (`RestrictedEndRoofComparison.isWeakHomotopyEquivalence_pbMap`).
-/

open scoped unitInterval Topology
open StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre

namespace StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification

open StableAdams.GammaSpaceHomotopyTheory.RestrictedEndRoofComparison

section LoopTop

variable {A Z X₀ Y D : Type*} [TopologicalSpace A] [TopologicalSpace Z] [TopologicalSpace X₀]
  [TopologicalSpace Y] [TopologicalSpace D]

/-- Based loops at `d₀` as the strict pullback `Z ×_D M_{q u}` over a one-point `Z`, `X₀`. -/
noncomputable def loopPbHomeo (q : C(Y, D)) (f : C(Z, D)) [Subsingleton Z] (z₀ : Z)
    [Subsingleton X₀] (y₀ : X₀) (u : C(X₀, Y)) {d₀ : D} (hf : f z₀ = d₀) (hqu : q (u y₀) = d₀) :
    Path d₀ d₀ ≃ₜ hPb f (q.comp u) where
  toFun ω := ⟨(z₀, ⟨(y₀, ω.toContinuousMap), by
      show ω 0 = q (u y₀)
      rw [ω.source, hqu]⟩), by
      show f z₀ = ω 1
      rw [ω.target, hf]⟩
  invFun m :=
    { toContinuousMap := m.1.2.1.2
      source' := by
        have h : m.1.2.1.2 0 = q (u m.1.2.1.1) := m.1.2.2
        rw [Subsingleton.elim m.1.2.1.1 y₀] at h
        exact h.trans hqu
      target' := by
        have h : f m.1.1 = m.1.2.1.2 1 := m.2
        rw [Subsingleton.elim m.1.1 z₀] at h
        exact h.symm.trans hf }
  left_inv ω := by ext; rfl
  right_inv m := by
    refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) ?_)
    exact mappingPath_ext (Subsingleton.elim _ _) fun _ => rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_const.prodMk
      (Continuous.subtype_mk (continuous_const.prodMk continuous_induced_dom) _)) _
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))

/-- **Loops from a homotopy cartesian square with a weakly contractible corner.** -/
theorem isWeakHomotopyEquivalence_loop (p : C(A, Z)) (q : C(Y, D)) (a : C(A, Y)) (f : C(Z, D))
    (w : q.comp a = f.comp p) (hHC : IsOrdHomotopyCartesian p q a f w) [Subsingleton Z]
    (z₀ : Z) [Subsingleton X₀] (y₀ : X₀) (u : C(X₀, Y)) (hu : IsWeakHomotopyEquivalence u)
    {d₀ : D} (hf : f z₀ = d₀) (hqu : q (u y₀) = d₀) (H : C(A × I, Y))
    (h0 : ∀ x, H (x, 0) = u y₀) (h1 : ∀ x, H (x, 1) = a x) (L : C(A, Path d₀ d₀))
    (hL : ∀ x t, L x t = q (H (x, t))) : IsWeakHomotopyEquivalence L := by
  set qu := q.comp u
  let φ : C(hPb f qu, hPb f q) :=
    pbMap f (mpMap qu q u rfl) (endpointMap_comp_mpMap qu q u rfl)
  have hφ : IsWeakHomotopyEquivalence φ :=
    isWeakHomotopyEquivalence_pbMap f (isSerreFibration_endpointMap qu)
      (isSerreFibration_endpointMap q) _ _ (isWeakHomotopyEquivalence_mpMap qu q u rfl hu)
  let e := loopPbHomeo q f z₀ y₀ u hf hqu
  let Φ : C(Path d₀ d₀, hPb f q) := φ.comp (e : C(Path d₀ d₀, hPb f qu))
  have hΦ : IsWeakHomotopyEquivalence Φ := hφ.comp (IsWeakHomotopyEquivalence.of_homeomorph e)
  -- the homotopy from the comparison to `Φ ∘ L`
  let M : C(I × A, mappingPath q) :=
    mappingPathMk q ⟨fun z => H (z.2, σ z.1), by fun_prop⟩
      ⟨fun z => q (H (z.1.2, projI (1 - (z.1.1 : ℝ) + z.1.1 * z.2))), by
        refine q.continuous.comp (H.continuous.comp (Continuous.prodMk (by fun_prop) ?_))
        exact continuous_projI.comp (by fun_prop)⟩
      fun z => by
        show q (H (z.2, projI (1 - (z.1 : ℝ) + z.1 * ((0 : I) : ℝ)))) = q (H (z.2, σ z.1))
        congr 3
        exact projI_eq (by simp)
  have hM1 : ∀ z : I × A, (M z).1.2 1 = q (a z.2) := fun z => by
    show q (H (z.2, projI (1 - (z.1 : ℝ) + z.1 * ((1 : I) : ℝ)))) = _
    rw [projI_eq (t := 1) (by simp), h1]
  let K : C(I × A, hPb f q) :=
    ⟨fun z => ⟨(p z.2, M z), by
        show f (p z.2) = (M z).1.2 1
        rw [hM1]
        exact (congrArg (fun g : C(A, D) => g z.2) w).symm⟩, by
      refine Continuous.subtype_mk (Continuous.prodMk (p.continuous.comp continuous_snd)
        M.continuous) _⟩
  have hK : (ordComparison p q a f w).Homotopic (Φ.comp L) :=
    ⟨{ toContinuousMap := K
       map_zero_left := fun x => by
        refine Subtype.ext (Prod.ext rfl (mappingPath_ext ?_ fun s => ?_))
        · show H (x, σ 0) = a x
          rw [unitInterval.symm_zero, h1]
        · show q (H (x, projI (1 - ((0 : I) : ℝ) + ((0 : I) : ℝ) * s))) = q (a x)
          rw [projI_eq (t := 1) (by simp), h1]
       map_one_left := fun x => by
        refine Subtype.ext (Prod.ext (Subsingleton.elim _ _) (mappingPath_ext ?_ fun s => ?_))
        · show H (x, σ 1) = u y₀
          rw [unitInterval.symm_one, h0]
        · show q (H (x, projI (1 - ((1 : I) : ℝ) + ((1 : I) : ℝ) * s))) = L x s
          rw [hL, projI_eq (t := s) (by simp)] }⟩
  exact (IsWeakHomotopyEquivalence.comp_iff_left hΦ).1
    (IsWeakHomotopyEquivalence.of_homotopic hK hHC)

end LoopTop

end StableAdams.GammaSpaceHomotopyTheory.SegalSpectrification
