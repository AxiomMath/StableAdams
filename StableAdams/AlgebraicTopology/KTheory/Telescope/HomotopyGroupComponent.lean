module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyDirectSum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher homotopy groups of the telescope are those of `BU_st`

* **`bijective_pi_fibreIncl`**: for a continuous map `f : X → D` to a discrete space, the fibre inclusion
  `{f = d} → X` is bijective on `π_{n+1}` at every point. Cubes, and cubes times the interval, are connected, so
  loops and their homotopies rel boundary never leave the fibre of the base point;
* **`bijective_pi_ofStable`**: for every virtual rank `z` and every `n`, the component inclusion
  `ofStableC z : BU_st → Tel` is bijective on `π_{n+1}` at every base point (fibre inclusion composed with the
  homeomorphism `fibreStableHomeo z`, `IsWeakHomotopyEquivalence.of_homeomorph`).

Hence `π_{n+1}(Tel, x) ≅ π_{n+1}(BU_st) = colim_m π_{n+1}(G∞(m))` at every point of every
component.
-/

noncomputable section

open Set Topology Function
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

section General

variable {X D : Type} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D] (f : C(X, D)) (d : D)

theorem const_on_preconnected {K : Type} [TopologicalSpace K] [PreconnectedSpace K] (γ : C(K, X)) (a b : K) :
    f (γ a) = f (γ b) :=
  PreconnectedSpace.constant inferInstance (f.continuous.comp γ.continuous)

/-- **Fibre inclusions over a discrete space are bijective on all higher homotopy groups.** -/
theorem bijective_pi_fibreIncl (n : ℕ) (p : Fibre f d) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (n + 1)) (fibreInclC f d) p) := by
  let t0 : I^ Fin (n + 1) := fun _ => 0
  have ht0 : t0 ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
  constructor
  · intro a b hab
    induction a using Quotient.inductionOn with | h δ => ?_
    induction b using Quotient.inductionOn with | h δ' => ?_
    rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk] at hab
    obtain ⟨F⟩ := Quotient.exact hab
    have hF : ∀ q, f (F q) = d := fun q =>
      (const_on_preconnected f F.toHomotopy.toContinuousMap q (0, t0)).trans
        ((congrArg f (F.apply_zero t0)).trans (δ t0).2)
    exact Quotient.sound ⟨{
      toFun := fun q => ⟨F q, hF q⟩
      continuous_toFun := F.toHomotopy.toContinuousMap.continuous.subtype_mk _
      map_zero_left := fun t => Subtype.ext (F.apply_zero t)
      map_one_left := fun t => Subtype.ext (F.apply_one t)
      prop' := fun s t ht => Subtype.ext (F.prop' s t ht) }⟩
  · intro a
    induction a using Quotient.inductionOn with | h γ => ?_
    have hγ : ∀ t, f (γ t) = d := fun t =>
      (const_on_preconnected f γ.1 t t0).trans ((congrArg f (GenLoop.boundary γ t0 ht0)).trans p.2)
    refine ⟨Quotient.mk _ ⟨⟨fun t => ⟨γ t, hγ t⟩, γ.1.continuous.subtype_mk _⟩,
      fun t ht => Subtype.ext (GenLoop.boundary γ t ht)⟩, ?_⟩
    rw [StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_mk]
    exact congrArg _ (Subtype.ext (ContinuousMap.ext fun _ => rfl))

end General

/-- **The component inclusion `BU_st → Tel` is bijective on every higher homotopy group.** -/
theorem bijective_pi_ofStable (z : ℤ) (n : ℕ) (b : BUst) :
    Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin (n + 1)) (ofStableC z) b) := by
  rw [← fibreIncl_comp_symm, StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap_comp]
  exact (bijective_pi_fibreIncl vrankC z n _).comp
    ((StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.of_homeomorph (fibreStableHomeo z).symm).2 n b)

end StableAdams.ConnectiveComplexKTheory.KGeom
