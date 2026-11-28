module

public import StableAdams.Topology.Sheaves.Leray.FlasquePushforward
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
public import StableAdams.Topology.Sheaves.SingularCohomology.CochainSheafExact

@[expose] public section

/-!
# Local vanishing of higher direct images in singular cohomology

For a continuous map `f : X ⟶ Y`, `LocVanish f k n` says that the presheaf
`V ↦ H^{n+1}(Sing f⁻¹V; k)` vanishes stalkwise: for every open `V ⊆ Y` and `y ∈ V`, every class on `f⁻¹V`
dies on `f⁻¹W` for some open `y ∈ W ⊆ V`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

variable {X Y : TopCat.{u}} (f : X ⟶ Y) (k : Type u) [Field k]

/-- **Stalkwise vanishing of `R^{n+1} f_* k`**: every degree-`(n+1)` singular class on a preimage `f⁻¹V` dies on
the preimage of some smaller open around any given point of `V`. -/
def LocVanish (n : ℕ) : Prop :=
  ∀ (V : Opens Y) (y : Y), y ∈ V → ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of ((Opens.map f).obj V))) (n + 1),
    ∃ (W : Opens Y) (h : W ≤ V), y ∈ W ∧
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp ((Opens.map f).map (homOfLE h)))) (n + 1) c = 0

variable (hX : OpensParaNormal X)

variable (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
