module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.NatTransComparison
public import StableAdams.Topology.Category.CGWH.MappingSpace.CompactParameter
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The lifting problem for `ρ`: the inductive invariant, degrees `≤ 1`, and latching values

Fix a disk-boundary lifting problem `g : ∂I^m → Nat_k(F, E)`, `h : I^m → Nat_k(F, K)`,
`h|∂ = ρ g`. `RGood k L` says that the family `L_S : F(S) × I^m → E(S)` agrees with `g` on
`F(S) × ∂I^m`, lies over `h`, and is natural for every rigid map, for objects of degree `≤ k`, and is
given by the `K`-coordinates in degree `≤ 1` (`rgood_one`).

For `S` of degree `k + 1`, `latF j` is the latching value through `F(S \ {j})`;
`latF_wd`: the values through two coordinates agree (`S \ {j, j'}`); `latF_bdry`: they agree with `g`
on the boundary.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ArithmeticFractureSquare.Serre
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}} [∀ S, IsGeneratedBy tests.{u} (E.obj S)]

instance (m : ℕ) : CompactSpace (cubeBoundary m) :=
  isCompact_iff_compactSpace.1 (isClosed_cubeBoundary m).isCompact

section Inv

variable {m : ℕ} (g : C(cubeBoundary m, NE Yf E)) (h : C(Cube m, NE Yf (Kfun E)))

/-- **The inductive invariant.** -/
def RGood (k : ℕ) (L : ∀ S : Rig n, C(Fobj Yf S × Cube m, E.obj S)) : Prop :=
  (∀ S, RigidSubset.deg S ≤ 1 → ∀ x t, L S (x, t) = lowVal S (subset_refl _) (kt ((nat (h t)).1 S x))) ∧
  (∀ S, RigidSubset.deg S ≤ k → ∀ x (s : cubeBoundary m), L S (x, s) = (nat (g s)).1 S x) ∧
  (∀ S, RigidSubset.deg S ≤ k → ∀ x t, rmap E S (L S (x, t)) = (nat (h t)).1 S x) ∧
  (∀ (S T : Rig n) (f : S ⟶ T), RigidSubset.deg S ≤ k → RigidSubset.deg T ≤ k → ∀ x t,
    E.map f (L S (x, t)) = L T (Fmap Yf f x, t))

variable {g h}

theorem hgh_apply (hgh : ∀ s : cubeBoundary m, h s = rhoK Yf E (g s)) (s : cubeBoundary m) (S : Rig n)
    (x : Fobj Yf S) : (nat (h s)).1 S x = rmap E S ((nat (g s)).1 S x) := by
  rw [hgh s]; rfl

/-- The `K`-coordinates as a joint map. -/
def hC (h : C(Cube m, NE Yf (Kfun E))) (S : Rig n) : C(Fobj Yf S × Cube m, Kobj E S) :=
  jointOf ((restr Yf (Kfun E) S).comp h)

theorem hC_apply (S : Rig n) (x : Fobj Yf S) (t : Cube m) : hC h S (x, t) = (nat (h t)).1 S x := rfl

/-- The degree-`≤ 1` family. -/
def L0 (h : C(Cube m, NE Yf (Kfun E))) (S : Rig n) : C(Fobj Yf S × Cube m, E.obj S) :=
  ⟨fun q => lowVal S (subset_refl _) (kt (hC h S q)),
    (continuous_lowVal S _).comp (WithGeneratedByTopology.continuous_equiv.comp (hC h S).continuous)⟩

theorem rgood_one (hgh : ∀ s : cubeBoundary m, h s = rhoK Yf E (g s)) : RGood g h 1 (L0 h) := by
  refine ⟨fun S _ x t => rfl, fun S hS x s => ?_, fun S hS x t => ?_, fun S T f hS hT x t => ?_⟩
  · show lowVal S _ (kt ((nat (h s)).1 S x)) = _
    rw [hgh_apply hgh s S x, kt_rmap, lowVal_self hS]
  · show WithGeneratedByTopology.equiv.symm (rSet E S (lowVal S _ (kt ((nat (h t)).1 S x)))) = _
    rw [rSet_lowVal hS]; rfl
  · show E.map f (lowVal S _ (kt ((nat (h t)).1 S x))) = lowVal T _ (kt ((nat (h t)).1 T (Fmap Yf f x)))
    rw [lowVal_natural hS hT, ← nat_natural (h t) f x]
    rfl

end Inv

end StableAdams.ConnectiveComplexKTheory.Principalization
