module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.OneDescent
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.DiagonalBasepoint
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib

@[expose] public section

/-!
# Fundamental groupoids and fundamental groups of simplicial sets

For a simplicial set `K`, its **fundamental groupoid** is `Π₁ K = FreeGroupoid (ho K)`, the
groupoid obtained from the homotopy category by inverting all morphisms (Gabriel–Zisman), and its
**fundamental group** at a vertex `k` is the vertex group `π₁(K, k)` of `Π₁ K` at `k`. This is the
fundamental group of the connected component of `k`; no connectedness is assumed.

`fundamentalGroupoid_map_obj`: the map of fundamental groupoids induced by `f : K ⟶ L` sends the
object of a vertex `k` to the object of the vertex `f k`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace OneDescent

/-- The fundamental groupoid functor `SSet ⥤ Grpd`, `K ↦ FreeGroupoid (ho K)`. -/
abbrev fundamentalGroupoid : SSet.{u} ⥤ Grpd.{u, u} := SSet.hoFunctor ⋙ Grpd.free

/-- The object of the fundamental groupoid given by a vertex. -/
abbrev fgObj (K : SSet.{u}) (k : K _⦋0⦌) : fundamentalGroupoid.obj K :=
  FreeGroupoid.mk (SSet.Truncated.HomotopyCategory.mk k)

/-- The fundamental group of `K` at the vertex `k`: the vertex group of `Π₁ K` at `k`. -/
abbrev FundamentalGroup (K : SSet.{u}) (k : K _⦋0⦌) := fgObj K k ⟶ fgObj K k

lemma fundamentalGroupoid_map_obj {K L : SSet.{u}} (f : K ⟶ L) (k : K _⦋0⦌) :
    (fundamentalGroupoid.map f).obj (fgObj K k) = fgObj L (f.app _ k) := rfl

variable {Ω : Type u} [Field Ω] {X : SimplicialObject Scheme.{u}}
  [∀ n, IsLocallyNoetherian (X.obj n)] [IsSepClosed Ω]
  (hΩ₀ : ∀ p : ℕ, ∀ z : X.obj (op ⦋p⦌), Nonempty ((X.obj (op ⦋p⦌)).residueField z ⟶ CommRingCat.of Ω))
include hΩ₀

end OneDescent

end StableAdams.EtaleHomotopyType
