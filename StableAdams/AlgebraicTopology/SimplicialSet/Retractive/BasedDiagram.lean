module

public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Topology.Category.TopCat.Basic
public import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Topology
noncomputable section
namespace StableAdams.RetractiveCofiber.OrdinaryFibreBar

variable (J : Type) [PartialOrder J]

structure BasedDiagram where
  space : J ⥤ TopCat.{0}
  point : ∀ j, space.obj j
  point_map : ∀ {i j} (f : i ⟶ j), space.map f (point i) = point j

variable {J} (D : BasedDiagram J)

end StableAdams.RetractiveCofiber.OrdinaryFibreBar
