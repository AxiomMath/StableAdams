module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.MatchingFaceLift
public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.RepresentableCochains
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Hypercover.MatchingObjectEtale
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic

@[expose] public section

/-!
# Objects of `Sch/X` étale over `X` as objects of the small étale site

`etaleObj T hT`: an object `T` of `Sch/X` whose structure map is étale, as an object of `X.Etale`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

variable {X : Scheme.{u}}

variable (W : SimplicialObject (Over X)) (hW : ∀ k, Etale (W.obj k).hom)

/-- An object of `Sch/X` étale over `X`, as an object of `X.Etale`. -/
abbrev etaleObj (T : Over X) (hT : Etale T.hom) : X.Etale :=
  { toComma := T, prop := hT }

end SheafCech

end StableAdams.EtaleHomotopyType
