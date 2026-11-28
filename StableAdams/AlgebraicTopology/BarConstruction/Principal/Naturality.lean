module

public import StableAdams.AlgebraicTopology.BarConstruction.Principal.Charts

@[expose] public section

/-!
# Equivariant maps of principal bundles

An equivariant map of principal bundles, including a change of group (`PrincipalBundle.Hom`), is a
continuous homomorphism `φ : H →* H'`, a continuous `Φ : E → E'` with `Φ(e h) = Φ(e) φ(h)`, and a
continuous base map `f : B → B'` with `π' Φ = f π`.
-/

open CategoryTheory Topology StableAdams.SectionedFibrationClassification
open scoped Simplicial

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Bar

namespace PrincipalBundle

variable {E B H E' B' H' E'' B'' H'' : Type u} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace H] [Group H] [TopologicalSpace E'] [TopologicalSpace B'] [TopologicalSpace H']
  [Group H'] [TopologicalSpace E''] [TopologicalSpace B''] [TopologicalSpace H''] [Group H'']

/-- **An equivariant map of principal bundles**, allowing a change of group. -/
structure Hom (P : PrincipalBundle E B H) (P' : PrincipalBundle E' B' H') where
  /-- The change of group. -/
  φ : H →* H'
  continuous_φ : Continuous φ
  /-- The map of total spaces. -/
  Φ : C(E, E')
  /-- The base map. -/
  f : C(B, B')
  Φ_act : ∀ e h, Φ (P.α.act e h) = P'.α.act (Φ e) (φ h)
  π_Φ : ∀ e, P'.π (Φ e) = f (P.π e)

variable {P : PrincipalBundle E B H} {P' : PrincipalBundle E' B' H'}
  {P'' : PrincipalBundle E'' B'' H''}

end PrincipalBundle

end StableAdams.ArithmeticFractureSquare.Bar
