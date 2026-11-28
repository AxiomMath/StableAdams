module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.PointCoefficient
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.RadialComparison
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Connected.Separation
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Separation.CompletelyRegular
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.ExponentialPullback
import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.HomotopyInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The radial comparison `T ⊂ ℂˣ` on singular bars

The point-set and group statements are the `StableAdams.ArithmeticFractureSquare.Radial` API
(`incl`, `retr`, `retr_incl`, `deformation`, `theta_factor`). For singular bars:
`T` and `ℂˣ` are CGWH groups (`StableAdams.ArithmeticFractureSquare.BarBorel.cgwhMon`, locally compact Hausdorff groups),
`i` is the CGWH-monoid morphism `inclHom`, and its actual singular bar map
`B_sing i = barMap inclHom : diag R_b N_•(*, T) → diag R_b N_•(*, ℂˣ)` is a Kan–Quillen weak
equivalence by singular-bar group homotopy invariance (`r` is a homotopy inverse: `r ∘ i = 1`
and the straight-line deformation `H(s, z) = z((1 - s) + s/|z|)` joins `1` to `i ∘ r`; the
intermediate maps are only maps of spaces). The factorization `θ = i θ_T` of homomorphisms gives,
by functoriality of the nerve, `B_sing θ = B_sing θ_T ≫ B_sing i` for the discrete group
`Gdisc q = F̄_qˣ`.

The singular-bar statement depends on
`StableAdams.ArithmeticFractureSquare.SingularBarInvariance`, which uses
`StableAdams.GammaSpaceHomotopyTheory.Diagonal.diag_weakEquivalence_of_levelwise`.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel StableAdams.ArithmeticFractureSquare.SingularBarInvariance StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Radial

/-- The inclusion `i : T → ℂˣ` as a morphism of CGWH groups. -/
def inclHom : CGWHMon.Hom (cgwhMon Circle) (cgwhMon ℂˣ) := cgwhHom incl continuous_incl

/-- `r ∘ i = 1_T`. -/
theorem retr_comp_incl :
    (⟨retr, continuous_retr⟩ : C(ℂˣ, Circle)).comp ⟨incl, continuous_incl⟩ = ContinuousMap.id _ :=
  ContinuousMap.ext retr_incl

/-- **`B_sing i` is a weak equivalence.** The actual singular bar map of the inclusion
`i : T → ℂˣ` is a Kan–Quillen weak equivalence. -/
theorem isWeakEquivalence_barMap_incl : SSetW.IsWeakEquivalence (barMap inclHom) := by
  refine isWeakEquivalence_barMap inclHom ⟨⟨retr, continuous_retr⟩, ?_, ?_⟩
  · change ((⟨retr, continuous_retr⟩ : C(ℂˣ, Circle)).comp ⟨incl, continuous_incl⟩).Homotopic _
    rw [retr_comp_incl]
    exact ContinuousMap.Homotopic.refl _
  · exact ⟨deformation.toHomotopy.symm⟩

/-- The Teichmüller character `θ : F̄_qˣ → ℂˣ` on the discrete group, as a CGWH-group morphism. -/
def thetaHom {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) :
    CGWHMon.Hom (cgwhMon (Gdisc q)) (cgwhMon ℂˣ) :=
  cgwhHom E.teich continuous_of_discreteTopology

/-- Its circle factor `θ_T : F̄_qˣ → T`, as a CGWH-group morphism. -/
def thetaTHom {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) :
    CGWHMon.Hom (cgwhMon (Gdisc q)) (cgwhMon Circle) :=
  cgwhHom E.thetaT continuous_of_discreteTopology

/-- Functoriality of the nerve applied to `θ = i θ_T`: `B_sing θ = B_sing θ_T ≫ B_sing i`. -/
theorem barMap_theta_factor {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) :
    barMap (thetaHom E) = barMap (thetaTHom E) ≫ barMap inclHom := by
  rw [← barMap_comp]
  have : thetaHom E = (thetaTHom E).comp inclHom := by
    simp only [thetaHom, thetaTHom, inclHom, cgwhHom, CGWHMon.Hom.comp]
    congr 1
    exact theta_factor E
  rw [this]

end StableAdams.ArithmeticFractureSquare.Radial
