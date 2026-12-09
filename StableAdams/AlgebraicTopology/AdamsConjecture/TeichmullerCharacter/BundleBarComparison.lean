module

public import StableAdams.Topology.Homotopy.MappingPathSpace.ContractedSerrePullback
public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.PrincipalBundles
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The torus universal bundle and its bar comparison

The natural analytic bundle comparison with explicit model, for an arbitrary character
`θ : G → T` of a discrete group and at the fixed Teichmüller
character `θ_T : G_disc → T`:

* the discrete principal cover `E^M G → B^M G` with converted right action (`bundleEM`) and the
  analytic `E_T → B_T` with the same convention (`bundleET`), whose principal charts are the
  actual local trivializations `chart i` over `U_i`;
* `E_T` is contractible and the cover `U_i` is numerable (explicit locally finite partition of
  unity subordinate to `U_i`); `B_T` has the explicit `ℂP^∞` CW structure (`cwComplex`, one cell
  in each even dimension, `N`-th stage the image of the top cell of `ℂP^N`);
* `Φ_θ` is `θ`-equivariant and induces `f = B^M θ`; the natural bundle/bar zigzags identify `f`
  with `L_b B_sing θ`;
* the specified shift contraction `c` of `E_T` ending at `e₀` (`shiftContraction`, with its
  formulas on both halves);
* for the strict pullback `P = f^*E_T = {(b, u) : f b = π u}`, the map
  `κ (b, u) = (b, t ↦ π (c (u, t)))` to the actual mapping-path fiber
  `F_f = {(b, γ) : γ 0 = f b, γ 1 = π e₀}` (compact-open topology) is continuous and a weak
  homotopy equivalence, by the Serre comparison theorem applied to `π`, which is a Serre
  fibration by its actual local trivializations (no Serre-to-Hurewicz implication); strictly
  natural in maps over `B_T`;
* the bases `B^M G` and `B_T` are path connected.

No CW type of `F_f` is inferred here.
-/

open Topology StableAdams.SectionedFibrationClassification StableAdams.ArithmeticFractureSquare.CompactTest MulOpposite
open StableAdams.ArithmeticFractureSquare.Bar StableAdams.ArithmeticFractureSquare.BarBorel StableAdams.ArithmeticFractureSquare.CircleJoin StableAdams.ArithmeticFractureSquare.Serre
  StableAdams.ArithmeticFractureSquare.PathModels
open scoped unitInterval

set_option linter.unusedSectionVars false

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.TeichBar

/-- **The specified shift contraction** `c : E_T × I → E_T`, `c (u, s) = contraction (s, u)`,
ending at `e₀`. -/
def shiftContraction : SerreContraction ET where
  e₀ := e₀
  c := ⟨fun p => contraction (p.2, p.1), contraction.continuous.comp continuous_swap⟩
  c_zero u := contraction.apply_zero u
  c_one u := contraction.apply_one u

theorem shiftContraction_apply (u : ET) (s : I) : shiftContraction.c (u, s) = contraction (s, u) :=
  rfl

instance : PathConnectedSpace ET := inferInstance

instance pathConnectedSpace_BT : PathConnectedSpace BT :=
  (isQuotientMap_π.surjective).pathConnectedSpace continuous_π

instance pathConnectedSpace_BM (G : Type) [Group G] [TopologicalSpace G] [DiscreteTopology G] :
    PathConnectedSpace (BM G) :=
  ((isQuotientMap_πM (D := G)).surjective).pathConnectedSpace continuous_πM

variable {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]

/-- `f = B^M θ` as a bundled continuous map. -/
abbrev fθ (θ : G →* Circle) : C(BM G, BT) := (homPhi θ).f

end StableAdams.ArithmeticFractureSquare.TeichBar
