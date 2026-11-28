module

public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.Naturality
public import StableAdams.AlgebraicTopology.Picard.Spectrum.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Picard original-core / zero-space loop-edge dictionary

Fix `E : SSet.{u}`, `p : E ⟶ CoCart.NFin.{u}`, `hm : CoCart.IsSymMonPresentation p`,
`K := invertibleCore p hm`, `Z := (spectrum p hm).E 0` (underlying simplicial set) and
`u₀ := invertibleCoreToZero p hm : K ⟶ Z`. For a vertex `x` of `K`, `xZ := u₀ x`.

* **`invertibleCorePiOneEquiv p hm x : FundamentalGroup |K| (vertex x) ≃* FundamentalGroup |Z| (vertex xZ)`**:
  its underlying function is literally `FundamentalGroup.mapOfEq |u₀|` at the actual vertex
  naturality equation (`invertibleCorePiOneEquiv_apply`); bijectivity is `invertibleCoreToZero_weak`.
* **`picardLoopEdgeEquiv p hm x : π₀ (LMap x x) ≃* FundamentalGroup |Z| (vertex xZ)`**, the
  composite with `leftMappingLoopEquiv` (edge-composition group law on the source), and
  **`picardLoopEdgeEquiv_mk`**: the class of a loop edge `g` goes to the positive edge loop of the
  literal edge `u₀(g)` of `Z` (`= [realize(g ≫ u₀)]`), with no inversion.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory RealizationPiZero StableAdams.PicardGammaSpace

/-! ### The loop-edge dictionary -/

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

/-- The original invertible core `K`. -/
abbrev K := InvertibleFiberCore.invertibleCore p hm

/-- The underlying simplicial set `Z` of the zero space of the Picard spectrum. -/
abbrev Z := PtSSet.toSSet.obj ((PicardSpectrum.spectrum p hm).E 0)

/-- The actual comparison `u₀ = invertibleCoreToZero : K ⟶ Z`. -/
abbrev u₀ : K p hm ⟶ Z p hm := PicardSpectrum.invertibleCoreToZero p hm

instance kanK : KanComplex (K p hm) := InvertibleFiberCore.invertibleCore_kan p hm

instance kanZ : KanComplex (Z p hm) := PicardSpectrum.spectrum_kan p hm 0

variable (x : (K p hm) _⦋0⦌)

/-- **`invertibleCorePiOneEquiv`**: the π₁ isomorphism of `|invertibleCoreToZero|` at the literal vertex. -/
def invertibleCorePiOneEquiv :
    FundamentalGroup |K p hm| (vertex x) ≃* FundamentalGroup |Z p hm| (vertex ((u₀ p hm).app _ x)) :=
  piOneMulEquivOfWeak (u₀ p hm) x (PicardSpectrum.invertibleCoreToZero_weak p hm)

@[simp] theorem invertibleCorePiOneEquiv_apply (γ : FundamentalGroup |K p hm| (vertex x)) :
    invertibleCorePiOneEquiv p hm x γ =
      FundamentalGroup.mapOfEq (SSet.toTop.map (u₀ p hm)).hom (vertex_app (u₀ p hm) x) γ := rfl

/-- **`picardLoopEdgeEquiv`**: `π₀ (LMap x x) ≃* π₁(|Z|, xZ)`. -/
def picardLoopEdgeEquiv :
    (Core.LMap x x).π₀ ≃* FundamentalGroup |Z p hm| (vertex ((u₀ p hm).app _ x)) :=
  (leftMappingLoopEquiv x).trans (invertibleCorePiOneEquiv p hm x)

/-- **The positive edge formula**: `[g] ↦ [realize(u₀ g)]`. -/
@[simp] theorem picardLoopEdgeEquiv_mk (s : (Core.LMap x x) _⦋0⦌) :
    picardLoopEdgeEquiv p hm x (π₀.mk s) = edgeLoop _ (pushLoop (u₀ p hm) x s) := by
  change invertibleCorePiOneEquiv p hm x (leftMappingLoopEquiv x (π₀.mk s)) = _
  rw [leftMappingLoopEquiv_mk, invertibleCorePiOneEquiv_apply, edgeLoop_natural]

end StableAdams.PicardFundamentalGroup
