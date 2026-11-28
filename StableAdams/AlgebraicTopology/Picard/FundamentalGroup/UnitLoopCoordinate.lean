module

public import StableAdams.AlgebraicTopology.Quasicategory.HomotopyCategory.LoopClass
public import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.LoopEdge.PrismConjugation
public import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.LoopEdge
import StableAdams.AlgebraicTopology.Picard.FundamentalGroup.PrismConjugation
import StableAdams.AlgebraicTopology.Quasicategory.Cocartesian.MappingSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The original-core unit-loop coordinate of the Picard dictionary

`K = invertibleCore p hm` is the core of the full subquasicategory `invertibleFull p hm` of the original
fibre `F = fib p (vtx 1)` on the invertible objects. Write `h₂F` for its edge-quotient category and
`[x] := mk x` for a vertex. (The quasicategory structure of `F` is the Prop `fibQ p hm`, carried as an
instance argument.)

* **`unitLoopCoordinate x : π₀ (LMap x x) ≃* Aut [x]`**, `[σ] ↦ cls σ`: the actual self-map
  classes of `x` in `h₂F`. It respects the composition order with no opposite (`[g] * [f]` = first `f`,
  then `g`; Mathlib `Aut`: `g * f = f ≪≫ g`). Through `Aut.unitsEndEquivAut`, its values are exactly
  the units of the self-map monoid `End [x]` (`unitLoopUnits`).
* **`zeroLoopAut x : π₁(|Z|, u₀ x) ≃* Aut [x]`** = `picardLoopEdgeEquiv⁻¹` followed by the
  coordinate (`zeroLoopAut_picard`).
* **`zeroLoopAut_conj`**: the comma-path transport `cong_{P(u₀ e)}` along an exact edge
  `e : x → y` of `K` is conjugation by the class `cls e : [x] ≅ [y]` (`edgeIsoF`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.PicardFundamentalGroup

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory RealizationPiZero StableAdams.PicardGammaSpace
  StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

variable {E : SSet.{u}} (p : E ⟶ CoCart.NFin.{u}) (hm : CoCart.IsSymMonPresentation p)

include hm in
/-- The quasicategory structure of the original fibre. -/
theorem fibQ : (InvertibleFiberCore.presentationFibre p).Quasicategory := by
  let := hm.1.1
  rw [InvertibleFiberCore.presentationFibre, KanFib.fib_eq]
  exact Span.fib_quasicategory p (CoCart.vtx 1)

section Coordinate

variable [(InvertibleFiberCore.presentationFibre p).Quasicategory]

/-- The vertex `[x]` of `h₂F` of an original-core vertex. -/
abbrev vF (x : (K p hm) _⦋0⦌) : h2 (InvertibleFiberCore.presentationFibre p) :=
  Truncated.HomotopyCategory₂.mk
    ((coreIncl (S := InvertibleFiberCore.invertibleFull p hm)).app _ x)

/-- **The unit-loop coordinate** `π₀ (LMap x x) ≃* Aut [x]`. -/
def unitLoopCoordinate (x : (K p hm) _⦋0⦌) : (Core.LMap x x).π₀ ≃* Aut (vF p hm x) :=
  coreLoopMulEquiv (FullCore.isFull_full _) x

theorem unitLoopCoordinate_mk_hom (x : (K p hm) _⦋0⦌) (σ : (Core.LMap x x) _⦋0⦌) :
    (unitLoopCoordinate p hm x (π₀.mk σ)).asIso.hom =
      cls (loopEdgeX (coreIncl (S := InvertibleFiberCore.invertibleFull p hm)) x σ) := rfl

/-- The coordinate with values in the units of the self-map monoid `End [x]`. -/
def unitLoopUnits (x : (K p hm) _⦋0⦌) : (Core.LMap x x).π₀ ≃* (End (vF p hm x))ˣ :=
  (unitLoopCoordinate p hm x).trans (Aut.unitsEndEquivAut _).symm

theorem unitLoopUnits_mk_val (x : (K p hm) _⦋0⦌) (σ : (Core.LMap x x) _⦋0⦌) :
    ((unitLoopUnits p hm x (π₀.mk σ) : (End (vF p hm x))ˣ) : End (vF p hm x)) =
      .of (cls (loopEdgeX (coreIncl (S := InvertibleFiberCore.invertibleFull p hm)) x σ)) := rfl

/-- **The zero-space coordinate** `π₁(|Z|, u₀ x) ≃* Aut [x]`. -/
def zeroLoopAut (x : (K p hm) _⦋0⦌) :
    FundamentalGroup |Z p hm| (vertex ((u₀ p hm).app _ x)) ≃* Aut (vF p hm x) :=
  (picardLoopEdgeEquiv p hm x).symm.trans (unitLoopCoordinate p hm x)

theorem zeroLoopAut_picard (x : (K p hm) _⦋0⦌) (a : (Core.LMap x x).π₀) :
    zeroLoopAut p hm x (picardLoopEdgeEquiv p hm x a) = unitLoopCoordinate p hm x a := by
  simp only [zeroLoopAut, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]

/-- The class `cls e : [x] ≅ [y]` of an exact edge of `K`. -/
abbrev edgeIsoF {x y : (K p hm) _⦋0⦌} (e : (K p hm) _⦋1⦌) (he₀ : (K p hm).δ 1 e = x)
    (he₁ : (K p hm).δ 0 e = y) : vF p hm x ≅ vF p hm y :=
  coreEdgeIso (FullCore.isFull_full _) e he₀ he₁

/-- The comma-path transport along an exact edge `e` of `K`. -/
abbrev congPath {x y : (K p hm) _⦋0⦌} (e : (K p hm) _⦋1⦌) (he₀ : (K p hm).δ 1 e = x)
    (he₁ : (K p hm).δ 0 e = y) :
    FundamentalGroup |Z p hm| (vertex ((u₀ p hm).app _ x)) ≃*
      FundamentalGroup |Z p hm| (vertex ((u₀ p hm).app _ y)) :=
  FundamentalGroup.fundamentalGroupMulEquivOfPath
    (edgePath ((u₀ p hm).app _ e)
      (edge_vtx₀ _ ((map_δ _ _ _).trans (congrArg _ he₀)))
      (edge_vtx₁ _ ((map_δ _ _ _).trans (congrArg _ he₁))))

/-- **Comma-path formula**: transport along an exact edge is conjugation by its class. -/
theorem zeroLoopAut_conj {x y : (K p hm) _⦋0⦌} (e : (K p hm) _⦋1⦌) (he₀ : (K p hm).δ 1 e = x)
    (he₁ : (K p hm).δ 0 e = y) (γ : FundamentalGroup |Z p hm| (vertex ((u₀ p hm).app _ x))) :
    zeroLoopAut p hm y (congPath p hm e he₀ he₁ γ) =
      (edgeIsoF p hm e he₀ he₁).conjAut (zeroLoopAut p hm x γ) := by
  obtain ⟨a, rfl⟩ := (picardLoopEdgeEquiv p hm x).surjective γ
  obtain ⟨l₀, rfl⟩ := π₀.mk_surjective a
  obtain ⟨l₁, τ₁, τ₂, h₁, h₂, h₃, h₄, h₅⟩ := exists_prism l₀ e he₀ he₁
  rw [← picardLoopEdge_conj_of_prism p hm l₀ l₁ e he₀ he₁ τ₁ τ₂ h₁ h₂ h₃ h₄ h₅,
    zeroLoopAut_picard, zeroLoopAut_picard]
  exact coreLoop_conj_of_prism (FullCore.isFull_full _) l₀ l₁ e he₀ he₁ τ₁ τ₂ h₁ h₂ h₃ h₄ h₅

end Coordinate

end StableAdams.PicardFundamentalGroup
