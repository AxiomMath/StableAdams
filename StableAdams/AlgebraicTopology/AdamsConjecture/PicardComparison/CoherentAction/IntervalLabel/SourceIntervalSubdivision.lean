module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.SourceInterval
public import StableAdams.AlgebraicTopology.SimplicialNerve.Prism.FreeChain.CutParameter
public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.CoherentAction.IntervalLabel.FirstVertex
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.ContData

noncomputable section
namespace StableAdams.EvenPicardSpectrum.MayRectification
variable (X : PtSSet.{1}) (k : ℕ) {n q : ℕ}
    (c : ComposableArrows (simplexCategoryOf (selfEqRankSing X k)) n)

/-- Read the chosen flag vertices directly in the starting simplex. -/
def nativeMayRankFirstOperatorFrom (a : Fin (n+1)) (τ : ⦋q⦌ ⟶ ⦋n⦌)
    (ha : ∀ j, a ≤ τ.toOrderHom j) : ⦋q⦌ ⟶ (c.obj a).objDown.1.unop :=
  mayCotensorCutParameter (mayCotensorDimensionChain c) a
    ⟨fun j => ⟨τ.toOrderHom j, ha j⟩, fun _ _ h => τ.toOrderHom.monotone h⟩

theorem nativeMayRankFirstOperatorFrom_comp (a : Fin (n+1)) (τ : ⦋q⦌ ⟶ ⦋n⦌) (ha : ∀ j, a ≤ τ.toOrderHom j) :
    nativeMayRankFirstOperatorFrom X k c a τ ha ≫ nativeMayRankChainArrow X k c (Fin.zero_le a) =
      τ ≫ nativeMayRankFirstOperator c := by
  ext j : 3
  exact (StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.IndexBar.α_apply_comp (nativeMayRankOrdinalChain c)
    (Fin.zero_le a) (ha j) 0).symm

private theorem affine_comp {a b d : SimplexCategory} (f : a ⟶ b) (g : b ⟶ d)
    (u : simplexParameter a.len) :
    simplexParameterMap g (simplexParameterMap f u) = simplexParameterMap (f ≫ g) u :=
  stdSimplex.map_comp_apply f.toOrderHom g.toOrderHom u

/-- At the selected parameter of a subdivided flag, the pure interval reads
the exact intervening label in the simplex where the mixed evaluation starts. -/
theorem nativeMayRankSourceInterval_subdivision_read {a r s : Fin (n+1)} (har : a ≤ r) (hrs : r ≤ s)
    (τ : ⦋q⦌ ⟶ ⦋n⦌) (ha : ∀ j, a ≤ τ.toOrderHom j) :
    (nativeMayRankIntervalLabel X ((firstVertexMap (selfEqRankSing X k)).app _ c) (homOfLE hrs)).comp
      (simplexParameterMap τ) =
      (nativeMayRankSourceInterval X k c har hrs).comp
        (simplexParameterMap (nativeMayRankFirstOperatorFrom X k c a τ ha)) := by
  let σ := nativeMayRankFirstOperatorFrom X k c a τ ha
  let θ := nativeMayRankChainArrow X k c (Fin.zero_le a)
  let g := nativeMayRankSourceInterval X k c (Fin.zero_le r) hrs
  rw [nativeMayRankSubdivisionIntervalLabel]
  refine ContinuousMap.ext fun u => ?_
  change g (simplexParameterMap (nativeMayRankFirstOperator c) (simplexParameterMap τ u)) =
    nativeMayRankSourceInterval X k c har hrs (simplexParameterMap σ u)
  have read := nativeMayRankSourceInterval_changeSource X k c (Fin.zero_le a) har hrs
  have ord : σ ≫ θ = τ ≫ nativeMayRankFirstOperator c := nativeMayRankFirstOperatorFrom_comp X k c a τ ha
  rw [affine_comp, ← ord, ← affine_comp]
  exact congrArg (fun h => h (simplexParameterMap σ u)) read

end StableAdams.EvenPicardSpectrum.MayRectification
