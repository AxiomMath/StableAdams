module

public import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.InsertionFunctor
import StableAdams.AlgebraicTopology.SimplicialCategory.HammockLocalization.BackwardInsertion.HybridSpan
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `parameterized-backward-identity-insertion-equivalence`

The assembled record (statement `DegreewiseStandardLocalization.BwdIns.BwdInsTarget`), for the stipulated simplicial
model data `D` on `M`:

* the ambient inverse `R = BackwardIdentityInsertion.Amb.Ramb` (canonical strong cotensor prefix, retained successive
  tensor completions of the suffix, functorial factorization of the central `w`), with
  `R ⋙ I ⟵ L ⟶ 1` and `I ⋙ R ⟵ R_* ⟶ R_s ⟵ 1`;
* the marked-only inverse `R_m = BackwardIdentityInsertion.MarkedZ.Rm` (the same construction at `K = Δ[0]`,
  regarded as constant `q`-simplices), with the same zigzags inside the marked-only categories;
* the hybrid functor `H = BackwardIdentityInsertion.Hybrid.Hy` with the natural marked span
  `R_m ⋙ ι ⟵ H ⟶ ι ⋙ R`;
* hence (`DegreewiseStandardLocalization.BwdIns.weak_of_natZigzag_inverse`) `N I`, `N I_m` have inverses up to finite
  zigzags of actual simplicial homotopies and are weak equivalences.

The actual insertion functors are the word-map functors
`DegreewiseStandardLocalization.BwdIns.Iins`, `IinsM`, for all `i, j ≥ 0` (zero-length runs
included).
-/

open CategoryTheory

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.BwdIns

/-- **`parameterized-backward-identity-insertion-equivalence`.** For the stipulated simplicial
model data `D` on `M`: for all `q, i, j ≥ 0` and bifibrant `X, Y`, the actual backward identity
insertion `I : 𝒲_q(- +^{i+j} -; X, Y) ⥤ 𝒲_q(- +^i - +^j -; X, Y)` has an inverse `R` up to finite
zigzags of natural transformations (whose nerves are actual `Δ[1]`-homotopies), `N I` is a weak
equivalence, the same holds for the marked-only insertion with an inverse `R_m`, and the two
inverses are linked after inclusion by an actual natural marked span `R_m ⋙ ι ⟵ H ⟶ ι ⋙ R`. -/
theorem parameterized_backward_identity_insertion_equivalence {M : Type u} [Category.{v} M]
    [HomotopicalAlgebra.ModelCategory M] [SimplicialCategory M]
    (D : SimplicialModelFunctionComplex.SimplicialModelData M) : BwdInsTarget M := by
  intro q i j X Y
  have hR := target_of_natZigzags (Amb.Ramb D q i j X Y) (Amb.amb_small D) (Amb.amb_big D)
  have hRm := weak_of_natZigzag_inverse (MarkedZ.mk_small (q := q) (i := i) (j := j) (X := X)
    (Y := Y) D) (MarkedZ.mk_big D)
  exact ⟨Amb.Ramb D q i j X Y, MarkedZ.Rm D q i j X Y, Hybrid.Hy D q i j X Y, Amb.amb_small D,
    Amb.amb_big D, hR.1, hR.2, MarkedZ.mk_small D, MarkedZ.mk_big D, hRm.1, hRm.2.1,
    ⟨Hybrid.hToRm D⟩, ⟨Hybrid.hToR D⟩⟩

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion
