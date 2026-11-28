module

public import StableAdams.AlgebraicTopology.DoldKan.DimensionCount
public import StableAdams.Algebra.Homology.TotalComplex.ConcentratedRows
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.TopologicalGroup
public import StableAdams.AlgebraicTopology.BarConstruction.SingularBar.RationalHomology
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Tactic.Measurability.Init
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.NerveLevels
public import StableAdams.Algebra.Homology.EilenbergZilber.DiagonalQuasiIso
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational homology of the selected circle bar

`H_n(B_sing S¹; ℚ)` is one-dimensional for even `n` and zero for odd `n`.

Proof, on the selected model `singBar Circle = diag Sing N_•(*, S¹)`:
* the shuffle map identifies the diagonal chains with the total complex of the double complex of
  the linearized bisimplicial set (Eilenberg–Zilber);
* the outer normalization `N` of the simplicial chain complex `p ↦ C_•(N_p(*, S¹); ℚ)` has the same
  total homology (its inclusion is a homotopy equivalence in each row);
* since `dim H_q(N_p(*, S¹)) = dim H_q((S¹)ᵖ) = (p choose q)`, the Dold–Kan decomposition and
  binomial inversion give `dim H_q((N)_k) = [k = q]`;
* the row filtration of a bicomplex with diagonally concentrated rows has total homology `ℚ` in
  each even degree and `0` in each odd degree.
-/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Opposite StableAdams.SectionedFibrationClassification ComplexShape
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

/-- The linearized bisimplicial set of the circle bar. -/
abbrev circX : BisimplicialObject (ModuleCat.{0} ℚ) := linBisimp (barCat Circle).singBisimplicial

/-- The simplicial chain complex `p ↦ C_•(N_p(*, S¹); ℚ)`. -/
abbrev circZ : SimplicialObject RatComplex := circX ⋙ alternatingFaceMapComplex (ModuleCat.{0} ℚ)

instance finite_circZ_homology (q k : ℕ) :
    Module.Finite ℚ ((circZ.obj (op ⦋k⦌)).homology q) :=
  finite_ratH_circleBarLevel k q

theorem finrank_circZ_homology (q p : ℕ) :
    Module.finrank ℚ ((circZ.obj (op ⦋p⦌)).homology q) = p.choose q :=
  finrank_ratH_circleBarLevel p q

/-- The outer normalization of `circZ`, a bicomplex. -/
abbrev circK : HomologicalComplex₂ (ModuleCat.{0} ℚ) (down ℕ) (down ℕ) := normZ circZ

theorem finrank_circK_homology (k q : ℕ) :
    Module.finrank ℚ ((circK.X k).homology q) = if k = q then 1 else 0 :=
  finrank_homology_normZ_of_choose circZ q (finrank_circZ_homology q) k

instance finite_circK_homology (k q : ℕ) : Module.Finite ℚ ((circK.X k).homology q) :=
  finite_homology_normZ circZ q k

theorem isZero_circK_homology (s k : ℕ) (h : k ≠ s) : IsZero ((circK.X s).homology k) := by
  have h0 := finrank_circK_homology s k
  rw [ite_eq_right (Ne.symm h)] at h0
  have : Subsingleton ((circK.X s).homology k) := (Module.finrank_eq_zero_iff_of_free ℚ _).1 h0
  exact ModuleCat.isZero_of_subsingleton _

theorem isZero_circK_flip_row (s k : ℕ) (h : k ≠ s) :
    IsZero ((bicRow circK.flip s).homology k) :=
  isZero_circK_homology s k h

/-! ### Comparison with the diagonal -/

/-- The outer alternating face complex of `circZ` is the double complex of `circX`. -/
theorem afm_circZ_eq : (alternatingFaceMapComplex RatComplex).obj circZ = doubleComplex circX := by
  have h := map_alternatingFaceMapComplex (C := SimplicialObject (ModuleCat.{0} ℚ))
    (alternatingFaceMapComplex (ModuleCat.{0} ℚ))
  exact (congrArg (fun F => F.obj circX) h).symm

/-- The inclusion of the outer normalization. -/
abbrev circIncl : circK ⟶ (alternatingFaceMapComplex RatComplex).obj circZ :=
  inclusionOfMooreComplexMap circZ

instance quasiIso_total_circIncl :
    QuasiIso (HomologicalComplex₂.total.map circIncl (down ℕ)) := by
  refine HomologicalComplex₂.quasiIso_total_map_of_rows _ fun q => ?_
  exact (Functor.mapHomotopyEquiv (HomologicalComplex.eval (ModuleCat.{0} ℚ) (down ℕ) q)
    (DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex (Y := circZ))).quasiIso_hom

/-- The rational homology of the circle bar is the total homology of `circK`. -/
def circBarHomologyIso (n : ℕ) :
    ratH (singBar Circle) n ≅ (circK.total (down ℕ)).homology n :=
  haveI := (quasiIsoAt_iff_isIso_homologyMap (HomologicalComplex₂.total.map circIncl (down ℕ)) n).mp
    inferInstance
  haveI := (quasiIsoAt_iff_isIso_homologyMap (shuffleMap circX) n).mp inferInstance
  HomologicalComplex.homologyMapIso (chainLinIso (barCat Circle).singBisimplicial).symm n ≪≫
    (asIso (HomologicalComplex.homologyMap (shuffleMap circX) n)).symm ≪≫
    eqToIso (by
      change (HomologicalComplex₂.total (doubleComplex circX) (down ℕ)).homology n =
        (HomologicalComplex₂.total ((alternatingFaceMapComplex RatComplex).obj circZ)
          (down ℕ)).homology n
      rw [afm_circZ_eq]) ≪≫
    (asIso (HomologicalComplex.homologyMap (HomologicalComplex₂.total.map circIncl (down ℕ)) n)).symm

/-- **Even degrees of the circle bar.** -/
def circBarHomologyEvenIso (j : ℕ) :
    ratH (singBar Circle) (2 * j) ≅ (circK.X j).homology j :=
  circBarHomologyIso (2 * j) ≪≫
    HomologicalComplex.homologyMapIso (circK.totalFlipIso (down ℕ)).symm (2 * j) ≪≫
    totalHomologyEvenIso circK.flip isZero_circK_flip_row j

theorem finrank_ratH_circleBar_even (j : ℕ) :
    Module.finrank ℚ (ratH (singBar Circle) (2 * j)) = 1 := by
  rw [(circBarHomologyEvenIso j).toLinearEquiv.finrank_eq, finrank_circK_homology, ite_eq_left rfl]

theorem isZero_ratH_circleBar_odd (j : ℕ) : IsZero (ratH (singBar Circle) (2 * j + 1)) :=
  (isZero_totalHomology_odd circK.flip isZero_circK_flip_row j).of_iso
    (circBarHomologyIso (2 * j + 1) ≪≫
      HomologicalComplex.homologyMapIso (circK.totalFlipIso (down ℕ)).symm (2 * j + 1))

/-- **The rational homology of the selected circle bar**: `dim H_n(B_sing S¹; ℚ)` is `1` for even
`n` and `0` for odd `n`. -/
theorem finrank_ratH_circleBar (n : ℕ) :
    Module.finrank ℚ (ratH (singBar Circle) n) = if Even n then 1 else 0 := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [ite_eq_left (even_two_mul j), finrank_ratH_circleBar_even]
  · rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one j))]
    haveI := ModuleCat.subsingleton_of_isZero (isZero_ratH_circleBar_odd j)
    exact Module.finrank_zero_of_subsingleton

end StableAdams.ConnectiveComplexKTheory
