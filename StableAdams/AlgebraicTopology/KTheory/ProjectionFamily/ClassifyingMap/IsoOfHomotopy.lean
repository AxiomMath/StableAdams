module

public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneIsoOfHomotopy
public import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.ToProjectionFamily
public import StableAdams.Analysis.Matrix.Projection.Intertwiner
import StableAdams.AlgebraicTopology.KTheory.ProjectionFamily.ClassifyingMap.RankOneHomotopy
import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopic projection families of any rank are Murray–von Neumann isomorphic

Over a compact metric space `X`, through `StableAdams.SphereKTheory.ComplexTopologicalKTheory.projectionIntertwiner`
`T = q p + (1 - q)(1 - p)` and its continuous unitary polar factor `polarUnitary`:

* `isoCloseAll`: two projection families with `det T(x) ≠ 0` everywhere are isomorphic via `U p`;
* **`iso_of_path`**: a continuous projection family on `X × I` (no rank hypothesis) gives a `ProjectionIso` between
  its two ends (uniform continuity of `(x, s, t) ↦ det T(F(x,s), F(x,t))`, which is `1` on the diagonal);
* **`iso_of_homotopy`**, **`iso_of_vectS_eq`**: equal classes in `VectS X` give isomorphic projection families at a
  common good stage (the converse of `vectS_eq_of_iso`); `isoCongr` transports along pointwise equalities;
* **`iso_const_of_contractible`**: on a compact contractible metric space every family is isomorphic to a constant one.
-/

noncomputable section

open Matrix Function StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped unitInterval ComplexOrder

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap

variable {N : ℕ} {X : Type} [TopologicalSpace X]

/-- Transport of an isomorphism along pointwise equalities of families. -/
def isoCongr {p q p' q' : ProjectionFamily X (Fin N)} (e : ProjectionIso p q) (hp : ∀ x, p' x = p x)
    (hq : ∀ x, q' x = q x) : ProjectionIso p' q' where
  hom := e.hom
  continuous_hom := e.continuous_hom
  adjoint_mul x := by rw [hp]; exact e.adjoint_mul x
  mul_adjoint x := by rw [hq]; exact e.mul_adjoint x

theorem herm_proj' {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) : Pᴴ = P := herm_of_proj hP

/-- **Families with invertible intertwiners are isomorphic.** -/
def isoCloseAll (p q : ProjectionFamily X (Fin N)) (h : ∀ x, IsUnit (projectionIntertwiner (p x) (q x)).det) :
    ProjectionIso p q where
  hom x := polarUnitary (projectionIntertwiner (p x) (q x)) * p x
  continuous_hom := by
    refine (continuous_polarUnitary _ ?_ h).matrix_mul p.continuous
    unfold projectionIntertwiner
    exact (q.continuous.matrix_mul p.continuous).add
      ((continuous_const.sub q.continuous).matrix_mul (continuous_const.sub p.continuous))
  adjoint_mul x := by
    set U := polarUnitary (projectionIntertwiner (p x) (q x))
    have hU := polarUnitary_conjTranspose_mul _ (h x)
    rw [conjTranspose_mul, herm_proj' (p.isStarProjection x), Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU,
      Matrix.one_mul, (p.isStarProjection x).isIdempotentElem.eq]
  mul_adjoint x := by
    set U := polarUnitary (projectionIntertwiner (p x) (q x))
    have hU := polarUnitary_mul_conjTranspose _ (h x)
    have hi := polarUnitary_mul_projection _ _ _ (h x) (p.isStarProjection x) (q.isStarProjection x)
      (projectionIntertwiner_mul _ _ (p.isStarProjection x) (q.isStarProjection x))
    rw [conjTranspose_mul, herm_proj' (p.isStarProjection x), Matrix.mul_assoc, ← Matrix.mul_assoc (p x),
      (p.isStarProjection x).isIdempotentElem.eq, ← Matrix.mul_assoc, hi, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- **A path of projection families gives an isomorphism of its ends** (any, possibly varying, rank). -/
theorem iso_of_path {X : Type} [MetricSpace X] [CompactSpace X] (F : ProjectionFamily (X × I) (Fin N)) :
    Nonempty (ProjectionIso (sliceF F 0) (sliceF F 1)) := by
  let Φ : X × I × I → ℂ := fun z => (projectionIntertwiner (F (z.1, z.2.1)) (F (z.1, z.2.2))).det
  have hF1 : Continuous fun z : X × I × I => F (z.1, z.2.1) :=
    F.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hF2 : Continuous fun z : X × I × I => F (z.1, z.2.2) :=
    F.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hΦ : Continuous Φ := by
    refine Continuous.matrix_det ?_
    unfold projectionIntertwiner
    exact (hF2.matrix_mul hF1).add ((continuous_const.sub hF2).matrix_mul (continuous_const.sub hF1))
  have hU := CompactSpace.uniformContinuous_of_continuous hΦ
  obtain ⟨δ, hδ, hδΦ⟩ := Metric.uniformContinuous_iff.1 hU (1 / 2) (by norm_num)
  have hclose : ∀ (x : X) (s t : I), dist s t < δ →
      IsUnit (projectionIntertwiner (F (x, s)) (F (x, t))).det := by
    intro x s t hst
    rw [isUnit_iff_ne_zero]
    intro h0
    have hd : dist ((x, s, s) : X × I × I) (x, s, t) < δ := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self]
      simpa [dist_comm] using hst
    have := hδΦ hd
    change dist (projectionIntertwiner (F (x, s)) (F (x, s))).det
      (projectionIntertwiner (F (x, s)) (F (x, t))).det < 1 / 2 at this
    rw [projectionIntertwiner_self _ (F.isStarProjection _), det_one, h0, dist_zero_right, norm_one] at this
    norm_num at this
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hn' : (0 : ℝ) < n + 1 := by positivity
  let tt : ℕ → I := fun i => ⟨min 1 ((i : ℝ) / (n + 1)), by
    refine ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have htt0 : tt 0 = 0 := Subtype.ext (by simp [tt])
  have httn : tt (n + 1) = 1 := Subtype.ext (by simp [tt, div_self hn'.ne'])
  have hstep : ∀ i, dist (tt i) (tt (i + 1)) < δ := by
    intro i
    have h1 : dist (tt i) (tt (i + 1)) ≤ 1 / (n + 1) := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [tt]
      have hm : |min 1 ((i : ℝ) / (n + 1)) - min 1 (((i + 1 : ℕ) : ℝ) / (n + 1))| ≤
          |(i : ℝ) / (n + 1) - ((i + 1 : ℕ) : ℝ) / (n + 1)| := abs_min_sub_min_le_max _ _ _ _ |>.trans
            (by simp)
      refine hm.trans (le_of_eq ?_)
      rw [show (i : ℝ) / (n + 1) - ((i + 1 : ℕ) : ℝ) / (n + 1) = -(1 / (n + 1)) by push_cast; field_simp; ring,
        abs_neg, abs_of_pos (by positivity)]
    exact lt_of_le_of_lt h1 hn
  have hchain : ∀ i, Nonempty (ProjectionIso (sliceF F 0) (sliceF F (tt i))) := by
    intro i
    induction i with
    | zero => rw [htt0]; exact ⟨ProjectionIso.refl _⟩
    | succ i ih =>
      obtain ⟨e⟩ := ih
      exact ⟨e.trans (isoCloseAll (sliceF F (tt i)) (sliceF F (tt (i + 1)))
        (fun x => hclose x _ _ (hstep i)))⟩
  rw [← httn]
  exact hchain (n + 1)

/-- **Homotopic classifying maps give isomorphic families at a good stage of the homotopy.** -/
theorem iso_of_homotopy {X : Type} [MetricSpace X] [CompactSpace X] {f g : C(X, MS)} (H : f.Homotopy g) {M : ℕ}
    (hM : Good (homR H) M) :
    Nonempty (ProjectionIso (famOf f M (good_homotopy H hM).1) (famOf g M (good_homotopy H hM).2)) := by
  obtain ⟨e⟩ := iso_of_path (famOf (homR H) M hM)
  exact ⟨isoCongr e (fun x => (matF_homR_zero H M x).symm) (fun x => (matF_homR_one H M x).symm)⟩

/-- **Equal classes in `VectS X` are isomorphic projection families at a common good stage.** -/
theorem iso_of_vectS_eq {X : Type} [MetricSpace X] [CompactSpace X] {f g : C(X, MS)}
    (h : (⟦f⟧ : VectS X) = ⟦g⟧) :
    ∃ (M : ℕ) (hf : Good f M) (hg : Good g M), Nonempty (ProjectionIso (famOf f M hf) (famOf g M hg)) := by
  obtain ⟨H⟩ := Quotient.exact h
  obtain ⟨M, hM⟩ := exists_good (homR H)
  exact ⟨M, _, _, iso_of_homotopy H hM⟩

/-- **Over a compact contractible metric space every family is isomorphic to a constant one** (global frames). -/
theorem iso_const_of_contractible {X : Type} [MetricSpace X] [CompactSpace X] [ContractibleSpace X]
    (f : C(X, MS)) : ∃ (p : X) (M : ℕ) (hf : Good f M) (hc : Good (ContinuousMap.const X (f p)) M),
      Nonempty (ProjectionIso (famOf f M hf) (famOf (ContinuousMap.const X (f p)) M hc)) := by
  obtain ⟨p, hp⟩ := id_nullhomotopic X
  have h1 : f.Homotopic (ContinuousMap.const X (f p)) := by
    have := (ContinuousMap.Homotopic.refl f).comp hp
    simpa using this
  obtain ⟨M, hf, hc, he⟩ := iso_of_vectS_eq (Quotient.sound h1 : (⟦f⟧ : VectS X) = ⟦ContinuousMap.const X (f p)⟧)
  exact ⟨p, M, hf, hc, he⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ProjectionFamilyClassifyingMap
