module

public import StableAdams.Topology.Grassmannian.Finite
public import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactor
public import StableAdams.Analysis.Matrix.Projection.Intertwiner
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Analysis.Matrix.PolarDecomposition.UnitaryFactorContinuous
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The frame bundle `q : F(n,N) → G(n,N)` is a locally trivial principal `U(n)`-bundle

* `q_surjective`: every rank-`n` orthogonal projection is `V Vᴴ` for an orthonormal frame `V` (a pointwise
  existence statement, from the spectral theorem; no continuity is derived from the choice);
* for a frame `V₀` with `P₀ = q V₀`, the **chart** `chart V₀ = {P | det(T P) ≠ 0}` for the projection
  intertwiner `T P = P P₀ + (1 - P)(1 - P₀)` is an open neighbourhood of `P₀`;
* the **local section** `sec V₀ P = polar(T P) · V₀`, built from the polar factor `polarUnitary`
  and its continuity `continuous_polarUnitary`, is continuous with `q ∘ sec = id` and `sec P₀ = V₀`;
* the **trivialization** `triv V₀ : q⁻¹(chart V₀) ≃ₜ chart V₀ × U(n)`, `V ↦ (q V, sec(q V)ᴴ V)`, over the
  chart (`triv_fst`), `U(n)`-equivariant (`triv_act`), with inverse `(P, u) ↦ sec P · u`;
* `locallyTrivial`: every point of `G(n,N)` has such an open neighbourhood, section and trivialization.
-/

noncomputable section

open Matrix StableAdams.SphereKTheory.ComplexTopologicalKTheory
open scoped ComplexOrder

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n N : ℕ}

/-! ### Surjectivity -/

theorem eig_idem {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : IsStarProjection P) (hH : P.IsHermitian) (i : Fin N) :
    hH.eigenvalues i ≠ 0 → hH.eigenvalues i = 1 := by
  intro h0
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hD : star U * P * U = diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  have hDD : diagonal (RCLike.ofReal ∘ hH.eigenvalues) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      diagonal ((RCLike.ofReal ∘ hH.eigenvalues : Fin N → ℂ)) := by
    rw [← hD]
    calc star U * P * U * (star U * P * U) = star U * P * (U * star U) * P * U := by
          simp only [Matrix.mul_assoc]
      _ = star U * (P * P) * U := by
          rw [Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = star U * P * U := by rw [hP.isIdempotentElem.eq]
  have h := congrFun (congrFun hDD i) i
  rw [diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
  simp only [Function.comp_apply] at h
  have h' : (RCLike.ofReal (hH.eigenvalues i) : ℂ) * ((RCLike.ofReal (hH.eigenvalues i) : ℂ) - 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact absurd (by simpa using congrArg Complex.re h1) h0
  · simpa using congrArg Complex.re (sub_eq_zero.1 h1)

/-- **Every rank-`n` orthogonal projection is the projection of an orthonormal frame.** -/
theorem q_surjective (P : Grass n N) : ∃ V : Frame n N, q V = P := by
  obtain ⟨hproj, hrank⟩ := P.2
  have hH : (P.1).IsHermitian := by
    unfold Matrix.IsHermitian; rw [← star_eq_conjTranspose]; exact hproj.isSelfAdjoint.star_eq
  set U : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) with hUdef
  set lam := hH.eigenvalues
  have hU1 : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have hU2 : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hD : star U * P.1 * U = diagonal (RCLike.ofReal ∘ lam) := by
    have := hH.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply] at this
  have hPU : P.1 = U * diagonal (RCLike.ofReal ∘ lam) * star U := by
    rw [← hD]
    calc P.1 = (U * star U) * P.1 * (U * star U) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * P.1 * U) * star U := by simp only [Matrix.mul_assoc]
  have hcard : Fintype.card {i // lam i ≠ 0} = n := (hH.rank_eq_card_non_zero_eigs).symm.trans hrank
  let e : Fin n ≃ {i // lam i ≠ 0} := (Fintype.equivFinOfCardEq hcard).symm
  let f : Fin n → Fin N := fun k => (e k).1
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  let V : Matrix (Fin N) (Fin n) ℂ := U.submatrix id f
  have hV : V ∈ Frame n N := by
    change (U.submatrix id f)ᴴ * U.submatrix id f = 1
    rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, ← star_eq_conjTranspose, hU1,
      submatrix_one _ hf]
  refine ⟨⟨V, hV⟩, Subtype.ext ?_⟩
  change U.submatrix id f * (U.submatrix id f)ᴴ = P.1
  rw [hPU]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [mul_diagonal, submatrix_apply, id_eq, conjTranspose_apply, star_apply, Function.comp_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => lam l ≠ 0)]
  have hzero : ∑ l : {l // ¬ lam l ≠ 0}, U i l * (RCLike.ofReal (lam l) : ℂ) * star (U j l) = 0 :=
    Finset.sum_eq_zero fun l _ => by rw [not_not.1 l.2]; simp
  rw [hzero, add_zero, ← e.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : lam (e k).1 = 1 := eig_idem hproj hH (e k).1 (e k).2
  rw [h1]
  simp [f]

/-! ### Charts and local sections -/

variable (V₀ : Frame n N)

/-- The projection intertwiner from `P₀ = q V₀` to `P`. -/
def tInt (P : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ := projectionIntertwiner (qMat V₀.1) P

theorem continuous_tInt : Continuous (tInt V₀) := by
  unfold tInt projectionIntertwiner
  exact (continuous_id.matrix_mul continuous_const).add
    ((continuous_const.sub continuous_id).matrix_mul continuous_const)

/-- **The chart** around `q V₀`. -/
def chart : Set (Grass n N) := {P | IsUnit (tInt V₀ P.1).det}

theorem isOpen_chart : IsOpen (chart V₀) := by
  have : chart V₀ = (fun P : Grass n N => (tInt V₀ P.1).det) ⁻¹' {z | z ≠ 0} := by
    ext P; exact isUnit_iff_ne_zero
  rw [this]
  exact isOpen_ne.preimage (((continuous_tInt V₀).comp continuous_subtype_val).matrix_det)

theorem tInt_self : tInt V₀ (qMat V₀.1) = 1 := projectionIntertwiner_self _ (qMat_isStarProjection V₀.2)

theorem mem_chart_self : q V₀ ∈ chart V₀ := by
  change IsUnit (tInt V₀ (qMat V₀.1)).det
  rw [tInt_self, det_one]; exact isUnit_one

/-- The chart as a space. -/
abbrev Chart := ↥(chart V₀)

theorem secMat_mem (P : Chart V₀) : polarUnitary (tInt V₀ P.1.1) * V₀.1 ∈ Frame n N := by
  change (polarUnitary (tInt V₀ P.1.1) * V₀.1)ᴴ * (polarUnitary (tInt V₀ P.1.1) * V₀.1) = 1
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (polarUnitary _)ᴴ,
    polarUnitary_conjTranspose_mul _ P.2, Matrix.one_mul]
  exact V₀.2

/-- **The local section** `sec V₀ P = polar(T P) · V₀`. -/
def sec (P : Chart V₀) : Frame n N := ⟨polarUnitary (tInt V₀ P.1.1) * V₀.1, secMat_mem V₀ P⟩

theorem sec_coe (P : Chart V₀) : (sec V₀ P).1 = polarUnitary (tInt V₀ P.1.1) * V₀.1 := rfl

/-- **`q ∘ sec = id`.** -/
theorem q_sec (P : Chart V₀) : q (sec V₀ P) = P.1 := by
  apply Subtype.ext
  change polarUnitary (tInt V₀ P.1.1) * V₀.1 * (polarUnitary (tInt V₀ P.1.1) * V₀.1)ᴴ = P.1.1
  have hW := polarUnitary_mul_projection (tInt V₀ P.1.1) (qMat V₀.1) P.1.1 P.2 (qMat_isStarProjection V₀.2)
    P.1.2.1 (projectionIntertwiner_mul _ _ (qMat_isStarProjection V₀.2) P.1.2.1)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V₀.1, show V₀.1 * V₀.1ᴴ = qMat V₀.1 from rfl,
    ← Matrix.mul_assoc, hW, Matrix.mul_assoc, polarUnitary_mul_conjTranspose _ P.2, Matrix.mul_one]

theorem continuous_sec : Continuous (sec V₀) := by
  have h := continuous_polarUnitary (X := Chart V₀) (fun P => tInt V₀ P.1.1)
    ((continuous_tInt V₀).comp (continuous_subtype_val.comp continuous_subtype_val)) fun P => P.2
  exact (h.matrix_mul continuous_const).subtype_mk _

/-! ### The trivialization -/

/-- The preimage `q⁻¹(chart V₀)`. -/
abbrev Over := {V : Frame n N // q V ∈ chart V₀}

theorem sec_congr {P P' : Chart V₀} (h : P = P') : sec V₀ P = sec V₀ P' := by subst h; rfl

/-- The forward map of the trivialization. -/
def trivFun (V : Over V₀) : Chart V₀ × UG (Fin n) :=
  (⟨q V.1, V.2⟩, transition (sec V₀ ⟨q V.1, V.2⟩) V.1 (q_sec V₀ _))

/-- The inverse map of the trivialization. -/
def trivInv (p : Chart V₀ × UG (Fin n)) : Over V₀ :=
  ⟨act (sec V₀ p.1) p.2, by rw [q_act, q_sec]; exact p.1.2⟩

theorem trivInv_trivFun (V : Over V₀) : trivInv V₀ (trivFun V₀ V) = V :=
  Subtype.ext (act_transition _ _ (q_sec V₀ _))

theorem trivFun_trivInv (p : Chart V₀ × UG (Fin n)) : trivFun V₀ (trivInv V₀ p) = p := by
  have h1 : (⟨q (act (sec V₀ p.1) p.2), (trivInv V₀ p).2⟩ : Chart V₀) = p.1 :=
    Subtype.ext ((q_act _ _).trans (q_sec V₀ _))
  refine Prod.ext h1 (Subtype.ext ?_)
  have e1 : ((trivFun V₀ (trivInv V₀ p)).2 : Matrix (Fin n) (Fin n) ℂ) =
      (sec V₀ ⟨q (act (sec V₀ p.1) p.2), (trivInv V₀ p).2⟩).1ᴴ * (act (sec V₀ p.1) p.2).1 := rfl
  rw [e1, sec_congr V₀ h1, act_coe, ← Matrix.mul_assoc,
    show (sec V₀ p.1).1ᴴ * (sec V₀ p.1).1 = 1 from (sec V₀ p.1).2, Matrix.one_mul]

theorem continuous_trivFun : Continuous (trivFun V₀) := by
  have hb : Continuous fun V : Over V₀ => (⟨q V.1, V.2⟩ : Chart V₀) :=
    (continuous_q.comp continuous_subtype_val).subtype_mk _
  refine hb.prodMk ?_
  change Continuous fun V : Over V₀ =>
    (⟨(sec V₀ ⟨q V.1, V.2⟩).1ᴴ * V.1.1, transition_mem _ _ (q_sec V₀ _)⟩ : UG (Fin n))
  exact ((continuous_subtype_val.comp ((continuous_sec V₀).comp hb)).matrix_conjTranspose.matrix_mul
    (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem continuous_trivInv : Continuous (trivInv V₀) :=
  (continuous_act.comp (((continuous_sec V₀).comp continuous_fst).prodMk continuous_snd)).subtype_mk _

/-- **The local trivialization** `q⁻¹(chart V₀) ≃ₜ chart V₀ × U(n)`. -/
def triv : Over V₀ ≃ₜ Chart V₀ × UG (Fin n) where
  toFun := trivFun V₀
  invFun := trivInv V₀
  left_inv := trivInv_trivFun V₀
  right_inv := trivFun_trivInv V₀
  continuous_toFun := continuous_trivFun V₀
  continuous_invFun := continuous_trivInv V₀

/-- **The trivialization lies over the chart.** -/
theorem triv_fst (V : Over V₀) : ((triv V₀ V).1 : Grass n N) = q V.1 := rfl

/-- The inverse of the trivialization is `(P, u) ↦ sec P · u`. -/
theorem triv_symm_apply (p : Chart V₀ × UG (Fin n)) : ((triv V₀).symm p).1 = act (sec V₀ p.1) p.2 := rfl

theorem act_over (V : Over V₀) (u : UG (Fin n)) : q (act V.1 u) ∈ chart V₀ := by rw [q_act]; exact V.2

/-- **The trivialization is `U(n)`-equivariant**: `triv (V u) = (q V, triv₂(V) · u)`. -/
theorem triv_act (V : Over V₀) (u : UG (Fin n)) :
    triv V₀ ⟨act V.1 u, act_over V₀ V u⟩ = ((triv V₀ V).1, (triv V₀ V).2 * u) := by
  have h1 : (⟨q (act V.1 u), act_over V₀ V u⟩ : Chart V₀) = ⟨q V.1, V.2⟩ := Subtype.ext (q_act _ _)
  refine Prod.ext h1 (Subtype.ext ?_)
  have e1 : ((triv V₀ ⟨act V.1 u, act_over V₀ V u⟩).2 : Matrix (Fin n) (Fin n) ℂ) =
      (sec V₀ ⟨q (act V.1 u), act_over V₀ V u⟩).1ᴴ * (V.1.1 * (u : Matrix (Fin n) (Fin n) ℂ)) := rfl
  have e2 : (((triv V₀ V).2 * u : UG (Fin n)) : Matrix (Fin n) (Fin n) ℂ) =
      (sec V₀ ⟨q V.1, V.2⟩).1ᴴ * V.1.1 * (u : Matrix (Fin n) (Fin n) ℂ) := rfl
  rw [e1, e2, sec_congr V₀ h1, Matrix.mul_assoc]

/-- **Local triviality**: every point of `G(n,N)` has an open neighbourhood with a continuous section of `q`
and an equivariant trivialization over it. -/
theorem locallyTrivial (P₀ : Grass n N) :
    ∃ V₀ : Frame n N, q V₀ = P₀ ∧ IsOpen (chart V₀) ∧ P₀ ∈ chart V₀ ∧ Continuous (sec V₀) ∧
      (∀ P, q (sec V₀ P) = P.1) ∧ (∀ V : Over V₀, ((triv V₀ V).1 : Grass n N) = q V.1) ∧
      (∀ (V : Over V₀) (u : UG (Fin n)), triv V₀ ⟨act V.1 u, act_over V₀ V u⟩ = ((triv V₀ V).1, (triv V₀ V).2 * u)) := by
  obtain ⟨V₀, hV₀⟩ := q_surjective P₀
  exact ⟨V₀, hV₀, isOpen_chart V₀, hV₀ ▸ mem_chart_self V₀, continuous_sec V₀, q_sec V₀, triv_fst V₀, triv_act V₀⟩

end StableAdams.ConnectiveComplexKTheory.KGeom
