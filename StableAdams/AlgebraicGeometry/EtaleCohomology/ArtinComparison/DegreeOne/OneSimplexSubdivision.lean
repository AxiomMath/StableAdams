module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.StdSimplexSetModel
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.RealizationComparison
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochain
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.ProCohomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Subdivision of singular 1-simplices and additivity of 1-cocycles

For a topological space `T` and a singular `1`-simplex `σ` of `Sing T`, `restr σ a b` is `σ`
restricted to the parameter interval from `a` to `b` (affinely reparametrized). For a singular
`1`-cocycle `φ` (`simpD k _ 1 φ = 0`):

* `restr_add`: `φ(σ|[a,c]) = φ(σ|[a,b]) + φ(σ|[b,c])`, from the cocycle condition on the affine
  `2`-simplex with vertices `a, b, c`;
* `restr_zero_one`: `σ|[0,1] = σ`;
* `sum_restr`: `φ(σ) = ∑ i < n, φ(σ|[i/n, (i+1)/n])` for `0 < n`.
-/

noncomputable section

open CategoryTheory Simplicial TopCat Opposite

namespace StableAdams.EtaleHomotopyType

namespace Artin

open SheafCech ConstCoh Realization

/-- The point of `Δ¹` at parameter `t ∈ [0, 1]` (second barycentric coordinate `t`). -/
def pt1 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - t, t], Fin.forall_fin_two.2 ⟨sub_nonneg.2 h1, h0⟩, by simp⟩

/-- The clamped parameter point, continuous in `t : ℝ`. -/
def ptI (t : ℝ) : stdSimplex ℝ (Fin 2) :=
  pt1 (max 0 (min t 1)) (le_max_left _ _) (max_le zero_le_one (min_le_right _ _))

lemma continuous_ptI : Continuous ptI := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact continuous_const.fun_sub (continuous_const.max (continuous_id.min continuous_const))
  · exact continuous_const.max (continuous_id.min continuous_const)

lemma ptI_of_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : ptI t = pt1 t h0 h1 := by
  unfold ptI
  congr 1
  simp [min_eq_left h1, max_eq_right h0]

lemma sum_two (z : stdSimplex ℝ (Fin 2)) : z.1 0 + z.1 1 = 1 := by
  have := z.2.2
  rw [Fin.sum_univ_two] at this
  exact this

lemma ptI_eq (z : stdSimplex ℝ (Fin 2)) : ptI (z.1 1) = z := by
  have h0 := z.2.1 1
  have hs := sum_two z
  have h1 : z.1 1 ≤ 1 := by linarith [z.2.1 0]
  rw [ptI_of_mem h0 h1]
  apply Subtype.ext
  funext i
  fin_cases i
  · change 1 - z.1 1 = z.1 0
    linarith
  · rfl

/-- The parameter of a point of `Δ¹`. -/
abbrev par (z : stdSimplex ℝ (Fin 2)) : ℝ := z.1 1

lemma continuous_par : Continuous par := (continuous_apply 1).comp continuous_subtype_val

variable {T : TopCat.{0}}

lemma toSSetObjEquivSet_vertex {n : ℕ} (σ : (toSSet.obj T) _⦋n⦌) (i : Fin (n + 1)) :
    T.toSSetObjEquivSet _ σ (stdSimplex.vertex i) = sing σ (Convexity.StdSimplex.single i) :=
  congrArg (sing σ) (Convexity.StdSimplex.toStdSimplexSet_symm_vertex i)

/-- **The restriction of a singular `1`-simplex to the parameter interval from `a` to `b`.** -/
def restr (σ : (toSSet.obj T) _⦋1⦌) (a b : ℝ) : (toSSet.obj T) _⦋1⦌ :=
  (T.toSSetObjEquivSet (op ⦋1⦌)).symm ((T.toSSetObjEquivSet _ σ).comp
    ⟨fun z => ptI ((1 - par z) * a + par z * b),
      continuous_ptI.comp ((continuous_const.fun_sub continuous_par).fun_mul continuous_const
        |>.fun_add (continuous_par.fun_mul continuous_const))⟩)

lemma sing_restr (σ : (toSSet.obj T) _⦋1⦌) (a b : ℝ) (z : stdSimplex ℝ (Fin 2)) :
    T.toSSetObjEquivSet _ (restr σ a b) z =
      T.toSSetObjEquivSet _ σ (ptI ((1 - par z) * a + par z * b)) := by
  change (T.toSSetObjEquivSet (op ⦋1⦌)) ((T.toSSetObjEquivSet (op ⦋1⦌)).symm _) z = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma restr_zero_one (σ : (toSSet.obj T) _⦋1⦌) : restr σ 0 1 = σ := by
  apply (T.toSSetObjEquivSet _).injective
  refine ContinuousMap.ext fun (z : stdSimplex ℝ (Fin 2)) => ?_
  rw [sing_restr]
  congr 1
  rw [show (1 - par z) * 0 + par z * 1 = z.1 1 by simp [par]]
  exact ptI_eq z

lemma par_vertex_zero : par (stdSimplex.vertex (S := ℝ) (0 : Fin 2)) = 0 := rfl
lemma par_vertex_one : par (stdSimplex.vertex (S := ℝ) (1 : Fin 2)) = 1 := rfl

lemma sing_restr_zero (σ : (toSSet.obj T) _⦋1⦌) (a b : ℝ) :
    sing (restr σ a b) (Convexity.StdSimplex.single 0) = T.toSSetObjEquivSet _ σ (ptI a) := by
  rw [← toSSetObjEquivSet_vertex, sing_restr, par_vertex_zero]
  congr 2
  ring

lemma sing_restr_one (σ : (toSSet.obj T) _⦋1⦌) (a b : ℝ) :
    sing (restr σ a b) (Convexity.StdSimplex.single 1) = T.toSSetObjEquivSet _ σ (ptI b) := by
  rw [← toSSetObjEquivSet_vertex, sing_restr, par_vertex_one]
  congr 2
  ring

/-- The affine map `Δ² ⟶ Δ¹` with vertex parameters `a, b, c`. -/
def tri (σ : (toSSet.obj T) _⦋1⦌) (a b c : ℝ) : (toSSet.obj T) _⦋2⦌ :=
  (T.toSSetObjEquivSet (op ⦋2⦌)).symm ((T.toSSetObjEquivSet _ σ).comp
    ⟨fun w => ptI (w.1 0 * a + w.1 1 * b + w.1 2 * c), continuous_ptI.comp
      ((((continuous_apply 0).comp continuous_subtype_val).fun_mul continuous_const).fun_add
        (((continuous_apply 1).comp continuous_subtype_val).fun_mul continuous_const) |>.fun_add
          (((continuous_apply 2).comp continuous_subtype_val).fun_mul continuous_const))⟩)

lemma sing_tri (σ : (toSSet.obj T) _⦋1⦌) (a b c : ℝ) (w : stdSimplex ℝ (Fin 3)) :
    T.toSSetObjEquivSet _ (tri σ a b c) w =
      T.toSSetObjEquivSet _ σ (ptI (w.1 0 * a + w.1 1 * b + w.1 2 * c)) := by
  change (T.toSSetObjEquivSet (op ⦋2⦌)) ((T.toSSetObjEquivSet (op ⦋2⦌)).symm _) w = _
  rw [Equiv.apply_symm_apply]
  rfl

lemma map_coord (f : Fin 2 → Fin 3) (z : stdSimplex ℝ (Fin 2)) (j : Fin 3) :
    (stdSimplex.map f z).1 j = ∑ i ∈ Finset.univ.filter (fun i => f i = j), z.1 i := by
  change FunOnFinite.linearMap ℝ ℝ f z.1 j = _
  rw [FunOnFinite.linearMap_apply_apply]

lemma one_sub_par (z : stdSimplex ℝ (Fin 2)) : 1 - par z = z.1 0 := by
  have hs := sum_two z
  simp only [par]
  linarith

lemma tri_face (σ : (toSSet.obj T) _⦋1⦌) (a b c : ℝ) (i : Fin 3) :
    (toSSet.obj T).δ i (tri σ a b c) =
      restr σ (![b, a, a] i) (![c, c, b] i) := by
  apply (T.toSSetObjEquivSet _).injective
  refine ContinuousMap.ext fun (z : stdSimplex ℝ (Fin 2)) => ?_
  rw [toSSetObjEquivSet_δ_apply, sing_tri, sing_restr, one_sub_par]
  congr 2
  rw [map_coord, map_coord, map_coord]
  fin_cases i <;>
    simp [Finset.sum_filter, Fin.sum_univ_two, Fin.succAbove, Fin.lt_def]

variable (k : Type) [Field k]

/-- **Additivity of a singular `1`-cocycle under subdivision.** -/
theorem restr_add (φ : (toSSet.obj T) _⦋1⦌ → k) (hφ : simpD k (toSSet.obj T) 1 φ = 0)
    (σ : (toSSet.obj T) _⦋1⦌) (a b c : ℝ) :
    φ (restr σ a c) = φ (restr σ a b) + φ (restr σ b c) := by
  have h := congrFun hφ (tri σ a b c)
  rw [Diag.simpD_apply', Fin.sum_univ_three] at h
  rw [tri_face, tri_face, tri_face] at h
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Pi.zero_apply] at h
  have : ((-1 : ℤ) ^ 2) = 1 := by norm_num
  rw [this, one_smul] at h
  linear_combination -h

lemma restr_self_eq_zero (φ : (toSSet.obj T) _⦋1⦌ → k) (hφ : simpD k (toSSet.obj T) 1 φ = 0)
    (σ : (toSSet.obj T) _⦋1⦌) (a : ℝ) : φ (restr σ a a) = 0 := by
  have := restr_add k φ hφ σ a a a
  exact left_eq_add.1 this

/-- **Telescoping subdivision.** -/
theorem sum_restr (φ : (toSSet.obj T) _⦋1⦌ → k) (hφ : simpD k (toSSet.obj T) 1 φ = 0)
    (σ : (toSSet.obj T) _⦋1⦌) (n : ℕ) (hn : 0 < n) :
    φ σ = ∑ i ∈ Finset.range n, φ (restr σ (i / n) ((i + 1) / n)) := by
  have key : ∀ m : ℕ, φ (restr σ 0 (m / n)) =
      ∑ i ∈ Finset.range m, φ (restr σ (i / n) ((i + 1) / n)) := by
    intro m
    induction m with
    | zero => simpa using restr_self_eq_zero k φ hφ σ 0
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih, ← restr_add k φ hφ σ 0 (m / n) ((m + 1) / n)]
      push_cast
      rfl
  have hnn : ((n : ℝ) / n) = 1 := div_self (by exact_mod_cast hn.ne')
  rw [← key n, hnn, restr_zero_one]

end Artin

end StableAdams.EtaleHomotopyType
