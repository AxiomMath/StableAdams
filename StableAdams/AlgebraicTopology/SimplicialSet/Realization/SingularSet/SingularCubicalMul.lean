module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
public import Mathlib.Tactic.Bound
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Metrizable.Uniformity

@[expose] public section

/-!
# Multiplicativity of the singular–cubical comparison

For a space `T` with point `t`, `singularCubicalEquivLast` is a natural bijection
`π (Sing T) (n+1) t ≃ HomotopyGroup (Fin (n+1)) T t` (the `RelStruct₀` quotient against Mathlib's
cubical homotopy group). It sends a pointed singular simplex `p` to the cubical loop
`c ↦ p (Q (hcⁿ⁻¹(c₀, …, cₙ₋₁), cₙ))`, where `Q : Δⁿ × I → Δⁿ⁺¹`,
`(z, s) ↦ (z₀, …, zₙ₋₁, (1 - s) zₙ, s zₙ)` is the last-coordinates prism (vertex order matches
the direction of the last cube coordinate) and `hc` is the chosen homeomorphism of pairs
`(Δⁿ, ∂) ≅ (Iⁿ, ∂)` of `StableAdams.GammaSpaceHomotopyTheory.SingularCube`.

**Exact multiplicativity** (`singularCubicalEquivLast_mul`, all `n`):
`e (a * b) = e b * e a`, where `a * b = mulAt (Fin.last n) a b` is the project's product on `π`
(a `MulStruct a b (a * b) (Fin.last n)`: face `n+2 = a`, face `n = b`, face `n+1 = a * b`) and the
right-hand side is Mathlib's product on `HomotopyGroup` (`⟦f⟧ * ⟦g⟧ = ⟦transAt i g f⟧`). Hence
`singularCubicalMulEquivOp : π ≃* (HomotopyGroup …)ᵐᵒᵖ`, `singularCubicalMulEquivInv : π ≃*
HomotopyGroup …` (`a ↦ (e a)⁻¹`, natural), and in degrees `≥ 2` `singularCubicalMulEquiv`
(the groups being abelian).

This comparison is not proved equal to `SingularCube.singularCubicalEquiv`, which uses the chosen
homeomorphism `hc (n+1)` of `Δⁿ⁺¹`; their relation depends on the degree of an unspecified
self-homeomorphism of `(Iⁿ⁺¹, ∂)`.
-/

open CategoryTheory Simplicial Set
open scoped Topology.Homotopy unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace SingularMul

open SSet KanCx SingularCube

section Join

variable {m d : ℕ}

/-- Coordinates of the join point: the first `m` coordinates of `z`, then the last coordinate of
`z` distributed according to `μ`. -/
noncomputable def jnFun (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1))) :
    Fin (m + (d + 1)) → ℝ :=
  Fin.append (fun i : Fin m => z.1 i.castSucc) (fun i : Fin (d + 1) => μ.1 i * z.1 (Fin.last m))

/-- The join point in `Δ^{m+d}`. -/
noncomputable def jn (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1))) :
    stdSimplex ℝ (Fin (m + (d + 1))) :=
  ⟨jnFun z μ, by
    refine ⟨fun k => ?_, ?_⟩
    · induction k using Fin.addCases with
      | left i => simp only [jnFun, Fin.append_left]; exact z.2.1 _
      | right i => simp only [jnFun, Fin.append_right]; exact mul_nonneg (μ.2.1 _) (z.2.1 _)
    · rw [Fin.sum_univ_add]
      simp only [jnFun, Fin.append_left, Fin.append_right]
      rw [← Finset.sum_mul, μ.2.2, one_mul]
      have h := z.2.2
      rw [Fin.sum_univ_castSucc] at h
      exact h⟩

lemma jn_castAdd (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1))) (i : Fin m) :
    (jn z μ).1 (Fin.castAdd (d + 1) i) = z.1 i.castSucc := by
  simp only [jn, jnFun, Fin.append_left]

lemma jn_natAdd (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1)))
    (i : Fin (d + 1)) : (jn z μ).1 (Fin.natAdd m i) = μ.1 i * z.1 (Fin.last m) := by
  simp only [jn, jnFun, Fin.append_right]

lemma continuous_jn : Continuous fun p : stdSimplex ℝ (Fin (m + 1)) × stdSimplex ℝ (Fin (d + 1)) =>
    jn p.1 p.2 := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  induction k using Fin.addCases with
  | left i =>
    simp only [jnFun, Fin.append_left]
    exact (continuous_apply _).comp (continuous_subtype_val.comp continuous_fst)
  | right i =>
    simp only [jnFun, Fin.append_right]
    exact ((continuous_apply _).comp (continuous_subtype_val.comp continuous_snd)).mul
      ((continuous_apply _).comp (continuous_subtype_val.comp continuous_fst))

/-- Characterisation of a face point. -/
lemma map_succAbove_eq {N : ℕ} (j : Fin (N + 2)) (v : stdSimplex ℝ (Fin (N + 1)))
    (w : stdSimplex ℝ (Fin (N + 2))) (h0 : w.1 j = 0) (h : ∀ i, w.1 (j.succAbove i) = v.1 i) :
    stdSimplex.map (Fin.succAbove j) v = w := by
  apply Subtype.ext
  funext k
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · rw [map_succAbove_apply_self, h0]
  · rw [map_succAbove_apply_succAbove, h]

lemma natAdd_succAbove_castAdd (j : Fin (d + 1 + 1)) (i : Fin m) :
    (Fin.natAdd m j).succAbove (Fin.castAdd (d + 1) i) = Fin.castAdd (d + 1 + 1) i := by
  rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
  rfl

lemma natAdd_succAbove_natAdd (j : Fin (d + 1 + 1)) (i : Fin (d + 1)) :
    (Fin.natAdd m j).succAbove (Fin.natAdd m i) = Fin.natAdd m (j.succAbove i) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_natAdd]
  split_ifs <;> simp_all; omega

/-- Faces of the join in the last coordinates. -/
lemma map_succAbove_jn (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1)))
    (j : Fin (d + 1 + 1)) :
    stdSimplex.map (Fin.succAbove (Fin.natAdd m j : Fin (m + (d + 1) + 1))) (jn z μ) =
      jn z (stdSimplex.map (Fin.succAbove j) μ) := by
  refine map_succAbove_eq _ _ _ ?_ fun i => ?_
  · rw [jn_natAdd, map_succAbove_apply_self, zero_mul]
  · refine Fin.addCases (m := m) (n := d + 1) (fun i => ?_) (fun i => ?_) i
    · rw [natAdd_succAbove_castAdd, jn_castAdd, jn_castAdd]
    · rw [natAdd_succAbove_natAdd, jn_natAdd, jn_natAdd, map_succAbove_apply_succAbove]

/-- A zero coordinate of `z` gives a zero coordinate of the join. -/
lemma jn_exists_zero_of_left (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1)))
    (h : ∃ j, z.1 j = 0) : ∃ k, (jn z μ).1 k = 0 := by
  obtain ⟨j, hj⟩ := h
  induction j using Fin.lastCases with
  | last => exact ⟨Fin.natAdd m 0, by rw [jn_natAdd, hj, mul_zero]⟩
  | cast j => exact ⟨Fin.castAdd (d + 1) j, by rw [jn_castAdd, hj]⟩

lemma jn_exists_zero_of_right (z : stdSimplex ℝ (Fin (m + 1))) (μ : stdSimplex ℝ (Fin (d + 1)))
    (h : ∃ j, μ.1 j = 0) : ∃ k, (jn z μ).1 k = 0 := by
  obtain ⟨j, hj⟩ := h
  exact ⟨Fin.natAdd m j, by rw [jn_natAdd, hj, zero_mul]⟩

end Join
section Prism

/-- The point `(1 - s, s)` of `Δ¹`. -/
noncomputable def seg (s : I) : stdSimplex ℝ (Fin 2) :=
  ⟨![1 - (s : ℝ), s], by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simpa using s.2.2
      · simpa using s.2.1
    · simp [Fin.sum_univ_two]⟩

@[simp] lemma seg_zero' (s : I) : (seg s).1 0 = 1 - (s : ℝ) := rfl
@[simp] lemma seg_one' (s : I) : (seg s).1 1 = s := rfl

lemma continuous_seg : Continuous seg := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  fin_cases k
  · exact continuous_const.sub continuous_subtype_val
  · exact continuous_subtype_val

variable {m : ℕ}

/-- The last-coordinates prism `Δᵐ × I → Δᵐ⁺¹`, `(z, s) ↦ (z₀, …, zₘ₋₁, (1 - s) zₘ, s zₘ)`. -/
noncomputable def Q (x : stdSimplex ℝ (Fin (m + 1)) × I) : stdSimplex ℝ (Fin (m + (1 + 1))) :=
  jn (m := m) (d := 1) x.1 (seg x.2)

lemma continuous_Q : Continuous (Q (m := m)) :=
  continuous_jn.comp (continuous_fst.prodMk (continuous_seg.comp continuous_snd))

lemma Q_exists_zero_of {z : stdSimplex ℝ (Fin (m + 1))} {s : I}
    (h : (∃ j, z.1 j = 0) ∨ s = 0 ∨ s = 1) : ∃ k, (Q (z, s)).1 k = 0 := by
  rcases h with h | rfl | rfl
  · exact jn_exists_zero_of_left _ _ h
  · exact jn_exists_zero_of_right _ _ ⟨1, by simp⟩
  · exact jn_exists_zero_of_right _ _ ⟨0, by simp⟩

lemma Q_exists_zero_iff {z : stdSimplex ℝ (Fin (m + 1))} {s : I} :
    (∃ k, (Q (z, s)).1 k = 0) ↔ (∃ j, z.1 j = 0) ∨ s = 0 ∨ s = 1 := by
  refine ⟨fun ⟨k, hk⟩ => ?_, Q_exists_zero_of⟩
  refine Fin.addCases (m := m) (n := 1 + 1) (fun i => ?_) (fun i => ?_) k hk
  · intro hi
    rw [Q, jn_castAdd] at hi
    exact Or.inl ⟨_, hi⟩
  · intro hi
    rw [Q, jn_natAdd] at hi
    rcases mul_eq_zero.1 hi with h | h
    · fin_cases i
      · right; right
        apply Subtype.ext
        simp only [Fin.zero_eta, seg_zero'] at h
        change (s : ℝ) = 1
        linarith
      · right; left
        apply Subtype.ext
        simpa using h
    · exact Or.inl ⟨_, h⟩

lemma Q_surjective : Function.Surjective (Q (m := m)) := by
  intro w
  set a := w.1 (Fin.natAdd m (0 : Fin (1 + 1)))
  set b := w.1 (Fin.natAdd m (1 : Fin (1 + 1)))
  have ha : 0 ≤ a := w.2.1 _
  have hb : 0 ≤ b := w.2.1 _
  have hw := w.2.2
  rw [Fin.sum_univ_add, Fin.sum_univ_two] at hw
  obtain ⟨z, hz⟩ : ∃ z : stdSimplex ℝ (Fin (m + 1)),
      z.1 = Fin.snoc (fun i : Fin m => w.1 (Fin.castAdd (1 + 1) i)) (a + b) :=
    ⟨⟨Fin.snoc (fun i : Fin m => w.1 (Fin.castAdd (1 + 1) i)) (a + b), by
      refine ⟨fun k => ?_, ?_⟩
      · induction k using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact add_nonneg ha hb
        | cast k => simp only [Fin.snoc_castSucc]; exact w.2.1 _
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        change _ + (a + b) = 1
        linarith⟩, rfl⟩
  have hzl : z.1 (Fin.last m) = a + b := by rw [hz, Fin.snoc_last]
  have hzc : ∀ i : Fin m, z.1 i.castSucc = w.1 (Fin.castAdd (1 + 1) i) := fun i => by
    rw [hz, Fin.snoc_castSucc]
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    refine ⟨(z, 0), Subtype.ext (funext fun k => ?_)⟩
    refine Fin.addCases (m := m) (n := 1 + 1) (fun i => ?_) (fun i => ?_) k
    · rw [Q, jn_castAdd]
      exact hzc i
    · rw [Q, jn_natAdd, hzl, hab, mul_zero]
      fin_cases i
      · exact ha0.symm
      · exact hb0.symm
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    let s : I := ⟨b / (a + b), div_nonneg hb hpos.le, (div_le_one hpos).2 (by linarith)⟩
    refine ⟨(z, s), Subtype.ext (funext fun k => ?_)⟩
    refine Fin.addCases (m := m) (n := 1 + 1) (fun i => ?_) (fun i => ?_) k
    · rw [Q, jn_castAdd]
      exact hzc i
    · rw [Q, jn_natAdd, hzl]
      fin_cases i
      · simp only [Fin.zero_eta, seg_zero']
        change (1 - b / (a + b)) * (a + b) = a
        field_simp
        ring
      · simp only [Fin.mk_one, seg_one']
        change b / (a + b) * (a + b) = b
        field_simp
lemma Q_inj {x y : stdSimplex ℝ (Fin (m + 1)) × I} (h : Q x = Q y) :
    x.1 = y.1 ∧ (x.2 = y.2 ∨ x.1.1 (Fin.last m) = 0) := by
  have hv := congrArg Subtype.val h
  have h0 := congrFun hv (Fin.natAdd m (0 : Fin (1 + 1)))
  have h1 := congrFun hv (Fin.natAdd m (1 : Fin (1 + 1)))
  simp only [Q, jn_natAdd, seg_zero', seg_one'] at h0 h1
  have hl : x.1.1 (Fin.last m) = y.1.1 (Fin.last m) := by linarith
  have hz : x.1 = y.1 := by
    apply Subtype.ext
    funext k
    induction k using Fin.lastCases with
    | last => exact hl
    | cast k =>
      have := congrFun hv (Fin.castAdd (1 + 1) k)
      simpa only [Q, jn_castAdd] using this
  refine ⟨hz, ?_⟩
  by_cases hx : x.1.1 (Fin.last m) = 0
  · exact Or.inr hx
  · left
    rw [← hl] at h1
    exact Subtype.ext (mul_right_cancel₀ hx h1)

/-- The prism, bundled. -/
noncomputable def QC (m : ℕ) : C(stdSimplex ℝ (Fin (m + 1)) × I, stdSimplex ℝ (Fin (m + 1 + 1))) :=
  ⟨Q, continuous_Q⟩

lemma isQuotientMap_Q (m : ℕ) : Topology.IsQuotientMap (QC m) :=
  (continuous_Q.isClosedMap).isQuotientMap continuous_Q Q_surjective

/-- The prism with an extra homotopy parameter. -/
noncomputable def QC' (m : ℕ) :
    C(I × (stdSimplex ℝ (Fin (m + 1)) × I), I × stdSimplex ℝ (Fin (m + 1 + 1))) :=
  ⟨fun x => (x.1, Q x.2), continuous_fst.prodMk (continuous_Q.comp continuous_snd)⟩

lemma isQuotientMap_Q' (m : ℕ) : Topology.IsQuotientMap (QC' m) :=
  ((QC' m).continuous.isClosedMap).isQuotientMap (QC' m).continuous fun w =>
    let ⟨x, hx⟩ := Q_surjective w.2
    ⟨(w.1, x), Prod.ext rfl hx⟩

end Prism

section Cube

variable {n : ℕ}

lemma continuous_init : Continuous (Fin.init : (Fin (n + 1) → I) → (Fin n → I)) :=
  continuous_pi fun _ => continuous_apply _

lemma continuous_snoc : Continuous fun x : (Fin n → I) × I => (Fin.snoc x.1 x.2 : Fin (n + 1) → I) := by
  refine continuous_pi fun i => ?_
  induction i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact continuous_snd
  | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst

lemma mem_boundary_iff (c : Fin (n + 1) → I) :
    c ∈ Cube.boundary (Fin (n + 1)) ↔
      Fin.init c ∈ Cube.boundary (Fin n) ∨ c (Fin.last n) = 0 ∨ c (Fin.last n) = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => exact Or.inr hi
    | cast i => exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | h | h)
    · exact ⟨i.castSucc, hi⟩
    · exact ⟨Fin.last n, Or.inl h⟩
    · exact ⟨Fin.last n, Or.inr h⟩

lemma snoc_mem_boundary_iff (a : Fin n → I) (s : I) :
    (Fin.snoc a s : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) ↔
      a ∈ Cube.boundary (Fin n) ∨ s = 0 ∨ s = 1 := by
  rw [mem_boundary_iff, Fin.init_snoc, Fin.snoc_last]

end Cube

section Loop

variable {T : TopCat.{u}} {t : T} {n : ℕ}

/-- The cube-to-simplex map `Iⁿ⁺¹ → Δⁿ⁺¹`, `c ↦ Q(hcⁿ⁻¹(c₀, …, cₙ₋₁), cₙ)`. -/
noncomputable def ψ (n : ℕ) : C(Fin (n + 1) → I, stdSimplex ℝ (Fin (n + 1 + 1))) :=
  ⟨fun c => Q ((hc n).symm (Fin.init c), c (Fin.last n)),
    continuous_Q.comp (((hc n).symm.continuous.comp continuous_init).prodMk
      (continuous_apply _))⟩

lemma ψ_apply (c : Fin (n + 1) → I) : ψ n c = Q ((hc n).symm (Fin.init c), c (Fin.last n)) := rfl

lemma ψ_boundary {c : Fin (n + 1) → I} (h : c ∈ Cube.boundary (Fin (n + 1))) :
    ∃ k, (ψ n c).1 k = 0 := by
  refine Q_exists_zero_of ?_
  rcases (mem_boundary_iff c).1 h with h | h | h
  · left
    rw [← hc_boundary, Homeomorph.apply_symm_apply]
    exact h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma snoc_boundary_of_Q {z : stdSimplex ℝ (Fin (n + 1))} {s : I}
    (h : ∃ k, (Q (z, s)).1 k = 0) :
    (Fin.snoc (hc n z) s : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) := by
  rw [snoc_mem_boundary_iff, hc_boundary]
  exact Q_exists_zero_iff.1 h

/-- The cubical loop of a pointed singular simplex, through the last-coordinates prism. -/
noncomputable def toLoop' (p : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) :
    Ω^ (Fin (n + 1)) T t :=
  ⟨(sim p.map).comp (ψ n), fun _ hc' => sim_boundary t p _ (ψ_boundary hc')⟩

lemma toLoop'_apply (p : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) (c : Fin (n + 1) → I) :
    toLoop' p c = sim p.map (ψ n c) := rfl

/-- The function on `Δⁿ × I` attached to a cubical loop. -/
noncomputable def gOf (γ : Ω^ (Fin (n + 1)) T t) : C(stdSimplex ℝ (Fin (n + 1)) × I, T) :=
  ⟨fun x => γ (Fin.snoc (hc n x.1) x.2), γ.1.continuous.comp
    (continuous_snoc.comp (((hc n).continuous.comp continuous_fst).prodMk continuous_snd))⟩

lemma gOf_factors (γ : Ω^ (Fin (n + 1)) T t) : Function.FactorsThrough (gOf γ) (QC n) := by
  intro a b hab
  obtain ⟨h1, h2 | h2⟩ := Q_inj hab
  · rw [show a = b from Prod.ext h1 h2]
  · have ha : (Fin.snoc (hc n a.1) a.2 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) :=
      snoc_boundary_of_Q (Q_exists_zero_of (Or.inl ⟨_, h2⟩))
    have hb : (Fin.snoc (hc n b.1) b.2 : Fin (n + 1) → I) ∈ Cube.boundary (Fin (n + 1)) :=
      snoc_boundary_of_Q (Q_exists_zero_of (Or.inl ⟨_, h1 ▸ h2⟩))
    exact (γ.2 _ ha).trans (γ.2 _ hb).symm

/-- The simplex-side continuous map of a cubical loop. -/
noncomputable def GOf (γ : Ω^ (Fin (n + 1)) T t) : C(stdSimplex ℝ (Fin (n + 1 + 1)), T) :=
  (isQuotientMap_Q n).lift (gOf γ) (gOf_factors γ)

lemma GOf_Q (γ : Ω^ (Fin (n + 1)) T t) (x : stdSimplex ℝ (Fin (n + 1)) × I) :
    GOf γ (Q x) = γ (Fin.snoc (hc n x.1) x.2) :=
  congrArg (fun φ : C(_, T) => φ x) ((isQuotientMap_Q n).lift_comp (gOf γ) (gOf_factors γ))

lemma GOf_boundary (γ : Ω^ (Fin (n + 1)) T t) (w : stdSimplex ℝ (Fin (n + 1 + 1)))
    (hw : ∃ k, w.1 k = 0) : GOf γ w = t := by
  obtain ⟨x, rfl⟩ := Q_surjective w
  rw [GOf_Q]
  exact γ.2 _ (snoc_boundary_of_Q hw)

/-- The pointed singular simplex of a cubical loop. -/
noncomputable def ofLoop' (γ : Ω^ (Fin (n + 1)) T t) :
    (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t) where
  map := yonedaEquiv.symm ((T.toSSetObjEquivSet _).symm (GOf γ))
  comm := by
    refine boundary.hom_ext fun j => ?_
    rw [← Category.assoc, boundary.ι_ι, Subcomplex.ofSimplex_ι, comp_const, comp_const]
    apply sim_injective
    ext v
    rw [sim_δ, sim_symm, sim_const]
    exact GOf_boundary γ _ ⟨j, map_succAbove_apply_self j v⟩

lemma sim_ofLoop' (γ : Ω^ (Fin (n + 1)) T t) : sim (ofLoop' γ).map = GOf γ := sim_symm _

lemma toLoop'_ofLoop' (γ : Ω^ (Fin (n + 1)) T t) : toLoop' (ofLoop' γ) = γ := by
  apply GenLoop.ext
  intro c
  rw [toLoop'_apply, sim_ofLoop', ψ_apply, GOf_Q]
  simp only [Homeomorph.apply_symm_apply, Fin.snoc_init_self]

lemma ofLoop'_toLoop' (p : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) :
    ofLoop' (toLoop' p) = p := by
  ext : 1
  apply sim_injective
  rw [sim_ofLoop']
  ext w
  obtain ⟨x, rfl⟩ := Q_surjective w
  rw [GOf_Q, toLoop'_apply, ψ_apply]
  simp only [Fin.init_snoc, Homeomorph.symm_apply_apply, Fin.snoc_last]

/-- Pointed singular `(n+1)`-simplices are cubical loops (last-coordinates prism model). -/
noncomputable def loopEquiv' : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t) ≃ Ω^ (Fin (n + 1)) T t where
  toFun := toLoop'
  invFun := ofLoop'
  left_inv := ofLoop'_toLoop'
  right_inv := toLoop'_ofLoop'

end Loop
section Rel

variable {T : TopCat.{u}} {t : T} {n : ℕ}

/-- Homotopy of singular simplices relative to the topological boundary of `Δⁿ⁺¹`. -/
def RelH (p q : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) : Prop :=
  ∃ K : C(I × stdSimplex ℝ (Fin (n + 1 + 1)), T), (∀ w, K (0, w) = sim p.map w) ∧
    (∀ w, K (1, w) = sim q.map w) ∧ ∀ u w, (∃ j, w.1 j = 0) → K (u, w) = t

lemma relH_iff_rel (p q : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) :
    RelH p q ↔ Nonempty (RelStruct₀ p q) := by
  rw [rel_iff]
  constructor
  · rintro ⟨K, h0, h1, hb⟩
    refine ⟨{
      toFun := fun x => K (x.1, (hc (n + 1)).symm x.2)
      continuous_toFun := K.continuous.comp
        (continuous_fst.prodMk ((hc (n + 1)).symm.continuous.comp continuous_snd))
      map_zero_left := fun c => h0 _
      map_one_left := fun c => h1 _
      prop' := fun s c hc' => ?_ }⟩
    have hz : ∃ j, ((hc (n + 1)).symm c).1 j = 0 := by
      rw [← hc_boundary, Homeomorph.apply_symm_apply]; exact hc'
    change K (s, _) = sim p.map ((hc (n + 1)).symm c)
    rw [hb _ _ hz, sim_boundary t p _ hz]
  · rintro ⟨F⟩
    refine ⟨⟨fun x => F (x.1, hc (n + 1) x.2), F.continuous.comp
      (continuous_fst.prodMk ((hc (n + 1)).continuous.comp continuous_snd))⟩, fun w => ?_,
      fun w => ?_, fun u w hw => ?_⟩
    · change F (0, _) = _
      rw [F.apply_zero]
      change sim p.map ((hc (n + 1)).symm (hc (n + 1) w)) = _
      rw [Homeomorph.symm_apply_apply]
    · change F (1, _) = _
      rw [F.apply_one]
      change sim q.map ((hc (n + 1)).symm (hc (n + 1) w)) = _
      rw [Homeomorph.symm_apply_apply]
    · have hb : hc (n + 1) w ∈ Cube.boundary (Fin (n + 1)) := (hc_boundary _ w).2 hw
      change F (u, _) = t
      rw [show F (u, hc (n + 1) w) = _ from F.eq_fst u hb]
      change sim p.map ((hc (n + 1)).symm (hc (n + 1) w)) = t
      rw [Homeomorph.symm_apply_apply]
      exact sim_boundary t p _ hw

lemma relH_iff_loop (p q : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) :
    RelH p q ↔ (toLoop' p).1.HomotopicRel (toLoop' q).1 (Cube.boundary (Fin (n + 1))) := by
  constructor
  · rintro ⟨K, h0, h1, hb⟩
    refine ⟨{
      toFun := fun x => K (x.1, ψ n x.2)
      continuous_toFun := K.continuous.comp
        (continuous_fst.prodMk ((ψ n).continuous.comp continuous_snd))
      map_zero_left := fun c => h0 _
      map_one_left := fun c => h1 _
      prop' := fun s c hc' => ?_ }⟩
    change K (s, _) = sim p.map (ψ n c)
    rw [hb _ _ (ψ_boundary hc'), sim_boundary t p _ (ψ_boundary hc')]
  · rintro ⟨F⟩
    let g : C(I × (stdSimplex ℝ (Fin (n + 1)) × I), T) :=
      ⟨fun x => F (x.1, Fin.snoc (hc n x.2.1) x.2.2), F.continuous.comp (continuous_fst.prodMk
        (continuous_snoc.comp (((hc n).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))))⟩
    have hbd : ∀ (u : I) (z : stdSimplex ℝ (Fin (n + 1))) (s : I),
        (∃ k, (Q (z, s)).1 k = 0) → g (u, z, s) = t := by
      intro u z s h
      have hb := snoc_boundary_of_Q h
      change F (u, _) = t
      rw [show F (u, Fin.snoc (hc n z) s) = _ from F.eq_fst u hb]
      exact (toLoop' p).2 _ hb
    have hfac : Function.FactorsThrough g (QC' n) := by
      intro a b hab
      have h1 := congrArg Prod.fst hab
      have h2 := congrArg Prod.snd hab
      change a.1 = b.1 at h1
      change Q a.2 = Q b.2 at h2
      obtain ⟨h3, h4 | h4⟩ := Q_inj h2
      · rw [show a = b from Prod.ext h1 (Prod.ext h3 h4)]
      · rw [hbd _ _ _ (Q_exists_zero_of (Or.inl ⟨_, h4⟩)),
          hbd _ _ _ (Q_exists_zero_of (Or.inl ⟨_, h3 ▸ h4⟩))]
    let K := (isQuotientMap_Q' n).lift g hfac
    have hK : ∀ x, K (x.1, Q x.2) = g x := fun x =>
      congrArg (fun φ : C(_, T) => φ x) ((isQuotientMap_Q' n).lift_comp g hfac)
    have hpq : ∀ (r : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t))
        (z : stdSimplex ℝ (Fin (n + 1))) (s : I),
        toLoop' r (Fin.snoc (hc n z) s) = sim r.map (Q (z, s)) := by
      intro r z s
      rw [toLoop'_apply, ψ_apply, Fin.init_snoc, Homeomorph.symm_apply_apply, Fin.snoc_last]
    refine ⟨K, fun w => ?_, fun w => ?_, fun u w hw => ?_⟩
    · obtain ⟨x, rfl⟩ := Q_surjective w
      refine (hK ((0 : I), x)).trans ?_
      change F (0, _) = _
      rw [F.apply_zero]
      exact hpq p x.1 x.2
    · obtain ⟨x, rfl⟩ := Q_surjective w
      refine (hK ((1 : I), x)).trans ?_
      change F (1, _) = _
      rw [F.apply_one]
      exact hpq q x.1 x.2
    · obtain ⟨x, rfl⟩ := Q_surjective w
      refine (hK (u, x)).trans ?_
      exact hbd _ _ _ hw

/-- **The singular–cubical comparison through the last-coordinates prism**:
`π (Sing T) (n+1) t ≃ π_{n+1}(T, t)`. -/
noncomputable def singularCubicalEquivLast :
    π (TopCat.toSSet.obj T) (n + 1) (y0 t) ≃ HomotopyGroup (Fin (n + 1)) T t :=
  Quotient.congr loopEquiv' fun p q => (relH_iff_rel p q).symm.trans (relH_iff_loop p q)

lemma singularCubicalEquivLast_mk (p : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)) :
    singularCubicalEquivLast (π.mk p) = Quotient.mk _ (toLoop' p) := rfl

end Rel
section Mul

/-! ### The three edges of `Δ²` and the composite -/

/-- The edge of `Δ²` opposite the vertex `k`, parametrised in vertex order. -/
noncomputable def lam (k : Fin 3) (s : I) : stdSimplex ℝ (Fin 3) :=
  stdSimplex.map (Fin.succAbove k) (seg s)

lemma continuous_lam (k : Fin 3) : Continuous (lam k) :=
  (stdSimplex.continuous_map _).comp continuous_seg

lemma lam_zero_apply (s : I) : (lam 0 s).1 = ![0, 1 - (s : ℝ), s] := by
  have := map_succAbove_eq (0 : Fin 3) (seg s) ⟨![0, 1 - (s : ℝ), s], by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simp
      · simpa using s.2.2
      · simpa using s.2.1
    · simp [Fin.sum_univ_three]⟩ rfl (fun i => by fin_cases i <;> rfl)
  exact congrArg Subtype.val this

lemma lam_one_apply (s : I) : (lam 1 s).1 = ![1 - (s : ℝ), 0, s] := by
  have := map_succAbove_eq (1 : Fin 3) (seg s) ⟨![1 - (s : ℝ), 0, s], by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simpa using s.2.2
      · simp
      · simpa using s.2.1
    · simp [Fin.sum_univ_three]⟩ rfl (fun i => by fin_cases i <;> rfl)
  exact congrArg Subtype.val this

lemma lam_two_apply (s : I) : (lam 2 s).1 = ![1 - (s : ℝ), s, 0] := by
  have := map_succAbove_eq (2 : Fin 3) (seg s) ⟨![1 - (s : ℝ), s, 0], by
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · simpa using s.2.2
      · simpa using s.2.1
      · simp
    · simp [Fin.sum_univ_three]⟩ rfl (fun i => by fin_cases i <;> rfl)
  exact congrArg Subtype.val this

lemma lam_two_one_eq : lam 2 1 = lam 0 0 := by
  apply Subtype.ext
  rw [lam_two_apply, lam_zero_apply]
  simp

/-- The edge from vertex `0` to vertex `1`. -/
noncomputable def P2 : Path (lam 2 0) (lam 2 1) where
  toFun := lam 2
  continuous_toFun := continuous_lam 2
  source' := rfl
  target' := rfl

/-- The edge from vertex `1` to vertex `2`. -/
noncomputable def P0 : Path (lam 2 1) (lam 0 1) where
  toFun := lam 0
  continuous_toFun := continuous_lam 0
  source' := lam_two_one_eq.symm
  target' := rfl

/-- The composite edge path `0 → 1 → 2`. -/
noncomputable def kap : Path (lam 2 0) (lam 0 1) := P2.trans P0

/-- The straight-line homotopy in `Δ²` from the edge `0 → 2` to the composite `0 → 1 → 2`. -/
noncomputable def lin (x : I × I) : stdSimplex ℝ (Fin 3) :=
  ⟨(1 - (x.1 : ℝ)) • (lam 1 x.2).1 + (x.1 : ℝ) • (kap x.2).1,
    convex_stdSimplex ℝ (Fin 3) (lam 1 x.2).2 (kap x.2).2 (sub_nonneg.2 x.1.2.2) x.1.2.1
      (by ring)⟩

lemma continuous_lin : Continuous lin := by
  refine Continuous.subtype_mk ?_ _
  refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
    (continuous_subtype_val.comp ((continuous_lam 1).comp continuous_snd))).add
    ((continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp (kap.continuous.comp continuous_snd)))

lemma lin_apply (x : I × I) (k : Fin 3) :
    (lin x).1 k = (1 - (x.1 : ℝ)) * (lam 1 x.2).1 k + x.1 * (kap x.2).1 k := rfl

lemma lin_zero (s : I) : lin (0, s) = lam 1 s := by
  apply Subtype.ext; funext k; rw [lin_apply]; simp

lemma lin_one (s : I) : lin (1, s) = kap s := by
  apply Subtype.ext; funext k; rw [lin_apply]; simp

lemma lin_left (u : I) : (lin (u, 0)).1 1 = 0 ∧ (lin (u, 0)).1 2 = 0 := by
  have hk : kap 0 = lam 2 0 := kap.source
  rw [lin_apply, lin_apply, hk, lam_one_apply, lam_two_apply]
  simp

lemma lin_right (u : I) : (lin (u, 1)).1 0 = 0 ∧ (lin (u, 1)).1 1 = 0 := by
  have hk : kap 1 = lam 0 1 := kap.target
  rw [lin_apply, lin_apply, hk, lam_one_apply, lam_zero_apply]
  simp

/-! ### Values of a singular simplex -/

variable {T : TopCat.{u}} {t : T} {n : ℕ}

lemma sim_eq_of_two_zero {N : ℕ} (ms : Δ[N + 1] ⟶ TopCat.toSSet.obj T) (j : Fin (N + 2))
    (hface : ∀ v : stdSimplex ℝ (Fin (N + 1)), (∃ k, v.1 k = 0) →
      sim (stdSimplex.δ j ≫ ms) v = t)
    (w : stdSimplex ℝ (Fin (N + 2))) (hj : w.1 j = 0) (k : Fin (N + 2)) (hk : w.1 k = 0)
    (hjk : j ≠ k) : sim ms w = t := by
  obtain ⟨v, rfl⟩ := exists_face_preimage j w hj
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hjk.symm
  rw [← sim_δ]
  exact hface v ⟨k', by rwa [map_succAbove_apply_succAbove] at hk⟩

lemma sim_eq_of_const_face {N : ℕ} (ms : Δ[N + 1] ⟶ TopCat.toSSet.obj T) (j : Fin (N + 2))
    (hconst : stdSimplex.δ j ≫ ms = SSet.const (y0 t))
    (w : stdSimplex ℝ (Fin (N + 2))) (hj : w.1 j = 0) : sim ms w = t := by
  obtain ⟨v, rfl⟩ := exists_face_preimage j w hj
  rw [← sim_δ, hconst, sim_const]

lemma sim_face_jn (ms : Δ[n + 2] ⟶ TopCat.toSSet.obj T) (k : Fin 3)
    (f : Δ[n + 1] ⟶ TopCat.toSSet.obj T)
    (hf : stdSimplex.δ (Fin.natAdd n k : Fin (n + 2 + 1)) ≫ ms = f)
    (z : stdSimplex ℝ (Fin (n + 1))) (s : I) :
    sim f (jn (m := n) (d := 1) z (seg s)) = sim ms (jn (m := n) (d := 2) z (lam k s)) := by
  rw [← hf, sim_δ]
  exact congrArg (sim ms) (map_succAbove_jn z (seg s) k)

/-! ### The multiplicativity homotopy -/

lemma last_castSucc_castSucc : ((Fin.last n).castSucc.castSucc : Fin (n + 2 + 1)) =
    Fin.natAdd n (0 : Fin 3) := Fin.ext (by simp)

lemma last_castSucc_succ : ((Fin.last n).castSucc.succ : Fin (n + 2 + 1)) =
    Fin.natAdd n (1 : Fin 3) := Fin.ext (by simp)

lemma last_succ_succ : ((Fin.last n).succ.succ : Fin (n + 2 + 1)) =
    Fin.natAdd n (2 : Fin 3) := Fin.ext (by simp)

lemma transAt_last_apply (f g : Ω^ (Fin (n + 1)) T t) (c : Fin (n + 1) → I) :
    GenLoop.transAt (Fin.last n) f g c =
      if (c (Fin.last n) : ℝ) ≤ 1 / 2
      then f (Function.update c (Fin.last n) (Set.projIcc 0 1 zero_le_one (2 * c (Fin.last n))))
      else g (Function.update c (Fin.last n)
        (Set.projIcc 0 1 zero_le_one (2 * c (Fin.last n) - 1))) := rfl

/-- The parametrisation `I × Iⁿ⁺¹ → Δⁿ⁺²` of the multiplicativity homotopy. -/
noncomputable def hpar (n : ℕ) : C(I × (Fin (n + 1) → I), stdSimplex ℝ (Fin (n + 2 + 1))) :=
  ⟨fun x => jn (m := n) (d := 2) ((hc n).symm (Fin.init x.2)) (lin (x.1, x.2 (Fin.last n))),
    continuous_jn.comp
      (((hc n).symm.continuous.comp (continuous_init.comp continuous_snd)).prodMk
        (continuous_lin.comp (continuous_fst.prodMk
          ((continuous_apply (Fin.last n)).comp continuous_snd))))⟩

lemma hpar_apply (x : I × (Fin (n + 1) → I)) :
    hpar n x = jn (m := n) (d := 2) ((hc n).symm (Fin.init x.2)) (lin (x.1, x.2 (Fin.last n))) :=
  rfl

/-- **The key homotopy**: for a `MulStruct p q r (Fin.last n)`, the loop of `r` is homotopic
relative to the boundary to the concatenation, in the last cube coordinate, of the loops of
`p` and `q` (in this order). -/
theorem toLoop'_homotopic_transAt {p q r : (TopCat.toSSet.obj T).PtSimplex (n + 1) (y0 t)}
    (ms : PtSimplex.MulStruct p q r (Fin.last n)) :
    (toLoop' r).1.HomotopicRel (GenLoop.transAt (Fin.last n) (toLoop' p) (toLoop' q)).1
      (Cube.boundary (Fin (n + 1))) := by
  have hq : stdSimplex.δ (Fin.natAdd n (0 : Fin 3) : Fin (n + 2 + 1)) ≫ ms.map = q.map := by
    rw [← last_castSucc_castSucc]; exact ms.δ_castSucc_castSucc_map
  have hr : stdSimplex.δ (Fin.natAdd n (1 : Fin 3) : Fin (n + 2 + 1)) ≫ ms.map = r.map := by
    rw [← last_castSucc_succ]; exact ms.δ_succ_castSucc_map
  have hp : stdSimplex.δ (Fin.natAdd n (2 : Fin 3) : Fin (n + 2 + 1)) ≫ ms.map = p.map := by
    rw [← last_succ_succ]; exact ms.δ_succ_succ_map
  -- boundary values of `ms`
  have hfq : ∀ v : stdSimplex ℝ (Fin (n + 2)), (∃ k, v.1 k = 0) →
      sim (stdSimplex.δ (Fin.natAdd n (0 : Fin 3) : Fin (n + 2 + 1)) ≫ ms.map) v = t := by
    intro v hv; rw [hq]; exact sim_boundary t q v hv
  have hfp : ∀ v : stdSimplex ℝ (Fin (n + 2)), (∃ k, v.1 k = 0) →
      sim (stdSimplex.δ (Fin.natAdd n (2 : Fin 3) : Fin (n + 2 + 1)) ≫ ms.map) v = t := by
    intro v hv; rw [hp]; exact sim_boundary t p v hv
  have hbd : ∀ (z : stdSimplex ℝ (Fin (n + 1))) (μ : stdSimplex ℝ (Fin 3)),
      ((∃ j, z.1 j = 0) ∨ (μ.1 1 = 0 ∧ μ.1 2 = 0) ∨ (μ.1 0 = 0 ∧ μ.1 1 = 0)) →
      sim ms.map (jn (m := n) (d := 2) z μ) = t := by
    rintro z μ (⟨j, hj⟩ | ⟨h1, h2⟩ | ⟨h0, h1⟩)
    · induction j using Fin.lastCases with
      | last =>
        refine sim_eq_of_two_zero ms.map _ hfq (jn (m := n) (d := 2) z μ) ?_ (Fin.natAdd n (1 : Fin 3)) ?_ ?_
        · rw [jn_natAdd, hj, mul_zero]
        · rw [jn_natAdd, hj, mul_zero]
        · simp [Fin.ext_iff]
      | cast j =>
        refine sim_eq_of_const_face ms.map (Fin.castAdd (2 + 1) j) ?_ (jn (m := n) (d := 2) z μ) ?_
        · exact ms.δ_map_of_lt _ (by simp [Fin.lt_def])
        · rw [jn_castAdd, hj]
    · refine sim_eq_of_two_zero ms.map _ hfp (jn (m := n) (d := 2) z μ) ?_ (Fin.natAdd n (1 : Fin 3)) ?_ ?_
      · rw [jn_natAdd, h2, zero_mul]
      · rw [jn_natAdd, h1, zero_mul]
      · simp [Fin.ext_iff]
    · refine sim_eq_of_two_zero ms.map _ hfq (jn (m := n) (d := 2) z μ) ?_ (Fin.natAdd n (1 : Fin 3)) ?_ ?_
      · rw [jn_natAdd, h0, zero_mul]
      · rw [jn_natAdd, h1, zero_mul]
      · simp [Fin.ext_iff]
  refine ⟨{
    toFun := fun x => sim ms.map (hpar n x)
    continuous_toFun := ((sim ms.map).comp (hpar n)).continuous
    map_zero_left := fun c => ?_
    map_one_left := fun c => ?_
    prop' := fun u c hc' => ?_ }⟩
  · change sim ms.map (hpar n (0, c)) = sim r.map (Q _)
    rw [hpar_apply, lin_zero, Q, sim_face_jn ms.map 1 r.map hr]
  · change sim ms.map (hpar n (1, c)) =
      GenLoop.transAt (Fin.last n) (toLoop' p) (toLoop' q) c
    rw [hpar_apply, lin_one, transAt_last_apply, kap, Path.trans_apply]
    split_ifs with h
    · rw [toLoop'_apply, ψ_apply, Fin.init_update_last, Function.update_self, Q,
        sim_face_jn ms.map 2 p.map hp, Set.projIcc_of_mem]
      rfl
    · rw [toLoop'_apply, ψ_apply, Fin.init_update_last, Function.update_self, Q,
        sim_face_jn ms.map 0 q.map hq, Set.projIcc_of_mem]
      rfl
  · change sim ms.map (hpar n (u, c)) = sim r.map (ψ n c)
    rw [sim_boundary t r _ (ψ_boundary hc'), hpar_apply]
    refine hbd _ _ ?_
    rcases (mem_boundary_iff c).1 hc' with h | h | h
    · left
      rw [← hc_boundary, Homeomorph.apply_symm_apply]
      exact h
    · right; left
      have := lin_left u; rw [← h] at this; exact this
    · right; right
      have := lin_right u; rw [← h] at this; exact this

end Mul
section MapGroup

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {N : Type*} [DecidableEq N]

lemma genLoopMap_transAt (f : C(X, Y)) (x : X) (i : N) (p q : Ω^ N X x) :
    genLoopMap f x (GenLoop.transAt i p q) =
      GenLoop.transAt i (genLoopMap f x p) (genLoopMap f x q) :=
  GenLoop.ext _ _ fun c => by
    change f (GenLoop.transAt i p q c) = GenLoop.transAt i (genLoopMap f x p) (genLoopMap f x q) c
    simp only [GenLoop.transAt, GenLoop.coe_copy]
    split_ifs <;> rfl

lemma homotopyGroupMap_mul [Nonempty N] (f : C(X, Y)) (x : X) (a b : HomotopyGroup N X x) :
    homotopyGroupMap N f x (a * b) = homotopyGroupMap N f x a * homotopyGroupMap N f x b := by
  induction a using Quotient.inductionOn with
  | h p =>
  induction b using Quotient.inductionOn with
  | h q =>
  have i : N := Classical.arbitrary N
  have e1 := HomotopyGroup.mul_spec (N := N) (X := X) (x := x) (i := i) (p := p) (q := q)
  have e2 := HomotopyGroup.mul_spec (N := N) (X := Y) (x := f x) (i := i)
    (p := genLoopMap f x p) (q := genLoopMap f x q)
  refine (congrArg (homotopyGroupMap N f x) e1).trans (Eq.trans ?_ e2.symm)
  rw [homotopyGroupMap_mk, genLoopMap_transAt]

end MapGroup

section Group

variable {T : TopCat.{u}} {t : T} {n : ℕ}

/-- **Multiplication reversal.** With `π`'s product `a * b = mulAt (Fin.last _) a b` (a
`MulStruct` with face `n + 2 = a`, face `n = b`, face `n + 1 = a * b`) and Mathlib's cubical
product (`⟦f⟧ * ⟦g⟧ = ⟦transAt i g f⟧`), the comparison reverses products. -/
theorem singularCubicalEquivLast_mul (a b : π (TopCat.toSSet.obj T) (n + 1) (y0 t)) :
    singularCubicalEquivLast (a * b) = singularCubicalEquivLast b * singularCubicalEquivLast a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, rfl⟩ := π.mk_surjective b
  change singularCubicalEquivLast (π.mk (mul' p q (Fin.last n))) = _
  have e := HomotopyGroup.mul_spec (N := Fin (n + 1)) (X := T) (x := t) (i := Fin.last n)
    (p := toLoop' q) (q := toLoop' p)
  rw [singularCubicalEquivLast_mk, singularCubicalEquivLast_mk, singularCubicalEquivLast_mk]
  exact (Quotient.sound (toLoop'_homotopic_transAt (mulStruct p q (Fin.last n)))).trans e.symm

/-- The comparison as a group isomorphism onto the opposite of the cubical homotopy group. -/
noncomputable def singularCubicalMulEquivOp :
    π (TopCat.toSSet.obj T) (n + 1) (y0 t) ≃* (HomotopyGroup (Fin (n + 1)) T t)ᵐᵒᵖ where
  toEquiv := singularCubicalEquivLast.trans MulOpposite.opEquiv
  map_mul' a b := by
    change MulOpposite.op _ = MulOpposite.op _ * MulOpposite.op _
    rw [singularCubicalEquivLast_mul, MulOpposite.op_mul]

lemma singularCubicalMulEquivOp_apply (a : π (TopCat.toSSet.obj T) (n + 1) (y0 t)) :
    singularCubicalMulEquivOp a = MulOpposite.op (singularCubicalEquivLast a) := rfl

end Group

end SingularMul

end StableAdams.GammaSpaceHomotopyTheory
