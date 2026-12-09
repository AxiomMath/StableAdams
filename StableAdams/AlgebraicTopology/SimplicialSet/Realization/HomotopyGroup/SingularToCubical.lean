module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyGroup.StickBreaking
public import Mathlib.Tactic.Bound
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# The singular-to-cubical anti-isomorphism

For a space `T` with point `t`, precomposition with the stick-breaking map `sb : Iⁿ → Δⁿ`
(`StableAdams.ArithmeticFractureSquare.SimplicialModel.StickBreaking.sb`) sends a pointed singular simplex
`p : Δ[n] ⟶ Sing T` to the cubical loop `sim p ∘ sb`. This descends to a bijection
`cubeMap : π (Sing T) n t → π_n^□(T, t)` (`cubeMap_bijective`) from the `RelStruct₀` quotient of
`StableAdams.GammaSpaceHomotopyTheory.KanCx.π` to Mathlib's cubical `HomotopyGroup (Fin n) T t`, and in positive degrees
it reverses products: `cubeMap (a * b) = cubeMap b * cubeMap a` (`cubeMap_mul`).

This is the singular-to-cubical comparison
(`e(ab) = e(b) e(a)`) for the singular functor `TopCat.toSSet` of Mathlib. The comparison
`StableAdams.GammaSpaceHomotopyTheory.SingularCube.singularCubicalEquiv` is built from a
homeomorphism `Δⁿ ≅ Iⁿ` chosen by
`Classical.choose`, so its behaviour on products cannot be determined; the explicit map `sb`
replaces it here.
-/

open CategoryTheory Simplicial Set Topology unitInterval
open scoped Topology.Homotopy

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialModel

namespace CubeComparison

open SSet SSet.PtSimplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.GammaSpaceHomotopyTheory.SingularCube StickBreaking

variable {T : TopCat.{u}} {t : T} {n : ℕ}

/-- The cubical loop `sim p ∘ sb` of a pointed singular simplex. -/
noncomputable def cubeLoop (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) : Ω^ (Fin n) T t :=
  ⟨(sim p.map).comp (sbC n), fun c hc' => sim_boundary t p _ ((sb_mem_boundary_iff c).2 hc')⟩

lemma cubeLoop_apply (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) (c : Fin n → I) :
    cubeLoop p c = sim p.map (sb c) := rfl

/-- A simplicial relation gives a homotopy of cubical loops relative to the boundary. -/
noncomputable def homotopyOfRel {p q : (TopCat.toSSet.obj T).PtSimplex n (y0 t)}
    (r : KanCx.RelStruct₀ p q) :
    ContinuousMap.HomotopyRel (cubeLoop p).1 (cubeLoop q).1 (Cube.boundary (Fin n)) where
  toFun x := sim r.map (prismMap n (sb x.2, x.1))
  continuous_toFun := (sim r.map).continuous.comp ((continuous_prismMap n).comp
    ((continuous_sb.comp continuous_snd).prodMk continuous_fst))
  map_zero_left c := by
    change sim r.map (prismMap n (sb c, 0)) = sim p.map (sb c)
    rw [prismMap_zero, ← sim_δ]
    exact congrArg (fun f => sim f (sb c)) r.δ_castSucc_map
  map_one_left c := by
    change sim r.map (prismMap n (sb c, 1)) = sim q.map (sb c)
    rw [prismMap_one, ← sim_δ]
    exact congrArg (fun f => sim f (sb c)) r.δ_succ_map
  prop' s c hc' := by
    have hb : ∃ j, (sb c).1 j = 0 := (sb_mem_boundary_iff c).2 hc'
    change sim r.map (prismMap n (sb c, s)) = sim p.map (sb c)
    rw [sim_boundary t p _ hb]
    refine sim_prism_boundary (fun z hz => ?_) (fun j hj => r.δ_map_of_gt j hj) _ hb s
    rw [← sim_δ]
    have := congrArg (fun f => sim f z) r.δ_castSucc_map
    exact this.trans (sim_boundary t p z hz)

lemma hc_symm_mem_boundary {c : Fin n → I} (hc' : c ∈ Cube.boundary (Fin n)) :
    ∃ j, ((hc n).symm c).1 j = 0 := by
  rw [← hc_boundary, Homeomorph.apply_symm_apply]; exact hc'

/-- A homotopy of cubical loops relative to the boundary gives a simplicial relation. -/
lemma rel_of_homotopy {p q : (TopCat.toSSet.obj T).PtSimplex n (y0 t)}
    (H : ContinuousMap.HomotopyRel (cubeLoop p).1 (cubeLoop q).1 (Cube.boundary (Fin n))) :
    Nonempty (KanCx.RelStruct₀ p q) := by
  let Φ : C((Fin n → I) × I, stdSimplex ℝ (Fin (n + 1)) × I) :=
    ⟨fun x => (sb x.1, x.2), (continuous_sb.comp continuous_fst).prodMk continuous_snd⟩
  have hΦ : Function.Surjective Φ := fun z => by
    obtain ⟨y, hy⟩ := sb_surjective z.1
    exact ⟨(y, z.2), Prod.ext hy rfl⟩
  have hq : IsQuotientMap Φ := (Φ.continuous.isClosedMap).isQuotientMap Φ.continuous hΦ
  let g : C((Fin n → I) × I, T) :=
    ⟨fun x => H (x.2, x.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have hbd : ∀ c s, c ∈ Cube.boundary (Fin n) → g (c, s) = t := fun c s hc' =>
    (H.prop' s c hc').trans ((cubeLoop p).2 c hc')
  have hfac : Function.FactorsThrough g Φ := by
    intro a b hab
    have h1 : sb a.1 = sb b.1 := congrArg Prod.fst hab
    have h2 : a.2 = b.2 := by have := congrArg Prod.snd hab; exact this
    rcases sb_fibre h1 with h | ⟨ha, hb⟩
    · rw [show a = b from Prod.ext h h2]
    · rw [show a = (a.1, a.2) from rfl, show b = (b.1, b.2) from rfl, hbd _ _ ha, hbd _ _ hb]
  let G := hq.lift g hfac
  have hG : ∀ x, G (Φ x) = g x := fun x =>
    congrArg (fun φ : C(_, T) => φ x) (hq.lift_comp g hfac)
  let F : ContinuousMap.HomotopyRel (toLoop p).1 (toLoop q).1 (Cube.boundary (Fin n)) :=
    { toFun := fun x => G ((hc n).symm x.2, x.1)
      continuous_toFun := G.continuous.comp
        (((hc n).symm.continuous.comp continuous_snd).prodMk continuous_fst)
      map_zero_left := fun c => by
        obtain ⟨y, hy⟩ := sb_surjective ((hc n).symm c)
        change G ((hc n).symm c, 0) = sim p.map ((hc n).symm c)
        rw [← hy]
        exact (hG (y, 0)).trans (H.apply_zero y)
      map_one_left := fun c => by
        obtain ⟨y, hy⟩ := sb_surjective ((hc n).symm c)
        change G ((hc n).symm c, 1) = sim q.map ((hc n).symm c)
        rw [← hy]
        exact (hG (y, 1)).trans (H.apply_one y)
      prop' := fun s c hc' => by
        obtain ⟨y, hy⟩ := sb_surjective ((hc n).symm c)
        have hb := hc_symm_mem_boundary hc'
        have hyb : y ∈ Cube.boundary (Fin n) := (sb_mem_boundary_iff y).1 (by rw [hy]; exact hb)
        change G ((hc n).symm c, s) = sim p.map ((hc n).symm c)
        rw [sim_boundary t p _ hb, ← hy]
        exact (hG (y, s)).trans (hbd y s hyb) }
  exact ⟨relOfHomotopy F⟩

/-- The relations correspond. -/
lemma rel_iff (p q : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) :
    Nonempty (KanCx.RelStruct₀ p q) ↔
      (cubeLoop p).1.HomotopicRel (cubeLoop q).1 (Cube.boundary (Fin n)) :=
  ⟨fun ⟨r⟩ => ⟨homotopyOfRel r⟩, fun ⟨H⟩ => rel_of_homotopy H⟩

/-- Every cubical loop is `sim p ∘ sb` for a pointed singular simplex `p`. -/
lemma exists_cubeLoop_eq (γ : Ω^ (Fin n) T t) :
    ∃ p : (TopCat.toSSet.obj T).PtSimplex n (y0 t), cubeLoop p = γ := by
  have hq : IsQuotientMap (sbC n) :=
    (continuous_sb.isClosedMap).isQuotientMap continuous_sb sb_surjective
  have hfac : Function.FactorsThrough γ.1 (sbC n) := fun a b hab => by
    rcases sb_fibre hab with h | ⟨ha, hb⟩
    · rw [h]
    · exact (γ.2 a ha).trans (γ.2 b hb).symm
  let g := hq.lift γ.1 hfac
  have hg : ∀ y, g (sb y) = γ y := fun y =>
    congrArg (fun φ : C(_, T) => φ y) (hq.lift_comp γ.1 hfac)
  let γ' : Ω^ (Fin n) T t := ⟨g.comp (hc n).symm, fun c hc' => by
    obtain ⟨y, hy⟩ := sb_surjective ((hc n).symm c)
    have hyb := (sb_mem_boundary_iff y).1 (by rw [hy]; exact hc_symm_mem_boundary hc')
    change g ((hc n).symm c) = t
    rw [← hy, hg]; exact γ.2 y hyb⟩
  refine ⟨ofLoop γ', GenLoop.ext _ _ fun y => ?_⟩
  change sim (ofLoop γ').map (sb y) = γ y
  rw [sim_ofLoop]
  change g ((hc n).symm (hc n (sb y))) = γ y
  rw [Homeomorph.symm_apply_apply, hg]

variable (t n) in
/-- **The singular-to-cubical comparison** `e : π (Sing T) n t → π_n^□(T, t)`, `[p] ↦ [sim p ∘ sb]`. -/
noncomputable def cubeMap : π (TopCat.toSSet.obj T) n (y0 t) → HomotopyGroup (Fin n) T t :=
  Quotient.map cubeLoop fun p q h => (rel_iff p q).1 h

lemma cubeMap_mk (p : (TopCat.toSSet.obj T).PtSimplex n (y0 t)) :
    cubeMap t n (π.mk p) = Quotient.mk _ (cubeLoop p) := rfl

lemma cubeMap_bijective : Function.Bijective (cubeMap t n) := by
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨p, rfl⟩ := π.mk_surjective a
    obtain ⟨q, rfl⟩ := π.mk_surjective b
    rw [cubeMap_mk, cubeMap_mk] at hab
    exact π.mk_eq_mk_iff.2 ((rel_iff p q).2 (Quotient.exact hab))
  · obtain ⟨γ, rfl⟩ := Quotient.mk_surjective c
    obtain ⟨p, hp⟩ := exists_cubeLoop_eq γ
    exact ⟨π.mk p, by rw [cubeMap_mk, hp]⟩

/-! ### Products are reversed -/

section Mul

variable {m : ℕ}

/-- First coordinate of the triangle homotopy from the edge `A → C` to the path `A → B → C`. -/
noncomputable def triA (s τ : ℝ) : ℝ := (1 - τ) * (1 - s) + τ * max 0 (1 - 2 * s)

/-- Second coordinate of the triangle homotopy. -/
noncomputable def triB (s τ : ℝ) : ℝ := τ * (1 - abs (2 * s - 1))

/-- Third coordinate of the triangle homotopy. -/
noncomputable def triC (s τ : ℝ) : ℝ := (1 - τ) * s + τ * max 0 (2 * s - 1)

lemma tri_sum (s τ : ℝ) : triA s τ + triB s τ + triC s τ = 1 := by
  unfold triA triB triC
  rcases le_total s (1 / 2) with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring

lemma triA_nonneg (s τ : I) : 0 ≤ triA s τ :=
  add_nonneg (mul_nonneg (by linarith [τ.2.2]) (by linarith [s.2.2]))
    (mul_nonneg τ.2.1 (le_max_left _ _))

lemma triB_nonneg (s τ : I) : 0 ≤ triB s τ := by
  refine mul_nonneg τ.2.1 ?_
  rw [sub_nonneg, abs_le]
  constructor <;> linarith [s.2.1, s.2.2]

lemma triC_nonneg (s τ : I) : 0 ≤ triC s τ :=
  add_nonneg (mul_nonneg (by linarith [τ.2.2]) s.2.1) (mul_nonneg τ.2.1 (le_max_left _ _))

lemma continuous_triA : Continuous fun x : ℝ × ℝ => triA x.1 x.2 := by unfold triA; fun_prop
lemma continuous_triB : Continuous fun x : ℝ × ℝ => triB x.1 x.2 := by unfold triB; fun_prop
lemma continuous_triC : Continuous fun x : ℝ × ℝ => triC x.1 x.2 := by unfold triC; fun_prop

/-- Coordinates of the multiplication homotopy `Iᵐ⁺¹ × I → Δᵐ⁺²`. -/
noncomputable def Kc (y : Fin (m + 1) → I) (τ : I) (k : ℕ) : ℝ :=
  if k < m then coord y k
  else if k = m then P y m * triA (y (Fin.last m)) τ
  else if k = m + 1 then P y m * triB (y (Fin.last m)) τ
  else P y m * triC (y (Fin.last m)) τ

lemma Kc_nonneg (y : Fin (m + 1) → I) (τ : I) (k : ℕ) : 0 ≤ Kc y τ k := by
  unfold Kc
  split_ifs
  · exact coord_nonneg y k
  · exact mul_nonneg (P_nonneg y m) (triA_nonneg _ _)
  · exact mul_nonneg (P_nonneg y m) (triB_nonneg _ _)
  · exact mul_nonneg (P_nonneg y m) (triC_nonneg _ _)

lemma Kc_sum (y : Fin (m + 1) → I) (τ : I) : ∑ k ∈ Finset.range (m + 3), Kc y τ k = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have h : ∑ k ∈ Finset.range m, Kc y τ k = ∑ k ∈ Finset.range m, coord y k :=
    Finset.sum_congr rfl fun k hk => by simp [Kc, Finset.mem_range.1 hk]
  rw [h, sum_coord]
  have h1 : Kc y τ m = P y m * triA (y (Fin.last m)) τ := by simp [Kc]
  have h2 : Kc y τ (m + 1) = P y m * triB (y (Fin.last m)) τ := by simp [Kc]
  have h3 : Kc y τ (m + 2) = P y m * triC (y (Fin.last m)) τ := by
    simp [Kc]
  rw [h1, h2, h3]
  linear_combination (P y m) * tri_sum (y (Fin.last m)) τ

/-- The multiplication homotopy `Iᵐ⁺¹ × I → Δᵐ⁺²`. -/
noncomputable def K (y : Fin (m + 1) → I) (τ : I) : stdSimplex ℝ (Fin (m + 3)) :=
  ⟨fun k => Kc y τ k, fun k => Kc_nonneg y τ k, by
    rw [Fin.sum_univ_eq_sum_range (fun k => Kc y τ k), Kc_sum]⟩

lemma K_apply (y : Fin (m + 1) → I) (τ : I) (k : Fin (m + 3)) : (K y τ).1 k = Kc y τ k := rfl

lemma continuous_K : Continuous fun x : (Fin (m + 1) → I) × I => K x.1 x.2 := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  have hs : Continuous fun x : (Fin (m + 1) → I) × I => ((x.1 (Fin.last m) : ℝ), (x.2 : ℝ)) :=
    (continuous_subtype_val.comp ((continuous_apply (Fin.last m)).comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd)
  have hP := (continuous_P (n := m + 1) m).comp continuous_fst
    (f := fun x : (Fin (m + 1) → I) × I => x.1)
  change Continuous fun x : (Fin (m + 1) → I) × I => Kc x.1 x.2 k
  unfold Kc
  by_cases h1 : (k : ℕ) < m
  · simp only [h1, ite_true]
    exact (continuous_coord _).comp continuous_fst
  by_cases h2 : (k : ℕ) = m
  · simp only [h2, lt_irrefl, ite_true, ite_false]
    exact hP.mul (continuous_triA.comp hs)
  by_cases h3 : (k : ℕ) = m + 1
  · simp only [h3, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, ite_true, ite_false]
    exact hP.mul (continuous_triB.comp hs :)
  · simp only [h1, h2, h3, ite_false]
    exact hP.mul (continuous_triC.comp hs)

/-- The coordinates of a face point. -/
lemma map_succAbove_coord {N : ℕ} (j : Fin (N + 2)) (v : stdSimplex ℝ (Fin (N + 1)))
    (k : Fin (N + 2)) :
    (stdSimplex.map (Fin.succAbove j) v).1 k =
      if h : (k : ℕ) < j then v.1 ⟨k, by omega⟩
      else if (k : ℕ) = j then 0 else v.1 ⟨k - 1, by omega⟩ := by
  rcases Fin.eq_self_or_eq_succAbove j k with rfl | ⟨i, rfl⟩
  · simp [map_succAbove_apply_self]
  · rw [map_succAbove_apply_succAbove]
    by_cases hij : i.castSucc < j
    · have hv : ((j.succAbove i : Fin (N + 2)) : ℕ) = i := by
        rw [Fin.succAbove_of_castSucc_lt _ _ hij]; rfl
      have hlt : (i : ℕ) < j := hij
      simp only [hv, hlt, dite_true]
    · have hv : ((j.succAbove i : Fin (N + 2)) : ℕ) = i + 1 := by
        rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 hij)]; rfl
      have hle : (j : ℕ) ≤ i := not_lt.1 hij
      simp only [hv, show ¬ ((i : ℕ) + 1 < j) by omega, show (i : ℕ) + 1 ≠ j by omega,
        dite_false, ite_false, Nat.add_sub_cancel]

lemma val_cc (m : ℕ) : (((Fin.last m).castSucc.castSucc : Fin (m + 3)) : ℕ) = m := by simp
lemma val_cs (m : ℕ) : (((Fin.last m).castSucc.succ : Fin (m + 3)) : ℕ) = m + 1 := by simp
lemma val_ss (m : ℕ) : (((Fin.last m).succ.succ : Fin (m + 3)) : ℕ) = m + 2 := by simp

lemma triA_zero (s : ℝ) : triA s 0 = 1 - s := by simp [triA]
lemma triB_zero (s : ℝ) : triB s 0 = 0 := by simp [triB]
lemma triC_zero (s : ℝ) : triC s 0 = s := by simp [triC]

lemma K_zero (y : Fin (m + 1) → I) :
    K y 0 = stdSimplex.map (Fin.succAbove (Fin.last m).castSucc.succ) (sb y) := by
  apply Subtype.ext
  funext ⟨k, hk⟩
  rw [map_succAbove_coord, K_apply]
  simp only [val_cs]
  change Kc y 0 k = _
  rcases (show k < m ∨ k = m ∨ k = m + 1 ∨ k = m + 2 by omega) with h | rfl | rfl | rfl
  · simp [Kc, h, show k < m + 1 by omega]
  · simp only [Kc, lt_irrefl, ite_false, ite_true, show k < k + 1 by omega, dite_true, sb_apply,
      Set.Icc.coe_zero, triA_zero, coord_at_last]
  · simp [Kc, triB_zero]
  · simp only [Kc, show ¬ m + 2 < m by omega, show m + 2 ≠ m by omega,
      show m + 2 ≠ m + 1 by omega, ite_false, show ¬ m + 2 < m + 1 by omega, dite_false,
      sb_apply, Set.Icc.coe_zero, triC_zero]
    rw [show m + 2 - 1 = m + 1 by omega, coord_at_succ_last]

lemma projIcc_val {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ((Set.projIcc (0 : ℝ) 1 zero_le_one x : I) : ℝ) = x := by
  rw [Set.projIcc_of_mem _ ⟨h0, h1⟩]

lemma triA_one_le {s : ℝ} (h : s ≤ 1 / 2) : triA s 1 = 1 - 2 * s := by
  simp only [triA, sub_self, zero_mul, zero_add, one_mul]; exact max_eq_right (by linarith)
lemma triB_one_le {s : ℝ} (h : s ≤ 1 / 2) : triB s 1 = 2 * s := by
  simp only [triB, one_mul]; rw [abs_of_nonpos (by linarith)]; ring
lemma triC_one_le {s : ℝ} (h : s ≤ 1 / 2) : triC s 1 = 0 := by
  simp only [triC, sub_self, zero_mul, zero_add, one_mul]; exact max_eq_left (by linarith)
lemma triA_one_ge {s : ℝ} (h : 1 / 2 ≤ s) : triA s 1 = 0 := by
  simp only [triA, sub_self, zero_mul, zero_add, one_mul]; exact max_eq_left (by linarith)
lemma triB_one_ge {s : ℝ} (h : 1 / 2 ≤ s) : triB s 1 = 2 - 2 * s := by
  simp only [triB, one_mul]; rw [abs_of_nonneg (by linarith)]; ring
lemma triC_one_ge {s : ℝ} (h : 1 / 2 ≤ s) : triC s 1 = 2 * s - 1 := by
  simp only [triC, sub_self, zero_mul, zero_add, one_mul]; exact max_eq_right (by linarith)
lemma triB_s_zero (τ : ℝ) : triB 0 τ = 0 := by simp [triB]
lemma triC_s_zero (τ : ℝ) : triC 0 τ = 0 := by simp [triC]
lemma triA_s_one (τ : ℝ) : triA 1 τ = 0 := by simp [triA]
lemma triB_s_one (τ : ℝ) : triB 1 τ = 0 := by norm_num [triB]

lemma K_one_le (y : Fin (m + 1) → I) (h : (y (Fin.last m) : ℝ) ≤ 1 / 2) :
    K y 1 = stdSimplex.map (Fin.succAbove (Fin.last m).succ.succ)
      (sb (Function.update y (Fin.last m)
        (Set.projIcc 0 1 zero_le_one (2 * (y (Fin.last m) : ℝ))))) := by
  set y' := Function.update y (Fin.last m)
    (Set.projIcc 0 1 zero_le_one (2 * (y (Fin.last m) : ℝ))) with hy'
  have hl : (y' (Fin.last m) : ℝ) = 2 * y (Fin.last m) := by
    rw [hy', Function.update_self]
    exact projIcc_val (by linarith [(y (Fin.last m)).2.1]) (by linarith)
  have hP : P y' m = P y m := P_update_last y _ le_rfl
  apply Subtype.ext
  funext ⟨k, hk⟩
  rw [map_succAbove_coord, K_apply]
  simp only [val_ss]
  change Kc y 1 k = _
  rcases (show k < m ∨ k = m ∨ k = m + 1 ∨ k = m + 2 by omega) with h' | rfl | rfl | rfl
  · simp only [Kc, h', ite_true, show k < m + 2 by omega, dite_true, sb_apply]
    exact (coord_update_last y _ h').symm
  · simp only [Kc, lt_irrefl, ite_true, ite_false, show k < k + 2 by omega, dite_true, sb_apply,
      Set.Icc.coe_one]
    rw [coord_at_last, hP, hl, triA_one_le h]
  · simp only [Kc, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, ite_true, ite_false,
      show m + 1 < m + 2 by omega, dite_true, sb_apply, Set.Icc.coe_one]
    rw [coord_at_succ_last, hP, hl, triB_one_le h]
  · simp only [Kc, show ¬ m + 2 < m by omega, show m + 2 ≠ m by omega,
      show m + 2 ≠ m + 1 by omega, ite_false, lt_irrefl, dite_false, ite_true, Set.Icc.coe_one]
    rw [triC_one_le h, mul_zero]

lemma K_one_gt (y : Fin (m + 1) → I) (h : ¬ (y (Fin.last m) : ℝ) ≤ 1 / 2) :
    K y 1 = stdSimplex.map (Fin.succAbove (Fin.last m).castSucc.castSucc)
      (sb (Function.update y (Fin.last m)
        (Set.projIcc 0 1 zero_le_one (2 * (y (Fin.last m) : ℝ) - 1)))) := by
  have h2 : 1 / 2 ≤ (y (Fin.last m) : ℝ) := le_of_lt (not_le.1 h)
  set y' := Function.update y (Fin.last m)
    (Set.projIcc 0 1 zero_le_one (2 * (y (Fin.last m) : ℝ) - 1)) with hy'
  have hl : (y' (Fin.last m) : ℝ) = 2 * y (Fin.last m) - 1 := by
    rw [hy', Function.update_self]
    exact projIcc_val (by linarith) (by linarith [(y (Fin.last m)).2.2])
  have hP : P y' m = P y m := P_update_last y _ le_rfl
  apply Subtype.ext
  funext ⟨k, hk⟩
  rw [map_succAbove_coord, K_apply]
  simp only [val_cc]
  change Kc y 1 k = _
  rcases (show k < m ∨ k = m ∨ k = m + 1 ∨ k = m + 2 by omega) with h' | rfl | rfl | rfl
  · simp only [Kc, h', ite_true, dite_true, sb_apply]
    exact (coord_update_last y _ h').symm
  · simp only [Kc, lt_irrefl, ite_true, ite_false, dite_false, Set.Icc.coe_one]
    rw [triA_one_ge h2, mul_zero]
  · simp only [Kc, show ¬ m + 1 < m by omega, show m + 1 ≠ m by omega, ite_true, ite_false,
      dite_false, sb_apply, Set.Icc.coe_one]
    rw [show m + 1 - 1 = m by omega, coord_at_last, hP, hl, triB_one_ge h2]; ring
  · simp only [Kc, show ¬ m + 2 < m by omega, show m + 2 ≠ m by omega,
      show m + 2 ≠ m + 1 by omega, ite_false, dite_false, sb_apply, Set.Icc.coe_one]
    rw [show m + 2 - 1 = m + 1 by omega, coord_at_succ_last, hP, hl, triC_one_ge h2]

lemma K_boundary (y : Fin (m + 1) → I) (τ : I) (hy : y ∈ Cube.boundary (Fin (m + 1))) :
    (∃ k : Fin (m + 3), (k : ℕ) < m ∧ (K y τ).1 k = 0) ∨
      ∃ j j' : Fin (m + 3), j ≠ j' ∧ (K y τ).1 j = 0 ∧ (K y τ).1 j' = 0 := by
  obtain ⟨i, hi⟩ := hy
  have e0 : Kc y τ m = P y m * triA (y (Fin.last m)) τ := by simp [Kc]
  have e1 : Kc y τ (m + 1) = P y m * triB (y (Fin.last m)) τ := by simp [Kc]
  have e2 : Kc y τ (m + 2) = P y m * triC (y (Fin.last m)) τ := by simp [Kc]
  by_cases hiv : (i : ℕ) < m
  · rcases hi with hi | hi
    · have hP : P y m = 0 := (P_eq_zero_iff y m).2 ⟨i, hiv, by
        rw [Y_of_lt y i.2]; exact congrArg Subtype.val hi⟩
      refine Or.inr ⟨⟨m, by omega⟩, ⟨m + 1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
      · rw [K_apply]; change Kc y τ m = 0; rw [e0, hP, zero_mul]
      · rw [K_apply]; change Kc y τ (m + 1) = 0; rw [e1, hP, zero_mul]
    · refine Or.inl ⟨⟨i, by omega⟩, hiv, ?_⟩
      rw [K_apply]
      change Kc y τ i = 0
      have hY : Y y i = 1 := by rw [Y_of_lt y i.2]; exact congrArg Subtype.val hi
      simp only [Kc, hiv, ite_true, coord, hY, sub_self, mul_zero]
  · have hil : i = Fin.last m := Fin.ext (by simp; omega)
    subst hil
    rcases hi with hi | hi
    · refine Or.inr ⟨⟨m + 1, by omega⟩, ⟨m + 2, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
      · rw [K_apply]; change Kc y τ (m + 1) = 0; rw [e1, hi, Set.Icc.coe_zero, triB_s_zero, mul_zero]
      · rw [K_apply]; change Kc y τ (m + 2) = 0; rw [e2, hi, Set.Icc.coe_zero, triC_s_zero, mul_zero]
    · refine Or.inr ⟨⟨m, by omega⟩, ⟨m + 1, by omega⟩, by simp [Fin.ext_iff], ?_, ?_⟩
      · rw [K_apply]; change Kc y τ m = 0; rw [e0, hi, Set.Icc.coe_one, triA_s_one, mul_zero]
      · rw [K_apply]; change Kc y τ (m + 1) = 0; rw [e1, hi, Set.Icc.coe_one, triB_s_one, mul_zero]

variable {f g fg : (TopCat.toSSet.obj T).PtSimplex (m + 1) (y0 t)}

/-- Every face of a multiplication witness vanishes on the boundary of the face. -/
lemma sim_face_eq (w : MulStruct f g fg (Fin.last m)) (j : Fin (m + 3))
    (v : stdSimplex ℝ (Fin (m + 2))) (hv : ∃ i, v.1 i = 0) :
    sim (stdSimplex.δ j ≫ w.map) v = t := by
  by_cases hj : (j : ℕ) < m
  · rw [w.δ_map_of_lt j (by rw [Fin.lt_def, val_cc]; exact hj), sim_const]
  · have : j = (Fin.last m).castSucc.castSucc ∨ j = (Fin.last m).castSucc.succ ∨
        j = (Fin.last m).succ.succ := by
      rcases j with ⟨j, hj'⟩
      simp only [Fin.ext_iff, val_cc, val_cs, val_ss]
      simp only at hj
      omega
    rcases this with rfl | rfl | rfl
    · rw [w.δ_castSucc_castSucc_map]; exact sim_boundary t g v hv
    · rw [w.δ_succ_castSucc_map]; exact sim_boundary t fg v hv
    · rw [w.δ_succ_succ_map]; exact sim_boundary t f v hv

/-- A multiplication witness takes the base value at points with a vanishing coordinate of
index `< m`, or with two vanishing coordinates. -/
lemma sim_mul_eq (w : MulStruct f g fg (Fin.last m)) (z : stdSimplex ℝ (Fin (m + 3)))
    (hz : (∃ k : Fin (m + 3), (k : ℕ) < m ∧ z.1 k = 0) ∨
      ∃ j j' : Fin (m + 3), j ≠ j' ∧ z.1 j = 0 ∧ z.1 j' = 0) :
    sim w.map z = t := by
  rcases hz with ⟨k, hk, hz0⟩ | ⟨j, j', hne, hj, hj'⟩
  · obtain ⟨v, rfl⟩ := exists_face_preimage k z hz0
    rw [← sim_δ, w.δ_map_of_lt k (by rw [Fin.lt_def, val_cc]; exact hk), sim_const]
  · obtain ⟨v, rfl⟩ := exists_face_preimage j z hj
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne.symm
    rw [← sim_δ]
    exact sim_face_eq w j v ⟨i, by rwa [map_succAbove_apply_succAbove] at hj'⟩

lemma transAt_apply {N : Type*} [DecidableEq N] {X : Type*} [TopologicalSpace X] {x : X}
    (i : N) (p q : Ω^ N X x) (y : N → I) :
    GenLoop.transAt i p q y = if (y i : ℝ) ≤ 1 / 2
      then p (Function.update y i <| Set.projIcc 0 1 zero_le_one (2 * y i))
      else q (Function.update y i <| Set.projIcc 0 1 zero_le_one (2 * y i - 1)) := rfl

/-- **The multiplication homotopy**: a witness `w` of `fg = f · g` in the last direction gives
a homotopy relative to the boundary from `fg ∘ sb` to the last-direction concatenation of
`f ∘ sb` followed by `g ∘ sb`. -/
noncomputable def mulHomotopy (w : MulStruct f g fg (Fin.last m)) :
    ContinuousMap.HomotopyRel (cubeLoop fg).1
      (GenLoop.transAt (Fin.last m) (cubeLoop f) (cubeLoop g)).1 (Cube.boundary (Fin (m + 1))) where
  toFun x := sim w.map (K x.2 x.1)
  continuous_toFun := (sim w.map).continuous.comp
    (continuous_K.comp (continuous_snd.prodMk continuous_fst) :)
  map_zero_left y := by
    change sim w.map (K y 0) = sim fg.map (sb y)
    rw [K_zero, ← sim_δ, w.δ_succ_castSucc_map]
  map_one_left y := by
    change sim w.map (K y 1) = GenLoop.transAt (Fin.last m) (cubeLoop f) (cubeLoop g) y
    rw [transAt_apply]
    split_ifs with h
    · rw [K_one_le y h, ← sim_δ, w.δ_succ_succ_map]; rfl
    · rw [K_one_gt y h, ← sim_δ, w.δ_castSucc_castSucc_map]; rfl
  prop' τ y hy := by
    change sim w.map (K y τ) = sim fg.map (sb y)
    rw [sim_boundary t fg _ ((sb_mem_boundary_iff y).2 hy)]
    exact sim_mul_eq w _ (K_boundary y τ hy)

/-- **The comparison reverses products**: `e(ab) = e(b) e(a)`. -/
theorem cubeMap_mul (a b : π (TopCat.toSSet.obj T) (m + 1) (y0 t)) :
    cubeMap t (m + 1) (a * b) = cubeMap t (m + 1) b * cubeMap t (m + 1) a := by
  obtain ⟨p, rfl⟩ := π.mk_surjective a
  obtain ⟨q, rfl⟩ := π.mk_surjective b
  have hab : π.mk p * π.mk q = π.mk (mul' p q (Fin.last m)) := rfl
  have hs : (Quotient.mk _ (cubeLoop (mul' p q (Fin.last m))) : HomotopyGroup (Fin (m + 1)) T t) =
      Quotient.mk _ (GenLoop.transAt (Fin.last m) (cubeLoop p) (cubeLoop q)) :=
    Quotient.sound (show GenLoop.Homotopic _ _ from ⟨mulHomotopy (mulStruct p q (Fin.last m))⟩)
  rw [hab, cubeMap_mk, cubeMap_mk, cubeMap_mk, hs]
  exact (HomotopyGroup.mul_spec (i := Fin.last m)).symm

end Mul

end CubeComparison

end StableAdams.ArithmeticFractureSquare.SimplicialModel
