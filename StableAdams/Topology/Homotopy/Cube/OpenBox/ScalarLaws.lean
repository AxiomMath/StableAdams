module

public import StableAdams.Topology.Homotopy.Cube.OpenBox.ScalarLawsDefs
import Mathlib.Tactic.Lemma

@[expose] public section

open scoped unitInterval Topology
open StableAdams.CubicalRelativeHomotopy.CubeHomotopyExtension StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula

namespace StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula

lemma coord_mem (x : I) : (0 : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ 1 :=
  ⟨unitInterval.nonneg x, unitInterval.le_one x⟩

lemma time_mem (p : I) : (0 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ 1 :=
  coord_mem p

lemma z_bounds_aux {n : ℕ} (x : Q n) (i : Fin n) : -1 ≤ z x i ∧ z x i ≤ 1 := by
  obtain ⟨h0, h1⟩ := coord_mem (x i)
  unfold z
  constructor <;> linarith

lemma radiusTerm_bounds {n : ℕ} (x : Q n) (o : Option (Fin n)) :
    0 ≤ radiusTerm x o ∧ radiusTerm x o ≤ 1 := by
  cases o with
  | none => simp [radiusTerm]
  | some i =>
    obtain ⟨h0, h1⟩ := z_bounds_aux x i
    simp only [radiusTerm]
    exact ⟨abs_nonneg _, abs_le.2 ⟨h0, h1⟩⟩

lemma radius_le_of {n : ℕ} (x : Q n) (c : ℝ) (h : ∀ o, radiusTerm x o ≤ c) :
    radius x ≤ c :=
  Finset.sup'_le _ _ (fun o _ => h o)

lemma radius_nonneg_aux {n : ℕ} (x : Q n) : 0 ≤ radius x := by
  have := Finset.le_sup' (radiusTerm x) (Finset.mem_univ (none : Option (Fin n)))
  unfold radius
  exact le_trans (by simp [radiusTerm]) this

lemma radius_le_one_aux {n : ℕ} (x : Q n) : radius x ≤ 1 :=
  radius_le_of x 1 (fun o => (radiusTerm_bounds x o).2)

lemma radius_zero_aux (x : Q 0) : radius x = 0 := by
  apply le_antisymm
  · apply radius_le_of x 0
    intro o
    cases o with
    | none => simp [radiusTerm]
    | some i => exact i.elim0
  · exact radius_nonneg_aux x

lemma abs_le_radius_aux {n : ℕ} (x : Q n) (i : Fin n) : |z x i| ≤ radius x := by
  have := Finset.le_sup' (radiusTerm x) (Finset.mem_univ (some i : Option (Fin n)))
  exact this

lemma positive_attained_aux {n : ℕ} (x : Q n) (h : 0 < radius x) :
    ∃ i, |z x i| = radius x := by
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Option (Fin n))))
    Finset.univ_nonempty (radiusTerm x)
  change (Finset.univ : Finset (Option (Fin n))).sup' Finset.univ_nonempty (radiusTerm x)
    = radiusTerm x o at ho
  cases o with
  | none =>
    exfalso
    have h0 : radius x = 0 := ho
    exact h.ne' h0
  | some i =>
    exact ⟨i, ho.symm⟩

lemma denominator_lower_aux {n : ℕ} (p : Q n × I) : (1 : ℝ) / 2 ≤ denominator p := by
  obtain ⟨h0, h1⟩ := time_mem p.2
  unfold denominator
  exact le_max_of_le_right (by linarith)

lemma denominator_pos_aux {n : ℕ} (p : Q n × I) : 0 < denominator p :=
  lt_of_lt_of_le (by norm_num) (denominator_lower_aux p)

lemma denominator_upper_aux {n : ℕ} (p : Q n × I) : denominator p ≤ 1 := by
  obtain ⟨h0, h1⟩ := time_mem p.2
  unfold denominator
  exact max_le (radius_le_one_aux _) (by linarith)

lemma abs_le_denominator_aux {n : ℕ} (p : Q n × I) (i : Fin n) :
    |z p.1 i| ≤ denominator p :=
  le_max_of_le_left (abs_le_radius_aux p.1 i)

lemma space_bounds_aux {n : ℕ} (p : Q n × I) (i : Fin n) :
    spaceValue p i ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := denominator_pos_aux p
  have habs := abs_le_denominator_aux p i
  rw [abs_le] at habs
  have h1 : z p.1 i / denominator p ≤ 1 := (div_le_one hd).2 habs.2
  have h2 : -1 ≤ z p.1 i / denominator p := by
    rw [le_div_iff₀ hd]; linarith [habs.1]
  unfold spaceValue
  constructor <;> linarith

lemma time_bounds_aux {n : ℕ} (p : Q n × I) :
    0 ≤ timeValue p ∧ timeValue p ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ 1 := by
  obtain ⟨ht0, ht1⟩ := time_mem p.2
  have hd := denominator_pos_aux p
  have hdl := denominator_lower_aux p
  have hdu := denominator_upper_aux p
  have hge : 1 - (p.2 : ℝ) / 2 ≤ denominator p := le_max_right _ _
  refine ⟨?_, ?_, ht1⟩
  · unfold timeValue
    have : -2 ≤ ((p.2 : ℝ) - 2) / denominator p := by
      rw [le_div_iff₀ hd]; linarith
    linarith
  · unfold timeValue
    have : ((p.2 : ℝ) - 2) / denominator p ≤ (p.2 : ℝ) - 2 := by
      rw [div_le_iff₀ hd]
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 - (p.2 : ℝ) by linarith)
        (show (0:ℝ) ≤ 1 - denominator p by linarith)]
    linarith

lemma radius_continuous_aux (n : ℕ) : Continuous (radius (n := n)) := by
  have : ∀ o : Option (Fin n), Continuous (fun x : Q n => radiusTerm x o) := by
    intro o
    cases o with
    | none => exact continuous_const
    | some i =>
      unfold radiusTerm z
      fun_prop
  unfold radius
  exact Continuous.finset_sup'_apply _ (fun o _ => this o)

lemma denominator_continuous_aux (n : ℕ) : Continuous (denominator (n := n)) := by
  unfold denominator
  exact Continuous.max ((radius_continuous_aux n).comp continuous_fst)
    (by fun_prop)

lemma denominator_ne_zero_aux {n : ℕ} (p : Q n × I) : denominator p ≠ 0 :=
  (denominator_pos_aux p).ne'

lemma space_continuous_aux (n : ℕ) (i : Fin n) :
    Continuous (fun p : Q n × I ↦ spaceValue p i) := by
  have hz : Continuous (fun p : Q n × I => z p.1 i) := by
    unfold z; fun_prop
  have hq : Continuous (fun p : Q n × I => z p.1 i / denominator p) :=
    hz.div (denominator_continuous_aux n) denominator_ne_zero_aux
  unfold spaceValue
  exact (continuous_const.add hq).div_const 2

lemma time_continuous_aux (n : ℕ) : Continuous (timeValue (n := n)) := by
  have hq : Continuous (fun p : Q n × I => ((p.2 : ℝ) - 2) / denominator p) :=
    (by fun_prop : Continuous (fun p : Q n × I => (p.2 : ℝ) - 2)).div
      (denominator_continuous_aux n) denominator_ne_zero_aux
  unfold timeValue
  exact continuous_const.add hq

lemma time_zero_dim_aux (p : Q 0 × I) : timeValue p = 0 := by
  obtain ⟨ht0, ht1⟩ := time_mem p.2
  have hd : denominator p = 1 - (p.2 : ℝ) / 2 := by
    unfold denominator
    rw [radius_zero_aux]
    exact max_eq_right (by linarith)
  have hne : 1 - (p.2 : ℝ) / 2 ≠ 0 := by
    intro h; linarith
  have key : ((p.2 : ℝ) - 2) / (1 - (p.2 : ℝ) / 2) = -2 := by
    rw [div_eq_iff hne]; ring
  unfold timeValue
  rw [hd, key]; ring

lemma bottom_denominator_aux {n : ℕ} (x : Q n) : denominator (x, (0 : I)) = 1 := by
  have h0 : ((0 : I) : ℝ) = 0 := rfl
  unfold denominator
  simp only [h0, zero_div, sub_zero]
  exact max_eq_right (radius_le_one_aux x)

lemma side_denominator_aux {n : ℕ} (p : Q n × I)
    (hp : p.1 ∈ Cube.boundary (Fin n)) : denominator p = 1 := by
  obtain ⟨i, hi⟩ := hp
  have hr : 1 ≤ radius p.1 := by
    have h1 : |z p.1 i| = 1 := by
      unfold z
      rcases hi with h | h
      · rw [h]; norm_num
      · rw [h]; norm_num
    exact h1 ▸ abs_le_radius_aux p.1 i
  have hr1 := radius_le_one_aux p.1
  have hr' : radius p.1 = 1 := le_antisymm hr1 hr
  unfold denominator
  rw [hr']
  exact max_eq_left (by linarith [(time_mem p.2).1])

lemma range_alternative_aux {n : ℕ} (p : Q n × I) :
    timeValue p = 0 ∨ ∃ i : Fin n, spaceValue p i = 0 ∨ spaceValue p i = 1 := by
  obtain ⟨ht0, ht1⟩ := time_mem p.2
  rcases le_total (radius p.1) (1 - (p.2 : ℝ) / 2) with h | h
  · left
    have hd : denominator p = 1 - (p.2 : ℝ) / 2 := max_eq_right h
    have hne : 1 - (p.2 : ℝ) / 2 ≠ 0 := by
      intro h'; linarith
    have key : ((p.2 : ℝ) - 2) / (1 - (p.2 : ℝ) / 2) = -2 := by
      rw [div_eq_iff hne]; ring
    unfold timeValue
    rw [hd, key]; ring
  · right
    have hd : denominator p = radius p.1 := max_eq_left h
    have hr : 0 < radius p.1 := by linarith
    obtain ⟨i, hi⟩ := positive_attained_aux p.1 hr
    refine ⟨i, ?_⟩
    have hne : denominator p ≠ 0 := by rw [hd]; exact hr.ne'
    have hzq : z p.1 i / denominator p = 1 ∨ z p.1 i / denominator p = -1 := by
      rcases abs_cases (z p.1 i) with ⟨habs, hnn⟩ | ⟨habs, hneg⟩
      · left
        rw [div_eq_one_iff_eq hne]
        linarith
      · right
        rw [div_eq_iff hne]
        linarith
    unfold spaceValue
    rcases hzq with h1 | h1
    · right; rw [h1]; norm_num
    · left; rw [h1]; norm_num

theorem scalarLaws : StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionEstimates.ScalarLaws where
  z_bounds := fun _ x i => z_bounds_aux x i
  radius_nonneg := fun _ x => radius_nonneg_aux x
  radius_le_one := fun _ x => radius_le_one_aux x
  radius_zero := radius_zero_aux
  abs_le_radius := fun _ x i => abs_le_radius_aux x i
  positive_attained := fun _ x h => positive_attained_aux x h
  denominator_lower := fun _ p => denominator_lower_aux p
  denominator_upper := fun _ p => denominator_upper_aux p
  denominator_pos := fun _ p => denominator_pos_aux p
  denominator_ne_zero := fun _ p => denominator_ne_zero_aux p
  abs_le_denominator := fun _ p i => abs_le_denominator_aux p i
  space_bounds := fun _ p i => space_bounds_aux p i
  time_bounds := fun _ p => time_bounds_aux p
  radius_continuous := radius_continuous_aux
  denominator_continuous := denominator_continuous_aux
  space_continuous := space_continuous_aux
  time_continuous := time_continuous_aux
  time_zero_dim := time_zero_dim_aux
  bottom_denominator := fun _ x => bottom_denominator_aux x
  side_denominator := fun _ p hp => side_denominator_aux p hp
  range_alternative := fun _ p => range_alternative_aux p

end StableAdams.CubicalRelativeHomotopy.OpenBoxRetractionFormula
