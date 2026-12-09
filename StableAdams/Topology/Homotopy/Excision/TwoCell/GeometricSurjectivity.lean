module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.AffineNormalForm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.Excision.TwoCell.RelativeCube
import StableAdams.Topology.Homotopy.Excision.TwoCell.GraphDeformation

@[expose] public section

/-!
# The representative argument of the two-cell excision

`geo_surj`: for `n + 3 ≤ r + s`, every relative cube `f` of `(D, C)` in degree `n + 3` becomes,
in `(D, D \ P)`, homotopic to a cube of `(D \ q, D \ (P ∪ q))`, for suitable interior points
`P` of the first cells and `q` of the second cell: the local affine normal form
(`exists_NF`, a homotopy through cubes of `(D, C)`), the projected-fibre separation and the graph
deformation `f_v(x, t) = f(x, (1 - v φ(x)) t)` (`graph_deformation`, through cubes of
`(D, D \ P)`, ending in `D \ q`).
-/

open Set Metric Topology CategoryTheory Limits
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell

open StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision

variable {E F : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : Type u}
  {A B C D : TopCat.{u}}
  {hB : CellAttach (E := E) (K := K) A B} {hC : CellAttach (E := F) (K := PUnit.{u + 1}) A C}
  {iB : B ⟶ D} {iC : C ⟶ D} {sq : IsPushout hB.j hC.j iB iC} {r s : ℕ}

/-- The punctures selected from the separated points. -/
lemma exists_punctures {N : ℕ} (e : Fin N → K) (he : Function.Injective e) (p : Fin N → D)
    (hp : ∀ i, p i ∈ αcell sq (e i)) (q : D) (hq : q ∈ qcell sq) :
    ∃ (v : K → E) (hv : ∀ k, ‖v k‖ < 1) (w : PUnit.{u + 1} → F) (hw : ∀ k, ‖w k‖ < 1),
      (∀ z ∈ P (sq := sq) v hv, (∃ i, z = p i) ∨ ∃ k, (∀ i, e i ≠ k) ∧ z ∈ αcell sq k) ∧
      ∀ z ∈ Q (sq := sq) w hw, z = q := by
  classical
  have hvex : ∀ k, ∃ b : ball (0 : E) 1, ∀ i, e i = k → (attachDC hB hC sq).cellMap k b = p i := by
    intro k
    by_cases h : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := h
      refine ⟨(attachDC hB hC sq).cellPoint (e i) ⟨p i, hp i⟩, fun i' hi' => ?_⟩
      obtain rfl := he hi'
      exact (attachDC hB hC sq).cellMap_cellPoint _ _
    · exact ⟨⟨0, mem_ball_self one_pos⟩, fun i hi => absurd ⟨i, hi⟩ h⟩
  choose bv hbv using hvex
  obtain ⟨bw, hbw⟩ : ∃ b : ball (0 : F) 1, (attachDB hB hC sq).cellMap PUnit.unit b = q :=
    ⟨(attachDB hB hC sq).cellPoint _ ⟨q, hq⟩, (attachDB hB hC sq).cellMap_cellPoint _ _⟩
  refine ⟨fun k => (bv k : E), fun k => mem_ball_zero_iff.1 (bv k).2, fun _ => (bw : F),
    fun _ => mem_ball_zero_iff.1 bw.2, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    by_cases h : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := h
      exact Or.inl ⟨i, hbv _ i rfl⟩
    · push Not at h
      exact Or.inr ⟨k, h, _, ⟨rfl, mem_ball_zero_iff.1 (bv k).2⟩, rfl⟩
  · rintro _ ⟨⟨⟩, rfl⟩
    exact hbw

/-- **The representative argument** (surjectivity half). -/
theorem geo_surj (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    [T2Space D] (a₀ : A) (n : ℕ) (hn : n + 3 ≤ r + s)
    (f : RelGenLoop (n + 2 + 1) D (range iC) ⟨iC (hC.j a₀), _, rfl⟩) :
    ∃ (v : K → E) (hv : ∀ k, ‖v k‖ < 1) (w : PUnit.{u + 1} → F) (hw : ∀ k, ‖w k‖ < 1)
      (f₁ : RelGenLoop (n + 2 + 1) ((Q (sq := sq) w hw)ᶜ : Set D) (Pq (sq := sq) v hv w hw)
        ⟨dq (sq := sq) a₀ w hw, dq_mem (sq := sq) a₀ v hv w hw⟩),
      RelGenLoop.Homotopic (RelGenLoop.map (vMap (sq := sq) a₀ v hv) f)
        (RelGenLoop.map (wMap (sq := sq) a₀ v hv w hw) f₁) := by
  classical
  have hdim : n + 2 + 1 ≤ r + s := by omega
  let refl : C(Fin (n + 2 + 1) → I, Fin (n + 2 + 1) → I) := ⟨reflLast, continuous_reflLast⟩
  let g' : C(Fin (n + 2 + 1) → I, D) := f.1.comp refl
  obtain ⟨nf⟩ := exists_NF hr hs sq g'
  set d0 : D := iC (hC.j a₀) with hd0
  have d0B : d0 ∈ range iB := ⟨hB.j a₀, sq_apply hB hC sq a₀⟩
  have d0C : d0 ∈ range iC := ⟨_, rfl⟩
  have f_lid : ∀ y : Fin (n + 2 + 1) → I, y (Fin.last (n + 2)) = 1 → f.1 y ∈ range iC :=
    fun y hy => relGenLoop_lid f y hy
  have f_jar : ∀ y : Fin (n + 2 + 1) → I,
      Fin.init y ∈ Cube.boundary (Fin (n + 2)) ∨ y (Fin.last (n + 2)) = 0 → f.1 y = d0 :=
    fun y hy => relGenLoop_jar f y hy
  have g'_apply : ∀ y, g' y = f.1 (reflLast y) := fun y => rfl
  have H_base : ∀ x t, g' x = d0 → nf.H (t, x) = d0 := fun x t hx => by
    rw [nf.H_fix_A (hx ▸ d0B) (hx ▸ d0C) t, hx]
  -- the graph hypotheses
  have hbot : ∀ x : Fin (n + 2 + 1) → I, x (Fin.last (n + 2)) = 0 →
      ∀ α, nf.g x ∉ ((attachDC hB hC sq).cellChart hr (nf.e α)).e := by
    intro x hx α h
    have h1 : g' x ∈ range iC := f_lid (reflLast x) (by rw [reflLast_last, hx, unitInterval.symm_zero])
    rw [nf.g_apply] at h
    exact NF.not_mem_α_of_C (nf.H_mem_C h1 1) _ h
  have htop : ∀ x : Fin (n + 2 + 1) → I, x (Fin.last (n + 2)) = 1 →
      nf.g x ∉ ((attachDB hB hC sq).cellChart hs PUnit.unit).e := by
    intro x hx h
    have h1 : g' x = d0 := f_jar (reflLast x) (Or.inr (by rw [reflLast_last, hx, unitInterval.symm_one]))
    rw [nf.g_apply, H_base x 1 h1] at h
    exact NF.not_mem_q_of_B d0B h
  have hside : ∀ x : Fin (n + 2 + 1) → I, Fin.init x ∈ Cube.boundary (Fin (n + 2)) →
      nf.g x ∉ ((attachDB hB hC sq).cellChart hs PUnit.unit).e := by
    intro x hx h
    have h1 : g' x = d0 := f_jar (reflLast x) (Or.inl (by rw [init_reflLast]; exact hx))
    rw [nf.g_apply, H_base x 1 h1] at h
    exact NF.not_mem_q_of_B d0B h
  obtain ⟨p, q, M, hp, hq, hM0, hMjar, hMside, hMlid, hMq⟩ :=
    graph_deformation nf.Dα nf.Dq hdim hbot htop hside
  obtain ⟨v, hv, w, hw, hP, hQ⟩ := exists_punctures (sq := sq) nf.e nf.e_inj p hp q hq
  -- the lid of every graph stage misses `P`
  have hlidP : ∀ (t : I) (y : Fin (n + 2 + 1) → I), y (Fin.last (n + 2)) = 1 →
      nf.g (M (t, y)) ∉ P (sq := sq) v hv := by
    intro t y hy hz
    rcases hP _ hz with ⟨i, hi⟩ | ⟨k, hk, hzk⟩
    · exact hMlid t y hy i hi
    · rw [nf.g_apply] at hzk; exact nf.H_not_mem_unselected hk 1 _ hzk
  -- the jar of every graph stage is at the basepoint
  have hjarM : ∀ (t : I) (y : Fin (n + 2 + 1) → I),
      Fin.init y ∈ Cube.boundary (Fin (n + 2)) ∨ y (Fin.last (n + 2)) = 0 →
      nf.g (M (t, y)) = d0 := by
    intro t y hy
    rcases hy with hy | hy
    · rw [hMside t y hy, nf.g_apply]
      refine H_base _ 1 ?_
      rw [g'_apply, reflLast_reflLast]; exact f_jar y (Or.inl hy)
    · rw [hMjar t y hy, nf.g_apply]
      refine H_base _ 1 (f_jar (reflLast (Fin.snoc (Fin.init y) 1)) (Or.inr ?_))
      rw [reflLast_last, Fin.snoc_last, unitInterval.symm_one]
  -- the normal-form stage
  have hnfC : ∀ (t : I) (y : Fin (n + 2 + 1) → I), y (Fin.last (n + 2)) = 1 →
      nf.H (t, reflLast y) ∈ range iC := by
    intro t y hy
    refine nf.H_mem_C ?_ t
    rw [g'_apply, reflLast_reflLast]; exact f_lid y hy
  have hnfjar : ∀ (t : I) (y : Fin (n + 2 + 1) → I),
      Fin.init y ∈ Cube.boundary (Fin (n + 2)) ∨ y (Fin.last (n + 2)) = 0 →
      nf.H (t, reflLast y) = d0 := by
    intro t y hy
    refine H_base _ t ?_
    rw [g'_apply, reflLast_reflLast]; exact f_jar y hy
  let G1 : C(I × (Fin (n + 2 + 1) → I), D) :=
    ⟨fun pr => nf.H (pr.1, reflLast pr.2),
      nf.H.continuous.comp (continuous_fst.prodMk (continuous_reflLast.comp continuous_snd))⟩
  let gR : RelGenLoop (n + 2 + 1) D (P (sq := sq) v hv)ᶜ
      ⟨iC (hC.j a₀), C_subset_compl_P (sq := sq) v hv ⟨_, rfl⟩⟩ :=
    ⟨nf.g.comp refl, mem_relGenLoop_of _
      (fun y hy => by
        change nf.g (reflLast y) ∈ _
        rw [nf.g_apply]; exact C_subset_compl_P (sq := sq) v hv (hnfC 1 y hy))
      (fun y hy => by
        change nf.g (reflLast y) = _
        rw [nf.g_apply]; exact hnfjar 1 y hy)⟩
  let G2 : C(I × (Fin (n + 2 + 1) → I), D) := nf.g.comp M
  let f1c : C(Fin (n + 2 + 1) → I, ((Q (sq := sq) w hw)ᶜ : Set D)) :=
    ⟨fun y => ⟨nf.g (M (1, y)), fun h => hMq y (hQ _ h)⟩,
      (nf.g.continuous.comp (M.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let f₁ : RelGenLoop (n + 2 + 1) ((Q (sq := sq) w hw)ᶜ : Set D) (Pq (sq := sq) v hv w hw)
      ⟨dq (sq := sq) a₀ w hw, dq_mem (sq := sq) a₀ v hv w hw⟩ :=
    ⟨f1c, mem_relGenLoop_of _ (fun y hy => hlidP 1 y hy)
      (fun y hy => Subtype.ext ((hjarM 1 y hy).trans (d₀_eq hB hC sq a₀)))⟩
  refine ⟨v, hv, w, hw, f₁, ?_⟩
  refine RelGenLoop.Homotopic.trans (g := gR) ?_ ?_
  · refine relHomotopic_of_family _ gR G1 (fun y => ?_) (fun y => ?_) (fun t y hy => ?_)
      (fun t y hy => ?_)
    · change nf.H (0, reflLast y) = f.1 y
      rw [nf.H_zero, g'_apply, reflLast_reflLast]
    · change nf.H (1, reflLast y) = nf.g (reflLast y)
      rw [nf.g_apply]
    · exact C_subset_compl_P (sq := sq) v hv (hnfC t y hy)
    · exact hnfjar t y hy
  · refine relHomotopic_of_family gR _ G2 (fun y => ?_) (fun y => ?_) (fun t y hy => ?_)
      (fun t y hy => ?_)
    · change nf.g (M (0, y)) = nf.g (reflLast y)
      rw [hM0]
    · rfl
    · exact hlidP t y hy
    · exact hjarM t y hy

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell
