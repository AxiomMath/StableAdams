module

public import StableAdams.Topology.Homotopy.Excision.TwoCell.Triad
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Positivity.Finset
import StableAdams.Topology.Homotopy.Excision.TwoCell.HomotopyCoordinates
import StableAdams.Topology.Homotopy.Excision.TwoCell.RelativeCube
import StableAdams.Topology.Homotopy.Excision.TwoCell.GeometricSurjectivity

@[expose] public section

/-!
# The homotopy argument of the two-cell excision

`geo_inj`: for `n + 4 ≤ r + s`, if two relative cubes `c₁, c₂` of `(B, A)` in degree `n + 3`
become homotopic in `(D, C)`, then after replacing them by homotopic cubes `c₁', c₂'` of `(B, A)`
(the restriction of the preliminary affine deformation to the end faces, which lie in `B`), their
images become homotopic in `(D \ q, D \ (P ∪ q))`. The relative homotopy is read as an
`(n + 4)`-cube with the homotopy parameter as its first coordinate and the distinguished
coordinate still last; the separator vanishes on the end faces (they are coordinate sides).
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

/-- **The homotopy argument** (injectivity half). -/
theorem geo_inj (hr : Module.finrank ℝ E = r + 1) (hs : Module.finrank ℝ F = s + 1)
    [T2Space D] (a₀ : A) (n : ℕ) (hn : n + 4 ≤ r + s)
    (c1 c2 : RelGenLoop (n + 2 + 1) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩)
    (h : RelGenLoop.Homotopic (RelGenLoop.map (eMap hB hC sq a₀) c1)
      (RelGenLoop.map (eMap hB hC sq a₀) c2)) :
    ∃ (v : K → E) (hv : ∀ k, ‖v k‖ < 1) (w : PUnit.{u + 1} → F) (hw : ∀ k, ‖w k‖ < 1)
      (c1' c2' : RelGenLoop (n + 2 + 1) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩),
      RelGenLoop.Homotopic c1 c1' ∧ RelGenLoop.Homotopic c2 c2' ∧
      RelGenLoop.Homotopic (RelGenLoop.map (uMap (sq := sq) a₀ v hv w hw) c1')
        (RelGenLoop.map (uMap (sq := sq) a₀ v hv w hw) c2') := by
  classical
  obtain ⟨HW⟩ := h
  set d0 : D := iC (hC.j a₀) with hd0
  have d0B : d0 ∈ range iB := ⟨hB.j a₀, sq_apply hB hC sq a₀⟩
  have d0C : d0 ∈ range iC := ⟨_, rfl⟩
  have hiB : Topology.IsEmbedding iB := (attachDB hB hC sq).isClosedEmbedding_j.isEmbedding
  -- the stages of the given homotopy
  have st_lid : ∀ (t : I) (y : Fin (n + 2 + 1) → I), y (Fin.last (n + 2)) = 1 →
      HW (t, y) ∈ range iC := fun t y hy => (HW.prop' t).1 y ⟨Fin.last _, Or.inr hy⟩
  have st_jar : ∀ (t : I) (y : Fin (n + 2 + 1) → I),
      Fin.init y ∈ Cube.boundary (Fin (n + 2)) ∨ y (Fin.last (n + 2)) = 0 → HW (t, y) = d0 :=
    fun t y hy => (HW.prop' t).2 y ((mem_boundaryJar_iff' y).2 hy)
  have st0 : ∀ y, HW (0, y) = iB (c1.1 y) := fun y => HW.apply_zero y
  have st1 : ∀ y, HW (1, y) = iB (c2.1 y) := fun y => HW.apply_one y
  -- the big cube, homotopy parameter first
  let G : C(Fin (n + 3 + 1) → I, D) :=
    ⟨fun y => HW (y 0, Fin.tail y),
      HW.continuous.comp ((continuous_apply 0).prodMk (continuous_pi fun _ => continuous_apply _))⟩
  let refl : C(Fin (n + 3 + 1) → I, Fin (n + 3 + 1) → I) := ⟨reflLast, continuous_reflLast⟩
  let g' : C(Fin (n + 3 + 1) → I, D) := G.comp refl
  have g'_apply : ∀ x, g' x = HW (x 0, reflLast (Fin.tail x)) := by
    intro x
    change HW ((reflLast x) 0, Fin.tail (reflLast x)) = _
    rw [reflLast_zero, tail_reflLast]
  have g'_cons : ∀ (t : I) (y : Fin (n + 2 + 1) → I),
      g' (reflLast (Fin.cons t y)) = HW (t, y) := by
    intro t y
    change HW ((reflLast (reflLast (Fin.cons t y : Fin (n + 3 + 1) → I))) 0,
      Fin.tail (reflLast (reflLast (Fin.cons t y : Fin (n + 3 + 1) → I)))) = _
    rw [reflLast_reflLast, Fin.cons_zero, Fin.tail_cons]
  obtain ⟨nf⟩ := exists_NF hr hs sq g'
  have H_base : ∀ x t, g' x = d0 → nf.H (t, x) = d0 := fun x t hx => by
    rw [nf.H_fix_A (hx ▸ d0B) (hx ▸ d0C) t, hx]
  have gjar : ∀ x, g' x = d0 → nf.g x = d0 := fun x hx => by rw [nf.g_apply]; exact H_base x 1 hx
  have gB : ∀ x : Fin (n + 3 + 1) → I, (x 0 = 0 ∨ x 0 = 1) → g' x ∈ range iB := by
    intro x hx
    rw [g'_apply]
    rcases hx with hx | hx <;> rw [hx]
    · rw [st0]; exact ⟨_, rfl⟩
    · rw [st1]; exact ⟨_, rfl⟩
  -- the graph hypotheses
  have hbot : ∀ x : Fin (n + 3 + 1) → I, x (Fin.last (n + 3)) = 0 →
      ∀ α, nf.g x ∉ ((attachDC hB hC sq).cellChart hr (nf.e α)).e := by
    intro x hx α hα
    have h1 : g' x ∈ range iC := by
      rw [g'_apply]
      refine st_lid _ _ ?_
      rw [reflLast_last, tail_last, hx, unitInterval.symm_zero]
    rw [nf.g_apply] at hα
    exact NF.not_mem_α_of_C (nf.H_mem_C h1 1) _ hα
  have htop : ∀ x : Fin (n + 3 + 1) → I, x (Fin.last (n + 3)) = 1 →
      nf.g x ∉ ((attachDB hB hC sq).cellChart hs PUnit.unit).e := by
    intro x hx hq
    have h1 : g' x = d0 := by
      rw [g'_apply]
      refine st_jar _ _ (Or.inr ?_)
      rw [reflLast_last, tail_last, hx, unitInterval.symm_one]
    rw [gjar x h1] at hq
    exact NF.not_mem_q_of_B d0B hq
  have hside : ∀ x : Fin (n + 3 + 1) → I, Fin.init x ∈ Cube.boundary (Fin (n + 3)) →
      nf.g x ∉ ((attachDB hB hC sq).cellChart hs PUnit.unit).e := by
    intro x hx hq
    rcases init_tail_mem_boundary_cases hx with h0 | h0
    · rw [nf.g_apply] at hq
      exact NF.not_mem_q_of_B (nf.H_mem_B (gB x h0) 1) hq
    · have h1 : g' x = d0 := by
        rw [g'_apply]
        refine st_jar _ _ (Or.inl ?_)
        rw [init_reflLast]; exact h0
      rw [gjar x h1] at hq
      exact NF.not_mem_q_of_B d0B hq
  have hdim : n + 3 + 1 ≤ r + s := by omega
  obtain ⟨p, q, M, hp, hq, hM0, hMjar, hMside, hMlid, hMq⟩ :=
    graph_deformation nf.Dα nf.Dq hdim hbot htop hside
  obtain ⟨v, hv, w, hw, hP, hQ⟩ := exists_punctures (sq := sq) nf.e nf.e_inj p hp q hq
  have hlidP : ∀ (t : I) (y : Fin (n + 3 + 1) → I), y (Fin.last (n + 3)) = 1 →
      nf.g (M (t, y)) ∉ P (sq := sq) v hv := by
    intro t y hy hz
    rcases hP _ hz with ⟨i, hi⟩ | ⟨k, hk, hzk⟩
    · exact hMlid t y hy i hi
    · rw [nf.g_apply] at hzk; exact nf.H_not_mem_unselected hk 1 _ hzk
  -- lifting the end faces to `B`
  let eB := hiB.toHomeomorph
  have heB : ∀ z, iB (eB.symm z) = z.1 := fun z => congrArg Subtype.val (eB.apply_symm_apply z)
  have lift : ∀ (t₀ : I), (t₀ = 0 ∨ t₀ = 1) →
      ∀ c : RelGenLoop (n + 2 + 1) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩,
      (∀ y, HW (t₀, y) = iB (c.1 y)) →
      ∃ c' : RelGenLoop (n + 2 + 1) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩,
        RelGenLoop.Homotopic c c' ∧ ∀ y, iB (c'.1 y) = nf.g (reflLast (Fin.cons t₀ y)) := by
    intro t₀ ht₀ c hc
    have hmem : ∀ (t : I) (y : Fin (n + 2 + 1) → I),
        nf.H (t, reflLast (Fin.cons t₀ y)) ∈ range iB := by
      intro t y
      refine nf.H_mem_B ?_ t
      rw [g'_cons, hc]; exact ⟨_, rfl⟩
    have hcont : Continuous fun pr : I × (Fin (n + 2 + 1) → I) =>
        nf.H (pr.1, reflLast (Fin.cons t₀ pr.2)) :=
      nf.H.continuous.comp (continuous_fst.prodMk (continuous_reflLast.comp
        (Continuous.finCons continuous_const continuous_snd)))
    let Kc : C(I × (Fin (n + 2 + 1) → I), B) :=
      ⟨fun pr => eB.symm ⟨nf.H (pr.1, reflLast (Fin.cons t₀ pr.2)), hmem pr.1 pr.2⟩,
        eB.symm.continuous.comp (hcont.subtype_mk _)⟩
    have hKc : ∀ t y, iB (Kc (t, y)) = nf.H (t, reflLast (Fin.cons t₀ y)) := fun t y => heB _
    have hfixA : ∀ t y, c.1 y ∈ range hB.j → Kc (t, y) = c.1 y := by
      intro t y hy
      apply hiB.injective
      rw [hKc]
      obtain ⟨a, ha⟩ := hy
      have h1 : g' (reflLast (Fin.cons t₀ y)) = iB (c.1 y) := by rw [g'_cons, hc]
      rw [nf.H_fix_A (h1 ▸ ⟨_, rfl⟩) (by rw [h1, ← ha, sq_apply hB hC sq]; exact ⟨_, rfl⟩) t, h1]
    have hlid' : ∀ t (y : Fin (n + 2 + 1) → I), y (Fin.last (n + 2)) = 1 →
        Kc (t, y) ∈ range hB.j := fun t y hy => by
      rw [hfixA t y (relGenLoop_lid c y hy)]; exact relGenLoop_lid c y hy
    have hjar' : ∀ t (y : Fin (n + 2 + 1) → I),
        Fin.init y ∈ Cube.boundary (Fin (n + 2)) ∨ y (Fin.last (n + 2)) = 0 →
        Kc (t, y) = hB.j a₀ := fun t y hy => by
      have hcy := relGenLoop_jar c y hy
      rw [hfixA t y (by rw [hcy]; exact ⟨a₀, rfl⟩)]; exact hcy
    let c' : RelGenLoop (n + 2 + 1) B (range hB.j) ⟨hB.j a₀, a₀, rfl⟩ :=
      ⟨⟨fun y => Kc (1, y), Kc.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        mem_relGenLoop_of _ (fun y hy => hlid' 1 y hy) (fun y hy => hjar' 1 y hy)⟩
    refine ⟨c', ?_, fun y => hKc 1 y |>.trans (nf.g_apply _).symm⟩
    refine relHomotopic_of_family c c' Kc (fun y => ?_) (fun y => rfl) hlid' hjar'
    apply hiB.injective
    rw [hKc, nf.H_zero, g'_cons, hc]
  obtain ⟨c1', hc1, hc1'⟩ := lift 0 (Or.inl rfl) c1 st0
  obtain ⟨c2', hc2, hc2'⟩ := lift 1 (Or.inr rfl) c2 st1
  refine ⟨v, hv, w, hw, c1', c2', hc1, hc2, ?_⟩
  -- the final family in `D \ q`
  have hLcont : Continuous fun pr : I × (Fin (n + 2 + 1) → I) =>
      nf.g (M (1, (Fin.cons pr.1 pr.2 : Fin (n + 3 + 1) → I))) :=
    nf.g.continuous.comp (M.continuous.comp (continuous_const.prodMk
      (Continuous.finCons continuous_fst continuous_snd)))
  let L : C(I × (Fin (n + 2 + 1) → I), ((Q (sq := sq) w hw)ᶜ : Set D)) :=
    ⟨fun pr => ⟨nf.g (M (1, Fin.cons pr.1 pr.2)), fun h => hMq _ (hQ _ h)⟩,
      hLcont.subtype_mk _⟩
  have hend : ∀ (t₀ : I), (t₀ = 0 ∨ t₀ = 1) → ∀ y : Fin (n + 2 + 1) → I,
      M (1, (Fin.cons t₀ y : Fin (n + 3 + 1) → I)) = reflLast (Fin.cons t₀ y) :=
    fun t₀ ht₀ y => hMside 1 _ (init_cons_mem_boundary_of_end ht₀ y)
  refine relHomotopic_of_family _ _ L (fun y => ?_) (fun y => ?_) (fun t y hy => ?_)
    (fun t y hy => ?_)
  · apply Subtype.ext
    change nf.g (M (1, Fin.cons 0 y)) = iB (c1'.1 y)
    rw [hc1', hend 0 (Or.inl rfl)]
  · apply Subtype.ext
    change nf.g (M (1, Fin.cons 1 y)) = iB (c2'.1 y)
    rw [hc2', hend 1 (Or.inr rfl)]
  · exact hlidP 1 _ (by rw [cons_last']; exact hy)
  · apply Subtype.ext
    change nf.g (M (1, Fin.cons t y)) = iB (hB.j a₀)
    rw [← d₀_eq hB hC sq a₀]
    rcases hy with hy | hy
    · rw [hMside 1 _ (init_cons_mem_boundary_of t hy)]
      refine gjar _ ?_
      rw [g'_cons]; exact st_jar t y (Or.inl hy)
    · rw [hMjar 1 _ (by rw [cons_last']; exact hy)]
      refine gjar _ ?_
      rw [g'_apply]
      refine st_jar _ _ (Or.inr ?_)
      rw [reflLast_last, tail_last, Fin.snoc_last, unitInterval.symm_one]

end StableAdams.GammaSpaceHomotopyTheory.TwoCellRelativeExcision.TwoCell
