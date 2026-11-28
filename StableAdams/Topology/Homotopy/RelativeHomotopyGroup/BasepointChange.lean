/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
public import TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
public import TauCeti.Topology.Homotopy.Cube.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicTopology.Homotopy.Relative.Compression
import TauCeti.Topology.Homotopy.Extension.Ball

@[expose] public section

/-!
# Changing the basepoint of trivial relative homotopy sets

Let `B ⊆ Y` and let `b, c ∈ B` be joined by a path `γ` in `B`. If the cubical relative homotopy
set `π_{n+1}(Y, B, c)` is trivial, then so is `π_{n+1}(Y, B, b)`
(`subsingleton_relHomotopyGroup_of_joined`).

Given a relative cube `p` based at `b`, shrink it into the box `{max(s, r(t)) ≤ a}`, where
`r` is the cube radius and `a = 1 - u / 2`, and fill the collar `a ≤ max(s, r(t)) ≤ 1` with the path `γ`
run up to time `u`. This is a homotopy through maps of pairs `(I × I^N, ∂) → (Y, B)` from `p` to a
relative cube based at `c` (`basepointShift`). The latter is homotopic to the constant cube through relative cubes, so
`p` is homotopic through maps of pairs to a map into `B`. Sweeping that homotopy across the cube (`ContinuousMap.HomotopicWith.exists_homotopicRel_range_subset`,
read on the closed ball through `closedBallHomeomorphProd`) compresses `p` relative to the
boundary into `B`, and the compression criterion `RelHomotopyGroup.mk_eq_default_iff` concludes.
-/

noncomputable section

open Set Metric Topology TauCeti
open scoped unitInterval Topology.Homotopy

universe u

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

section Box

variable {N : Type*}

/-- The collar parameter `max(s, r(t))`; it is `1` exactly on the open box `{1} × I^N ∪ I × ∂I^N`. -/
def boxRad [Fintype N] (y : I × (I^N)) : ℝ := max (y.1 : ℝ) (cubeRadius y.2)

theorem continuous_boxRad [Fintype N] : Continuous (boxRad : I × (I^N) → ℝ) :=
  (continuous_subtype_val.comp continuous_fst).max (continuous_cubeRadius.comp continuous_snd)

theorem boxRad_le_one [Fintype N] (y : I × (I^N)) : boxRad y ≤ 1 :=
  max_le y.1.2.2 (cubeRadius_le_one _)

theorem boxRad_eq_one [Fintype N] {y : I × (I^N)} (h : y.1 = 1 ∨ y.2 ∈ Cube.boundary N) :
    boxRad y = 1 := by
  refine le_antisymm (boxRad_le_one y) ?_
  rcases h with h | h
  · exact le_max_of_le_left (by rw [h]; simp)
  · exact le_max_of_le_right (((cubeRadius_eq_one_iff _).2 h).ge)

/-- The size `1 - u / 2` of the shrunk box. -/
def boxSize (u : I) : ℝ := 1 - (u : ℝ) / 2

theorem boxSize_pos (u : I) : 0 < boxSize u := by
  have := u.2.2; unfold boxSize; linarith

theorem boxSize_le_one (u : I) : boxSize u ≤ 1 := by
  have := u.2.1; unfold boxSize; linarith

theorem continuous_boxSize : Continuous boxSize := by unfold boxSize; fun_prop

/-- The point of the cube read inside the shrunk box. -/
def boxRescale (u : I) (y : I × (I^N)) : I × (I^N) :=
  (projIcc 0 1 zero_le_one ((y.1 : ℝ) / boxSize u), cubeScale (1 / boxSize u) y.2)

theorem continuous_boxRescale : Continuous fun q : I × (I × (I^N)) => boxRescale q.1 q.2 := by
  have hs : Continuous fun q : I × (I × (I^N)) => boxSize q.1 := continuous_boxSize.comp continuous_fst
  refine Continuous.prodMk (continuous_projIcc.comp ?_) ?_
  · exact (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).div hs
      fun q => (boxSize_pos q.1).ne'
  · exact continuous_cubeScale.comp (f := fun q : I × (I × (I^N)) => (1 / boxSize q.1, q.2.2))
      ((continuous_const.div hs fun q => (boxSize_pos q.1).ne').prodMk
        (continuous_snd.comp continuous_snd))

theorem boxRescale_zero (y : I × (I^N)) : boxRescale 0 y = y := by
  have h1 : boxSize 0 = 1 := by simp [boxSize]
  ext1
  · simp [boxRescale, h1]
  · simp [boxRescale, h1, cubeScale_one]

/-- On the boundary of the shrunk box the rescaled point lies in the open box. -/
theorem boxRescale_mem_openBox [Fintype N] {u : I} {y : I × (I^N)} (hy : boxRad y = boxSize u) :
    (boxRescale u y).1 = 1 ∨ (boxRescale u y).2 ∈ Cube.boundary N := by
  have ha := boxSize_pos u
  rcases le_total (cubeRadius y.2) (y.1 : ℝ) with h | h
  · left
    have : (y.1 : ℝ) = boxSize u := by rw [← hy, boxRad, max_eq_left h]
    simp [boxRescale, this, ha.ne']
  · right
    have hr : cubeRadius y.2 = boxSize u := by rw [← hy, boxRad, max_eq_right h]
    rw [← cubeRadius_eq_one_iff]
    have hsc : 1 / boxSize u * cubeRadius y.2 ≤ 1 := by rw [hr, one_div_mul_cancel ha.ne']
    rw [boxRescale, cubeRadius_cubeScale (by positivity) hsc, hr, one_div_mul_cancel ha.ne']

theorem boxRescale_fst_zero {u : I} {t : I^N} : (boxRescale u ((0 : I), t)).1 = 0 := by
  simp [boxRescale]

end Box

variable {N : Type*} [Fintype N] {Y : TopCat.{u}} {B : Set Y}

/-- The based pair `(Y, B, b)`. -/
abbrev subPair (B : Set Y) (b : B) : BasedTopPair.{u} := ⟨TopPair.ofSubset B, b⟩

/-- A relative cube of `(Y, B, b)` as a map `I × I^N → Y`. -/
abbrev loopFun {b : B} (p : RelGenLoop N (subPair B b)) : C(I × (I^N), Y) := p.1

omit [Fintype N] in
theorem loopFun_one {b : B} (p : RelGenLoop N (subPair B b)) (t : I^N) :
    loopFun p (1, t) = (b : Y) := RelGenLoop.apply_one p t

omit [Fintype N] in
theorem loopFun_boundary {b : B} (p : RelGenLoop N (subPair B b)) (s : I) {t : I^N}
    (ht : t ∈ Cube.boundary N) : loopFun p (s, t) = (b : Y) := RelGenLoop.apply_of_mem_boundary p s ht

omit [Fintype N] in
theorem loopFun_zero_mem {b : B} (p : RelGenLoop N (subPair B b)) (t : I^N) :
    loopFun p (0, t) ∈ B := by
  have := RelGenLoop.apply_zero_mem_range p t
  rwa [TopPair.range_ofSubset_map] at this

omit [Fintype N] in
theorem loopFun_openBox {b : B} (p : RelGenLoop N (subPair B b)) {y : I × (I^N)}
    (hy : y.1 = 1 ∨ y.2 ∈ Cube.boundary N) : loopFun p y = (b : Y) := by
  obtain ⟨s, t⟩ := y
  rcases hy with h | h
  · change s = 1 at h; subst h; exact loopFun_one p t
  · exact loopFun_boundary p s h

variable {b c : B}

/-- **The basepoint shift.** For a relative cube `p` based at `b` and a path `γ` from `b` to `c` in
`B`, the map `(u, s, t) ↦ p` read inside the box `{max(s, r(t)) ≤ 1 - u / 2}`, and `γ` run up to
time `2 (max(s, r(t)) - (1 - u / 2))` in the collar. -/
def basepointShift (p : RelGenLoop N (subPair B b)) (γ : Path b c) :
    C(I × (I × (I^N)), Y) where
  toFun q := if boxRad q.2 ≤ boxSize q.1 then loopFun p (boxRescale q.1 q.2)
    else (γ (projIcc 0 1 zero_le_one (2 * (boxRad q.2 - boxSize q.1))) : Y)
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (continuous_boxRad.comp continuous_snd)
      (continuous_boxSize.comp continuous_fst) ?_
    · exact (loopFun p).continuous.comp continuous_boxRescale
    · exact continuous_subtype_val.comp (γ.continuous.comp (continuous_projIcc.comp
        (continuous_const.mul ((continuous_boxRad.comp continuous_snd).sub
          (continuous_boxSize.comp continuous_fst)))))
    · intro q hq
      rw [hq, sub_self, mul_zero, show projIcc (0 : ℝ) 1 zero_le_one 0 = (0 : I) from projIcc_left _,
        γ.source, loopFun_openBox p (boxRescale_mem_openBox hq)]

theorem basepointShift_apply (p : RelGenLoop N (subPair B b)) (γ : Path b c)
    (u : I) (y : I × (I^N)) :
    basepointShift p γ (u, y) = if boxRad y ≤ boxSize u then loopFun p (boxRescale u y)
      else (γ (projIcc 0 1 zero_le_one (2 * (boxRad y - boxSize u))) : Y) := rfl

theorem basepointShift_zero (p : RelGenLoop N (subPair B b)) (γ : Path b c)
    (y : I × (I^N)) : basepointShift p γ (0, y) = loopFun p y := by
  have h1 : boxSize 0 = 1 := by simp [boxSize]
  rw [basepointShift_apply]
  split_ifs with h
  · rw [boxRescale_zero]
  · exact absurd (by rw [h1]; exact boxRad_le_one y) h

theorem basepointShift_mem (p : RelGenLoop N (subPair B b)) (γ : Path b c) (u : I)
    {y : I × (I^N)} (hy : y ∈ Cube.prodBoundary N) : basepointShift p γ (u, y) ∈ B := by
  rw [basepointShift_apply]
  split_ifs with h
  · rcases Cube.mem_prodBoundary_iff.1 hy with (h0 | h1) | ht
    · obtain ⟨s, t⟩ := y
      change s = 0 at h0
      subst h0
      have : boxRescale u ((0 : I), t) = (0, (boxRescale u ((0 : I), t)).2) :=
        Prod.ext boxRescale_fst_zero rfl
      rw [this]
      exact loopFun_zero_mem p _
    · have h1' : boxRad y = boxSize u :=
        le_antisymm h (by rw [boxRad_eq_one (.inl h1)]; exact boxSize_le_one u)
      rw [loopFun_openBox p (boxRescale_mem_openBox h1')]
      exact b.2
    · have h1' : boxRad y = boxSize u :=
        le_antisymm h (by rw [boxRad_eq_one (.inr ht)]; exact boxSize_le_one u)
      rw [loopFun_openBox p (boxRescale_mem_openBox h1')]
      exact b.2
  · exact (γ _).2

theorem basepointShift_one_openBox (p : RelGenLoop N (subPair B b)) (γ : Path b c) {s : I}
    {t : I^N} (hst : s = 1 ∨ t ∈ Cube.boundary N) : basepointShift p γ (1, (s, t)) = (c : Y) := by
  have hr := boxRad_eq_one (y := (s, t)) hst
  have hs : boxSize 1 = 1 / 2 := by norm_num [boxSize]
  rw [basepointShift_apply]
  split_ifs with h
  · rw [hr, hs] at h; norm_num at h
  · rw [hr, hs]; norm_num

/-- At time `1` the shift is a relative cube based at `c`. -/
def shiftedLoop (p : RelGenLoop N (subPair B b)) (γ : Path b c) : RelGenLoop N (subPair B c) :=
  RelGenLoop.mk (X := subPair B c)
    (⟨fun y => basepointShift p γ (1, y),
      (basepointShift p γ).continuous.comp (continuous_const.prodMk continuous_id)⟩)
    (fun t => by
      rw [TopPair.range_ofSubset_map]
      exact basepointShift_mem p γ 1 (Cube.mk_zero_mem_prodBoundary t))
    (fun _ _ hst => basepointShift_one_openBox p γ hst)

theorem homotopicWith_shiftedLoop (p : RelGenLoop N (subPair B b)) (γ : Path b c) :
    (loopFun p).HomotopicWith (loopFun (shiftedLoop p γ))
      fun f => MapsTo f (Cube.prodBoundary N) B :=
  ⟨{ toFun := basepointShift p γ
     continuous_toFun := (basepointShift p γ).continuous
     map_zero_left := basepointShift_zero p γ
     map_one_left := fun _ => rfl
     prop' := fun u _ hy => basepointShift_mem p γ u hy }⟩

/-- A relative cube homotopic through maps of pairs to a map into `B` compresses into `B`. -/
theorem mk_eq_default_of_homotopicWith {n : ℕ} {b : B} (p : RelGenLoop (Fin n) (subPair B b))
    {g₁ : C(I × (I^(Fin n)), Y)}
    (h : (loopFun p).HomotopicWith g₁ fun f => MapsTo f (Cube.prodBoundary (Fin n)) B)
    (h₁ : range g₁ ⊆ B) : RelHomotopyGroup.mk p = default := by
  let e := closedBallHomeomorphProd n
  obtain ⟨H⟩ := h
  have hball : ((loopFun p).comp
      (e : C(closedBall (0 : Fin (n + 1) → ℝ) 1, I × (I^(Fin n))))).HomotopicWith
      (g₁.comp (e : C(_, _))) fun f => MapsTo f {x | (x : Fin (n + 1) → ℝ) ∈ sphere 0 1} B :=
    ⟨{ toFun := fun q => H (q.1, e q.2)
       continuous_toFun := H.continuous.comp
         (continuous_fst.prodMk (e.continuous.comp continuous_snd))
       map_zero_left := fun x => H.apply_zero (e x)
       map_one_left := fun x => H.apply_one (e x)
       prop' := fun t x hx => H.prop t ((closedBallHomeomorphProd_mem_prodBoundary_iff x).2 hx) }⟩
  obtain ⟨g', ⟨G⟩, hg'⟩ := ContinuousMap.HomotopicWith.exists_homotopicRel_range_subset hball
    (by rintro _ ⟨x, rfl⟩; exact h₁ ⟨_, rfl⟩)
  have hG0 (y : I × (I^(Fin n))) : G (0, e.symm y) = loopFun p y := by
    rw [G.apply_zero]
    change loopFun p (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  have hGb (t : I) (y : I × (I^(Fin n))) (hy : y ∈ Cube.prodBoundary (Fin n)) :
      G (t, e.symm y) = loopFun p y := by
    have hy' : (e.symm y : Fin (n + 1) → ℝ) ∈ sphere 0 1 :=
      (closedBallHomeomorphProd_mem_prodBoundary_iff _).1 (by rwa [e.apply_symm_apply])
    have := G.prop t (e.symm y) hy'
    rw [show G (t, e.symm y) = (G.toHomotopy.curry t) (e.symm y) from rfl, this]
    change loopFun p (e (e.symm y)) = _
    rw [e.apply_symm_apply]
  let F : (loopFun p).HomotopyRel (g'.comp (e.symm : C(I × (I^(Fin n)), _)))
      (Cube.prodBoundary (Fin n)) :=
    { toFun := fun q => G (q.1, e.symm q.2)
      continuous_toFun := G.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
      map_zero_left := hG0
      map_one_left := fun y => G.apply_one _
      prop' := fun t y hy => hGb t y hy }
  refine RelHomotopyGroup.mk_eq_default_iff.2
    ⟨g'.comp (e.symm : C(I × (I^(Fin n)), _)), ⟨F⟩, fun y => ?_⟩
  rw [TopPair.range_ofSubset_map]
  exact hg' ⟨_, rfl⟩

/-- **Basepoint change for trivial relative homotopy sets.** If `b` and `c` are joined by a path in
`B` and `π_{n+1}(Y, B, c)` is trivial, then `π_{n+1}(Y, B, b)` is trivial. -/
theorem subsingleton_relHomotopyGroup_of_joined {n : ℕ} {b c : B} (hbc : Joined b c)
    (h : Subsingleton (RelHomotopyGroup (Fin n) (subPair B c))) :
    Subsingleton (RelHomotopyGroup (Fin n) (subPair B b)) := by
  refine ⟨fun x y => ?_⟩
  suffices hd : ∀ z : RelHomotopyGroup (Fin n) (subPair B b), z = default by
    rw [hd x, hd y]
  intro z
  obtain ⟨p, rfl⟩ := RelHomotopyGroup.mk_surjective z
  let γ := hbc.somePath
  obtain ⟨F⟩ := RelHomotopyGroup.mk_eq_mk.1
    (Subsingleton.elim (RelHomotopyGroup.mk (shiftedLoop p γ))
      (RelHomotopyGroup.mk RelGenLoop.const))
  have h2 : (loopFun (shiftedLoop p γ)).HomotopicWith
      (loopFun (RelGenLoop.const : RelGenLoop (Fin n) (subPair B c)))
      fun f => MapsTo f (Cube.prodBoundary (Fin n)) B :=
    ⟨{ toHomotopy := F.toHomotopy
       prop' := fun t => (RelGenLoop.mapsTo_prodBoundary (F.prop t)).mono_right
         TopPair.range_ofSubset_map.subset }⟩
  refine mk_eq_default_of_homotopicWith p ((homotopicWith_shiftedLoop p γ).trans h2) ?_
  rintro _ ⟨y, rfl⟩
  exact c.2

end StableAdams.PLocalPicardGroup.HomotopyExcision
