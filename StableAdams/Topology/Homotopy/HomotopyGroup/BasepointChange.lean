module

public import StableAdams.Topology.MappingSpace.CubicalSphere
public import StableAdams.Topology.Homotopy.SerreFibration.FiberAction
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# Basepoint change along paths

* `basepointChange δ n : π_n(X, x) ≃ π_n(X, y)` for a path `δ : x ⇝ y`: extend an `n`-loop to a
  cube family `I^n × I → X` starting at the loop whose boundary `∂I^n × I` follows `δ`, and take
  the end face (the same free-boundary transport as `ordAct`, for the trivial fibration
  `X → Unit`, with distinct endpoints). It is independent of the choices and depends only on the
  endpoint-fixed homotopy class of `δ`, is functorial (`basepointChange_refl`,
  `basepointChange_trans`), has inverse given by `δ.symm`, is multiplicative in positive degrees
  (`basepointChangeMulEquiv`), is `ordAct` for a loop (`basepointChange_loop`), and is natural in
  maps of spaces (`basepointChange_map`).
* Free homotopies: for `H : f ≃ g`, `π_n(g) = (transport along t ↦ H(t, x)) ∘ π_n(f)`
  (`basepointChange_homotopy`); hence a homotopy equivalence is a cubical weak equivalence
  (`isCubicalWeakEquivalence_of_homotopyEquiv`), bijective on `π_n` at every basepoint.
* For `n ≥ 2`, `j ≥ 1`: the
  identification of `π_j` at any component with `π_j` at `const` through the translation
  `(T_α)_*` (an isomorphism) and transport along a path (`componentMulEquiv`), under which the
  pinch-fold acts as the `k`-th power at every component of `Map_*(S^n, Z)`
  (`ptPre_pinchFold_component_homotopyGroup`).
-/

open scoped unitInterval Topology Topology.Homotopy
open Set Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

section PathLift

variable {X : Type u} [TopologicalSpace X]

/-- `L : I^n × I → X` starts at the cube `γ` and follows the path `δ` on `∂I^n × I`. -/
def IsPathLift {n : ℕ} {x y : X} (δ : Path x y) (γ : Cube n → X) (L : C(Cube n × I, X)) : Prop :=
  (∀ z, L (z, 0) = γ z) ∧ ∀ z ∈ cubeBoundary n, ∀ t, L (z, t) = δ t

theorem exists_isPathLift {n : ℕ} {x y : X} (δ : Path x y) (γ : Ω^ (Fin n) X x) :
    ∃ L, IsPathLift δ γ L := by
  obtain ⟨L, h0, hS, -⟩ := ((isSerreFibration_toUnit X).hasRLPSet_diskCylinder n).lift_diskCylinder
    γ.1 (fun q => δ q.2) (δ.continuous.comp continuous_snd).continuousOn
    (fun z hz => by
      show δ 0 = γ z
      rw [δ.source, GenLoop.boundary γ z hz])
    (ContinuousMap.const _ ()) (fun _ => rfl) (fun _ _ _ => rfl)
  exact ⟨L, h0, hS⟩

/-- The end face of a path lift, an `n`-loop at the end point. -/
def pathEnd {n : ℕ} {x y : X} (δ : Path x y) {γ : Cube n → X} {L : C(Cube n × I, X)}
    (hL : IsPathLift δ γ L) : Ω^ (Fin n) X y :=
  ⟨L.comp ⟨fun z => (z, 1), continuous_id.prodMk continuous_const⟩,
    fun z hz => (hL.2 z hz 1).trans δ.target⟩

@[simp]
theorem pathEnd_apply {n : ℕ} {x y : X} (δ : Path x y) {γ : Cube n → X} {L : C(Cube n × I, X)}
    (hL : IsPathLift δ γ L) (z : Cube n) : pathEnd δ hL z = L (z, 1) := rfl

/-- End faces of path lifts along endpoint-fixed homotopic paths from homotopic starting loops are
homotopic. -/
theorem pathEnd_homotopic {n : ℕ} {x y : X} {δ δ' : Path x y} (hδ : δ.Homotopic δ')
    {γ γ' : Ω^ (Fin n) X x} (hγ : GenLoop.Homotopic γ γ')
    {L L' : C(Cube n × I, X)} (hL : IsPathLift δ γ L) (hL' : IsPathLift δ' γ' L') :
    GenLoop.Homotopic (pathEnd δ hL) (pathEnd δ' hL') := by
  obtain ⟨Hδ⟩ := hδ
  obtain ⟨Hγ⟩ := hγ
  let sq : C(I × I, X) := Hδ.toContinuousMap
  obtain ⟨M, -, hM0, hM1, hMb, -⟩ := lift_square_sides (isSerreFibration_toUnit X)
    ⟨fun q => Hγ (q.2, q.1), Hγ.continuous.comp (continuous_snd.prodMk continuous_fst)⟩ L L' sq
    (ContinuousMap.const _ ())
    (fun z hz u => by
      show Hγ (u, z) = Hδ (u, 0)
      rw [Hγ.eq_fst u hz, Hδ.source]; exact GenLoop.boundary γ z hz)
    (fun z hz v => by
      show L (z, v) = Hδ (0, v)
      rw [Hδ.apply_zero]; exact hL.2 z hz v)
    (fun z hz v => by
      show L' (z, v) = Hδ (1, v)
      rw [Hδ.apply_one]; exact hL'.2 z hz v)
    (fun z => by
      show L (z, 0) = Hγ (0, z)
      rw [hL.1, Hγ.apply_zero]; rfl)
    (fun z => by
      show L' (z, 0) = Hγ (1, z)
      rw [hL'.1, Hγ.apply_one]; rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  refine genLoop_homotopic_of_cyl _ _ (M.comp ⟨fun q => (q, 1), continuous_id.prodMk continuous_const⟩)
    (fun z => hM0 z 1) (fun z => hM1 z 1)
    (fun z hz t => (hMb z hz t 1).trans (Hδ.target t))

/-- The end face of the chosen path lift. -/
def pathEndLoop {n : ℕ} {x y : X} (δ : Path x y) (γ : Ω^ (Fin n) X x) : Ω^ (Fin n) X y :=
  pathEnd δ (exists_isPathLift δ γ).choose_spec

/-- The underlying function of the basepoint change. -/
def basepointChangeFun {x y : X} (δ : Path x y) (n : ℕ) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) X y :=
  Quotient.lift (fun γ => (⟦pathEndLoop δ γ⟧ : HomotopyGroup (Fin n) X y))
    fun _ _ hγ => Quotient.sound (pathEnd_homotopic (Path.Homotopic.refl δ) hγ _ _)

/-- The basepoint change is computed by any path lift. -/
theorem basepointChangeFun_mk {n : ℕ} {x y : X} (δ : Path x y) (γ : Ω^ (Fin n) X x)
    {L : C(Cube n × I, X)} (hL : IsPathLift δ γ L) :
    basepointChangeFun δ n ⟦γ⟧ = ⟦pathEnd δ hL⟧ :=
  Quotient.sound (pathEnd_homotopic (Path.Homotopic.refl δ) (GenLoop.Homotopic.refl γ) _ hL)

/-- The basepoint change depends only on the endpoint-fixed homotopy class of the path. -/
theorem basepointChangeFun_congr {n : ℕ} {x y : X} {δ δ' : Path x y} (h : δ.Homotopic δ') :
    basepointChangeFun δ n = basepointChangeFun δ' n := by
  funext c
  induction c using Quotient.inductionOn with
  | h γ =>
  exact Quotient.sound (pathEnd_homotopic h (GenLoop.Homotopic.refl γ) _ _)

theorem basepointChangeFun_refl {n : ℕ} (x : X) (c : HomotopyGroup (Fin n) X x) :
    basepointChangeFun (Path.refl x) n c = c := by
  induction c using Quotient.inductionOn with
  | h γ =>
  have hL : IsPathLift (Path.refl x) γ
      ⟨fun q => γ q.1, γ.1.continuous.comp continuous_fst⟩ :=
    ⟨fun _ => rfl, fun z hz _ => GenLoop.boundary γ z hz⟩
  rw [basepointChangeFun_mk _ γ hL]
  exact congrArg _ (GenLoop.ext _ _ fun _ => rfl)

theorem basepointChangeFun_trans {n : ℕ} {x y z : X} (δ : Path x y) (δ' : Path y z)
    (c : HomotopyGroup (Fin n) X x) :
    basepointChangeFun (δ.trans δ') n c = basepointChangeFun δ' n (basepointChangeFun δ n c) := by
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, hL⟩ := exists_isPathLift δ γ
  obtain ⟨L', hL'⟩ := exists_isPathLift δ' (pathEnd δ hL)
  let L'' : C(Cube n × I, X) :=
    ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then L (q.1, Set.projIcc 0 1 zero_le_one (2 * q.2))
      else L' (q.1, Set.projIcc 0 1 zero_le_one (2 * q.2 - 1)), by
      refine Continuous.if_le (L.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc_two_mul' continuous_snd)))
        (L'.continuous.comp (continuous_fst.prodMk (continuous_projIcc_two_mul continuous_snd 1)))
        (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq => ?_
      rw [hq, projIcc_two_mul_half, projIcc_two_mul_half_sub, hL'.1]
      rfl⟩
  have hv : ∀ w t, L'' (w, t) = if (t : ℝ) ≤ 1 / 2 then
      L (w, Set.projIcc 0 1 zero_le_one (2 * t))
      else L' (w, Set.projIcc 0 1 zero_le_one (2 * t - 1)) := fun _ _ => rfl
  have hL'' : IsPathLift (δ.trans δ') γ L'' := by
    refine ⟨fun w => ?_, fun w hw t => ?_⟩
    · rw [hv, ite_eq_left (by norm_num), Set.Icc.coe_zero, mul_zero, Set.projIcc_left]
      exact hL.1 w
    · rw [hv, Path.trans_apply]
      split_ifs with h
      · rw [hL.2 w hw]
        exact congrArg δ (Subtype.ext (by
          rw [Set.projIcc_of_mem]))
      · rw [hL'.2 w hw]
        exact congrArg δ' (Subtype.ext (by
          rw [Set.projIcc_of_mem]))
  rw [basepointChangeFun_mk _ γ hL'', basepointChangeFun_mk δ γ hL,
    basepointChangeFun_mk δ' _ hL']
  refine congrArg _ (GenLoop.ext _ _ fun w => ?_)
  show L'' (w, 1) = L' (w, 1)
  rw [hv, ite_eq_right (by norm_num), Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    Set.projIcc_right]
  rfl

theorem basepointChangeFun_symm_trans {n : ℕ} {x y : X} (δ : Path x y)
    (c : HomotopyGroup (Fin n) X x) :
    basepointChangeFun δ.symm n (basepointChangeFun δ n c) = c := by
  rw [← basepointChangeFun_trans, basepointChangeFun_congr (Path.Homotopic.trans_symm δ),
    basepointChangeFun_refl]

/-- **Basepoint change along a path** `δ : x ⇝ y`, `π_n(X, x) ≃ π_n(X, y)`, with inverse the
basepoint change along `δ.symm`. -/
def basepointChange {x y : X} (δ : Path x y) (n : ℕ) :
    HomotopyGroup (Fin n) X x ≃ HomotopyGroup (Fin n) X y where
  toFun := basepointChangeFun δ n
  invFun := basepointChangeFun δ.symm n
  left_inv := basepointChangeFun_symm_trans δ
  right_inv c := by
    have h := basepointChangeFun_symm_trans δ.symm c
    rwa [Path.symm_symm] at h

theorem basepointChange_apply {x y : X} (δ : Path x y) (n : ℕ) (c : HomotopyGroup (Fin n) X x) :
    basepointChange δ n c = basepointChangeFun δ n c := rfl

/-- `basepointChange` is computed by any path lift. -/
theorem basepointChange_mk {n : ℕ} {x y : X} (δ : Path x y) (γ : Ω^ (Fin n) X x)
    {L : C(Cube n × I, X)} (hL : IsPathLift δ γ L) :
    basepointChange δ n ⟦γ⟧ = ⟦pathEnd δ hL⟧ :=
  basepointChangeFun_mk δ γ hL

theorem basepointChange_symm {x y : X} (δ : Path x y) (n : ℕ) :
    (basepointChange δ n).symm = basepointChange δ.symm n := Equiv.ext fun _ => rfl

/-- Invariance under endpoint-fixed homotopy of the path. -/
theorem basepointChange_congr {n : ℕ} {x y : X} {δ δ' : Path x y} (h : δ.Homotopic δ') :
    basepointChange δ n = basepointChange δ' n :=
  Equiv.ext fun c => congrFun (basepointChangeFun_congr h) c

theorem basepointChange_refl (x : X) (n : ℕ) :
    basepointChange (Path.refl x) n = Equiv.refl _ :=
  Equiv.ext (basepointChangeFun_refl x)

theorem basepointChange_trans {x y z : X} (δ : Path x y) (δ' : Path y z) (n : ℕ) :
    basepointChange (δ.trans δ') n = (basepointChange δ n).trans (basepointChange δ' n) :=
  Equiv.ext (basepointChangeFun_trans δ δ')

/-- The slice at time `t` of a path lift, an `n`-loop at `δ t`. -/
def pathSlice {n : ℕ} {x y : X} {δ : Path x y} {γ : Cube n → X} {L : C(Cube n × I, X)}
    (hL : IsPathLift δ γ L) (t : I) : Ω^ (Fin n) X (δ t) :=
  ⟨⟨fun w => L (w, t), L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun w hw => hL.2 w hw t⟩

/-- In positive degrees the basepoint change is multiplicative. -/
theorem basepointChange_mul {n : ℕ} [NeZero n] {x y : X} (δ : Path x y)
    (c d : HomotopyGroup (Fin n) X x) :
    basepointChange δ n (c * d) = basepointChange δ n c * basepointChange δ n d := by
  induction c using Quotient.inductionOn with
  | h γ =>
  induction d using Quotient.inductionOn with
  | h γ' =>
  obtain ⟨L, hL⟩ := exists_isPathLift δ γ
  obtain ⟨L', hL'⟩ := exists_isPathLift δ γ'
  let i : Fin n := 0
  have hm := (HomotopyGroup.mul_spec (i := i) (p := γ) (q := γ') :
    ((· * ·) : _ → _ → HomotopyGroup (Fin n) X x) ⟦γ⟧ ⟦γ'⟧ = _)
  beta_reduce at hm
  let L'' : C(Cube n × I, X) :=
    ⟨fun q => if (q.1 i : ℝ) ≤ 1 / 2 then
        L' (Function.update q.1 i (Set.projIcc 0 1 zero_le_one (2 * q.1 i)), q.2)
      else L (Function.update q.1 i (Set.projIcc 0 1 zero_le_one (2 * q.1 i - 1)), q.2), by
      have hci : Continuous fun q : Cube n × I => q.1 i :=
        (continuous_apply i).comp continuous_fst
      refine Continuous.if_le (L'.continuous.comp ((continuous_fst.update i
          (continuous_projIcc_two_mul' hci)).prodMk continuous_snd))
        (L.continuous.comp ((continuous_fst.update i
          (continuous_projIcc_two_mul hci 1)).prodMk continuous_snd))
        (continuous_subtype_val.comp hci) continuous_const fun q hq => ?_
      rw [hq, projIcc_two_mul_half, projIcc_two_mul_half_sub]
      have h1 : Function.update q.1 i (1 : I) ∈ cubeBoundary n :=
        ⟨i, Or.inr (Function.update_self _ _ _)⟩
      have h0 : Function.update q.1 i (0 : I) ∈ cubeBoundary n :=
        ⟨i, Or.inl (Function.update_self _ _ _)⟩
      exact (hL'.2 _ h1 _).trans (hL.2 _ h0 _).symm⟩
  have hv : ∀ w t, L'' (w, t) = GenLoop.transAt i (pathSlice hL' t) (pathSlice hL t) w :=
    fun w t => by
      rw [genLoop_transAt_apply]
      rfl
  have hL'' : IsPathLift δ (GenLoop.transAt i γ' γ) L'' := by
    refine ⟨fun w => ?_, fun w hw t => ?_⟩
    · show (if (w i : ℝ) ≤ 1 / 2 then _ else _) = (GenLoop.transAt i γ' γ) w
      rw [genLoop_transAt_apply]
      split_ifs
      · exact hL'.1 _
      · exact hL.1 _
    · rw [hv]; exact GenLoop.boundary _ w hw
  have hend : pathEnd δ hL'' = GenLoop.transAt i (pathEnd δ hL') (pathEnd δ hL) :=
    GenLoop.ext _ _ fun w => by
      show (if (w i : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [genLoop_transAt_apply]
      split_ifs <;> rfl
  rw [hm, basepointChange_mk δ _ hL'', basepointChange_mk δ γ hL, basepointChange_mk δ γ' hL',
    hend]
  exact (HomotopyGroup.mul_spec (i := i)).symm

/-- **Basepoint change as a group isomorphism** in positive degrees. -/
def basepointChangeMulEquiv {x y : X} (δ : Path x y) (n : ℕ) [NeZero n] :
    HomotopyGroup (Fin n) X x ≃* HomotopyGroup (Fin n) X y where
  toEquiv := basepointChange δ n
  map_mul' := basepointChange_mul δ

@[simp]
theorem basepointChangeMulEquiv_apply {x y : X} (δ : Path x y) (n : ℕ) [NeZero n]
    (c : HomotopyGroup (Fin n) X x) : basepointChangeMulEquiv δ n c = basepointChange δ n c := rfl

/-- **For a loop the basepoint change is the ordinary action** of its class. -/
theorem basepointChange_loop {x : X} (n : ℕ) (ℓ : Ω^ (Fin 1) X x) (c : HomotopyGroup (Fin n) X x) :
    basepointChange (genLoopEquivOfUnique (Fin 1) ℓ) n c = ordAct X x n ⟦ℓ⟧ c := by
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, h0, hs⟩ := exists_ordLift ℓ γ
  have hL : IsPathLift (genLoopEquivOfUnique (Fin 1) ℓ) γ L := ⟨h0, hs⟩
  rw [basepointChange_mk _ γ hL, ordAct_mk ℓ γ L h0 hs]
  rfl

/-- **Naturality** of basepoint change in maps of spaces. -/
theorem basepointChange_map {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) {x y : X}
    (δ : Path x y) (n : ℕ) (c : HomotopyGroup (Fin n) X x) :
    basepointChange (δ.map f.continuous) n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl (basepointChange δ n c) := by
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, hL⟩ := exists_isPathLift δ γ
  have hL' : IsPathLift (δ.map f.continuous) (StableAdams.CubicalRelativeHomotopy.GenLoop.map f rfl γ) (f.comp L) :=
    ⟨fun w => congrArg f (hL.1 w), fun w hw t => congrArg f (hL.2 w hw t)⟩
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, basepointChange_mk _ _ hL', basepointChange_mk δ γ hL,
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  rfl

/-- Naturality with the endpoints of the image path renamed. -/
theorem basepointChange_map' {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) {x y : X}
    {x' y' : Y} (hx : f x = x') (hy : f y = y') (δ : Path x y) (n : ℕ)
    (c : HomotopyGroup (Fin n) X x) :
    basepointChange ((δ.map f.continuous).cast hx.symm hy.symm) n
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f hx c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f hy (basepointChange δ n c) := by
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, hL⟩ := exists_isPathLift δ γ
  have hL' : IsPathLift ((δ.map f.continuous).cast hx.symm hy.symm) (StableAdams.CubicalRelativeHomotopy.GenLoop.map f hx γ)
      (f.comp L) :=
    ⟨fun w => congrArg f (hL.1 w), fun w hw t => congrArg f (hL.2 w hw t)⟩
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, basepointChange_mk _ _ hL', basepointChange_mk δ γ hL,
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  rfl

end PathLift

/-! ### Free homotopies and homotopy equivalences -/

section FreeHomotopy

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The track `t ↦ H(t, x)` of a homotopy at a point, a path `f x ⇝ g x`. -/
def homotopyTrack {f g : C(X, Y)} (H : f.Homotopy g) (x : X) : Path (f x) (g x) where
  toFun t := H (t, x)
  continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
  source' := H.apply_zero x
  target' := H.apply_one x

@[simp]
theorem homotopyTrack_apply {f g : C(X, Y)} (H : f.Homotopy g) (x : X) (t : I) :
    homotopyTrack H x t = H (t, x) := rfl

/-- **Free homotopy square**: for a homotopy `H : f ≃ g`, `π_n(f)` followed by basepoint change
along the track of `H` at `x` is `π_n(g)`. -/
theorem basepointChange_homotopy {f g : C(X, Y)} (H : f.Homotopy g) (x : X) (n : ℕ)
    (c : HomotopyGroup (Fin n) X x) :
    basepointChange (homotopyTrack H x) n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map g rfl c := by
  induction c using Quotient.inductionOn with
  | h γ =>
  let L : C(Cube n × I, Y) :=
    ⟨fun q => H (q.2, γ q.1), H.continuous.comp (continuous_snd.prodMk
      (γ.1.continuous.comp continuous_fst))⟩
  have hL : IsPathLift (homotopyTrack H x) (StableAdams.CubicalRelativeHomotopy.GenLoop.map f rfl γ) L :=
    ⟨fun w => H.apply_zero _, fun w hw t => by
      show H (t, γ w) = H (t, x)
      rw [GenLoop.boundary γ w hw]⟩
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, basepointChange_mk _ _ hL, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun w => H.apply_one _)

/-- A self-map homotopic to the identity induces a bijection on every `π_n`, at every
basepoint. -/
theorem bijective_map_of_homotopy_id {h : C(X, X)} (H : h.Homotopy (ContinuousMap.id X)) (x : X)
    (n : ℕ) : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) h (rfl : h x = h x)) := by
  have key : ∀ c, basepointChange (homotopyTrack H x) n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map h rfl c) = c :=
    fun c => (basepointChange_homotopy H x n c).trans (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply c)
  have : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) h (rfl : h x = h x) =
      (basepointChange (homotopyTrack H x) n).symm := by
    funext c
    rw [← key c, Equiv.symm_apply_apply, key]
  rw [this]
  exact Equiv.bijective _

/-- **A homotopy equivalence is a cubical weak homotopy equivalence**: it is bijective on path
components and induces bijections on every `π_n`, `n ≥ 0`, at every basepoint. -/
theorem isCubicalWeakEquivalence_of_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X Y) :
    IsCubicalWeakEquivalence e.toFun := by
  obtain ⟨H⟩ := e.left_inv
  obtain ⟨K⟩ := e.right_inv
  refine ⟨fun y => ⟨e.invFun y, ?_⟩, fun a a' haa => ?_, fun n x => ⟨?_, ?_⟩⟩
  · exact ⟨(homotopyTrack K y).symm.symm⟩
  · have h1 : Joined a (e.invFun (e.toFun a)) := ⟨(homotopyTrack H a).symm⟩
    have h2 : Joined a' (e.invFun (e.toFun a')) := ⟨(homotopyTrack H a').symm⟩
    exact h1.trans ((haa.map e.invFun.continuous).trans h2.symm)
  · intro c c' hcc
    apply (bijective_map_of_homotopy_id H x n).1
    have h := congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.invFun rfl) hcc
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply] at h
    exact h
  · intro b
    obtain ⟨a, ha⟩ := (bijective_map_of_homotopy_id H x n).2
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.invFun rfl b)
    refine ⟨a, (bijective_map_of_homotopy_id K (e.toFun x) n).1 ?_⟩
    have h1 := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply e.toFun rfl e.invFun rfl
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) e.toFun (rfl : e.toFun x = e.toFun x) a)
    have h2 := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply e.invFun rfl e.toFun rfl a
    have h3 := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply e.toFun rfl e.invFun rfl b
    exact h1.symm.trans ((congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.toFun rfl) (h2.trans ha)).trans h3)

/-- The bijection `π_n(X, x) ≃ π_n(Y, e x)` induced by a homotopy equivalence. -/
def homotopyEquivHomotopyGroupEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (n : ℕ) :
    HomotopyGroup (Fin n) X x ≃ HomotopyGroup (Fin n) Y (e.toFun x) :=
  Equiv.ofBijective _ ((isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 n x)

/-- The isomorphism `π_n(X, x) ≃* π_n(Y, e x)`, `n ≥ 1`, induced by a homotopy equivalence. -/
def homotopyEquivHomotopyGroupMulEquiv (e : ContinuousMap.HomotopyEquiv X Y) (x : X) (n : ℕ)
    [NeZero n] : HomotopyGroup (Fin n) X x ≃* HomotopyGroup (Fin n) Y (e.toFun x) :=
  MulEquiv.ofBijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom e.toFun rfl)
    ((isCubicalWeakEquivalence_of_homotopyEquiv e).2.2 n x)

@[simp]
theorem homotopyEquivHomotopyGroupMulEquiv_apply (e : ContinuousMap.HomotopyEquiv X Y) (x : X)
    (n : ℕ) [NeZero n] (c : HomotopyGroup (Fin n) X x) :
    homotopyEquivHomotopyGroupMulEquiv e x n c = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.toFun rfl c := rfl

end FreeHomotopy

/-! ### Identifying `π_j` at a component through a homotopy equivalence and a path -/

section Components

variable {W : Type u} [TopologicalSpace W]

/-- The identification `π_j(W, w₀) ≃* π_j(W, f)`, `j ≥ 1`: the isomorphism induced by a homotopy
equivalence `e` (to `π_j(W, e w₀)`), followed by basepoint change along a path `e w₀ ⇝ f`. -/
def componentMulEquiv (e : ContinuousMap.HomotopyEquiv W W) (w₀ : W) {f : W}
    (ω : Path (e.toFun w₀) f) (j : ℕ) [NeZero j] :
    HomotopyGroup (Fin j) W w₀ ≃* HomotopyGroup (Fin j) W f :=
  (homotopyEquivHomotopyGroupMulEquiv e w₀ j).trans (basepointChangeMulEquiv ω j)

theorem componentMulEquiv_apply (e : ContinuousMap.HomotopyEquiv W W) (w₀ : W) {f : W}
    (ω : Path (e.toFun w₀) f) (j : ℕ) [NeZero j] (a : HomotopyGroup (Fin j) W w₀) :
    componentMulEquiv e w₀ ω j a =
      basepointChange ω j (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.toFun rfl a) := rfl

/-- **Transfer of a multiplier to another component.** If a self-map `P` satisfies
`P_* ∘ e_* = e'_* ∘ (·)^k` on `π_j(W, w₀)` (with `P (e w₀) = e' w₀`), then for every path
`ω : e w₀ ⇝ f`, under the identifications `componentMulEquiv e w₀ ω` at `f` and
`componentMulEquiv e' w₀ (P ∘ ω)` at `P f`, `P_*` is the `k`-th power. -/
theorem map_componentMulEquiv (P : C(W, W)) (e e' : ContinuousMap.HomotopyEquiv W W) (w₀ : W)
    {f : W} (ω : Path (e.toFun w₀) f) (hb : P (e.toFun w₀) = e'.toFun w₀) (j : ℕ) [NeZero j]
    (k : ℤ) (hcomm : ∀ a : HomotopyGroup (Fin j) W w₀,
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map P hb (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e.toFun rfl a) =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map e'.toFun rfl (a ^ k))
    (a : HomotopyGroup (Fin j) W w₀) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map P rfl (componentMulEquiv e w₀ ω j a) =
      componentMulEquiv e' w₀ ((ω.map P.continuous).cast hb.symm rfl) j (a ^ k) := by
  rw [componentMulEquiv_apply, componentMulEquiv_apply, ← hcomm,
    ← basepointChange_map' P hb rfl ω j]

end Components

/-! ### The multiplier at every component of `Map_*(S^n, Z)` (`n ≥ 2`) -/

section SphereComponents

variable {Z : Type w} [TopologicalSpace Z] (n : ℕ) [NeZero n] (z : Z)

/-- Translation of `Map_*(S^n, Z)` by an `n`-loop `α` in cube coordinate `i`: under
`Map_*(S^n, Z) ≅ k Ω^n Z` it is `β ↦ α ·_i β`. A homotopy equivalence. -/
def sphereTranslateAt (i : Fin n) (α : Ω^ (Fin n) Z z) :
    ContinuousMap.HomotopyEquiv (PtMap.{u} (sphereBase n) z) (PtMap.{u} (sphereBase n) z) :=
  ((sphereMapHomeo.{u} n z).toHomotopyEquiv.trans
    (kifyHomotopyEquiv.{u} (translateEquiv i α))).trans
    (sphereMapHomeo.{u} n z).symm.toHomotopyEquiv

theorem sphereLoopEquiv_sphereTranslateAt (i : Fin n) (α : Ω^ (Fin n) Z z)
    (f : PtMap.{u} (sphereBase n) z) :
    sphereLoopEquiv n z (WithGeneratedByTopology.equiv ((sphereTranslateAt.{u} n z i α).toFun f)) =
      GenLoop.transAt i α (sphereLoopEquiv n z (WithGeneratedByTopology.equiv f)) := by
  change WithGeneratedByTopology.equiv (sphereMapHomeo.{u} n z
    ((sphereMapHomeo.{u} n z).symm _)) = _
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem sphereLoopEquiv_ptPre_pinchFold (k : ℤ) (f : PtMap.{u} (sphereBase n) z) :
    sphereLoopEquiv n z (WithGeneratedByTopology.equiv (ptPre.{u} n z (pinchFold n k) f)) =
      pinchZ 0 k (sphereLoopEquiv n z (WithGeneratedByTopology.equiv f)) :=
  sphereLoopEquiv_ptPreSet_pinchFold n z k _

theorem ptMap_ext_sphereLoop {f g : PtMap.{u} (sphereBase n) z}
    (h : sphereLoopEquiv n z (WithGeneratedByTopology.equiv f) =
      sphereLoopEquiv n z (WithGeneratedByTopology.equiv g)) : f = g :=
  WithGeneratedByTopology.equiv.injective ((sphereLoopEquiv n z).injective h)

/-- **For `n ≥ 2` the pinch-fold commutes strictly with translation in the second coordinate**
on `Map_*(S^n, Z)`: `p_k ∘ T_α = T_{p_k α} ∘ p_k`. -/
theorem ptPre_pinchFold_comp_translate (hn : 2 ≤ n) (k : ℤ) (α : Ω^ (Fin n) Z z) :
    (ptPre.{u} n z (pinchFold n k)).comp (sphereTranslateAt.{u} n z (coordOne n hn) α).toFun =
      (sphereTranslateAt.{u} n z (coordOne n hn) (pinchZ 0 k α)).toFun.comp
        (ptPre.{u} n z (pinchFold n k)) := by
  refine ContinuousMap.ext fun f => ptMap_ext_sphereLoop.{u} n z ?_
  change sphereLoopEquiv n z (WithGeneratedByTopology.equiv (ptPre.{u} n z (pinchFold n k)
      ((sphereTranslateAt.{u} n z (coordOne n hn) α).toFun f))) =
    sphereLoopEquiv n z (WithGeneratedByTopology.equiv
      ((sphereTranslateAt.{u} n z (coordOne n hn) (pinchZ 0 k α)).toFun
        (ptPre.{u} n z (pinchFold n k) f)))
  rw [sphereLoopEquiv_ptPre_pinchFold, sphereLoopEquiv_sphereTranslateAt,
    sphereLoopEquiv_sphereTranslateAt, sphereLoopEquiv_ptPre_pinchFold,
    pinchZ_transAt (coordOne_ne n hn)]

theorem ptPre_pinchFold_translate_base (hn : 2 ≤ n) (k : ℤ) (α : Ω^ (Fin n) Z z) :
    ptPre.{u} n z (pinchFold n k)
        ((sphereTranslateAt.{u} n z (coordOne n hn) α).toFun (ptConst.{u} n z)) =
      (sphereTranslateAt.{u} n z (coordOne n hn) (pinchZ 0 k α)).toFun (ptConst.{u} n z) :=
  congrArg (fun F : C(PtMap.{u} (sphereBase n) z, PtMap.{u} (sphereBase n) z) => F (ptConst.{u} n z))
    (ptPre_pinchFold_comp_translate.{u} n z hn k α)

/-- On `Map_*(S^n, Z)`: `(p_k)_* ((T_α)_* a) = (T_{p_k α})_* (a ^ k)` for
`a ∈ π_j(Map_*(S^n, Z), const)`, `j ≥ 1`. -/
theorem ptPre_pinchFold_translate_homotopyGroup (hn : 2 ≤ n) (j : ℕ) [NeZero j] (k : ℤ)
    (α : Ω^ (Fin n) Z z)
    (a : HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z) (ptConst.{u} n z)) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ptPre.{u} n z (pinchFold n k))
        (ptPre_pinchFold_translate_base.{u} n z hn k α)
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (sphereTranslateAt.{u} n z (coordOne n hn) α).toFun rfl a) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (sphereTranslateAt.{u} n z (coordOne n hn) (pinchZ 0 k α)).toFun
        rfl (a ^ k) := by
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr
      (ptPre_pinchFold_comp_translate.{u} n z hn k α) _ (by
        rw [ContinuousMap.comp_apply, ptPre_ptConst]),
    ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ (ptPre_ptConst.{u} n z _),
    ptPre_pinchFold_homotopyGroup]

/-- Every based map `f : S^n → Z` lies in the component of `T_α(const)` for `α` its `n`-loop. -/
theorem joined_sphereTranslateAt_const (i : Fin n) (f : PtMap.{u} (sphereBase n) z) :
    Joined ((sphereTranslateAt.{u} n z i (sphereLoopEquiv n z (WithGeneratedByTopology.equiv f))).toFun
      (ptConst.{u} n z)) f := by
  have h : sphereComponentsEquiv.{u} n z (ZerothHomotopy.mk ((sphereTranslateAt.{u} n z i
      (sphereLoopEquiv n z (WithGeneratedByTopology.equiv f))).toFun (ptConst.{u} n z))) =
      sphereComponentsEquiv.{u} n z (ZerothHomotopy.mk f) := by
    rw [sphereComponentsEquiv_mk, sphereComponentsEquiv_mk, sphereLoopEquiv_sphereTranslateAt]
    have hc : sphereLoopEquiv n z (WithGeneratedByTopology.equiv (ptConst.{u} n z)) =
        GenLoop.const := GenLoop.ext _ _ fun _ => rfl
    rw [hc]
    change hcls (GenLoop.transAt i _ GenLoop.const) = hcls _
    rw [← hcls_mul i, hcls_const, one_mul]
  exact Quotient.exact ((sphereComponentsEquiv.{u} n z).injective h)

/-- **The pinch-fold multiplier at every component of `Map_*(S^n, Z)` (`n ≥ 2`, `j ≥ 1`).**
For any based map `f` with `n`-loop `α` and any path `ω : T_α(const) ⇝ f` (one exists,
`joined_sphereTranslateAt_const`), identify `π_j(Map_*(S^n, Z), const)` with
`π_j(Map_*(S^n, Z), f)` by `(T_α)_*` followed by transport along `ω`, and with
`π_j(Map_*(S^n, Z), p_k ∘ f)` by `(T_{p_k α})_*` followed by transport along `p_k ∘ ω`. Under these
identifications precomposition with the degree-`k` pinch-fold is the `k`-th power. -/
theorem ptPre_pinchFold_component_homotopyGroup (hn : 2 ≤ n) (j : ℕ) [NeZero j] (k : ℤ)
    (α : Ω^ (Fin n) Z z) {f : PtMap.{u} (sphereBase n) z}
    (ω : Path ((sphereTranslateAt.{u} n z (coordOne n hn) α).toFun (ptConst.{u} n z)) f)
    (a : HomotopyGroup (Fin j) (PtMap.{u} (sphereBase n) z) (ptConst.{u} n z)) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (ptPre.{u} n z (pinchFold n k)) rfl
        (componentMulEquiv (sphereTranslateAt.{u} n z (coordOne n hn) α) (ptConst.{u} n z) ω j a) =
      componentMulEquiv (sphereTranslateAt.{u} n z (coordOne n hn) (pinchZ 0 k α))
        (ptConst.{u} n z)
        ((ω.map (ptPre.{u} n z (pinchFold n k)).continuous).cast
          (ptPre_pinchFold_translate_base.{u} n z hn k α).symm rfl) j (a ^ k) :=
  map_componentMulEquiv _ _ _ _ ω (ptPre_pinchFold_translate_base.{u} n z hn k α) j k
    (ptPre_pinchFold_translate_homotopyGroup.{u} n z hn j k α) a

end SphereComponents

end StableAdams.ArithmeticFractureSquare.Serre
