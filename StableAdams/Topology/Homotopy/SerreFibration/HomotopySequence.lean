module

public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The homotopy sequence of a Serre fibration

The natural
cubical homotopy sequence through `π₁` and the pointed component sets. For a Serre fibration
`p : E → B` (cube tests, `IsSerreFibration`), a point `b : B` and a basepoint `e` of the fiber
`F = p⁻¹(b)`, with the cubical homotopy groups `HomotopyGroup (Fin n)` of Mathlib:

* `liftAct`: lifting an `(n+1)`-loop of `B`, read as a homotopy of `n`-cubes in its last coordinate,
  starting at an `n`-loop of `F` and constant at `e` on `∂I^n`, and taking the end face; it is well
  defined on homotopy classes and is a left action of `π_{n+1}(B, b)` on `π_n(F, e)`
  (`liftAct_one`, `liftAct_mul`), in particular of `π₁(B, b)` on the pointed set `π₀(F, e)`;
* `fibBoundary`: the connecting map `π_{n+1}(B, b) → π_n(F, e)`, the action on the basepoint; a
  group homomorphism for `n ≥ 1` (`fibBoundaryHom`);
* exactness of `π_{n+1} E → π_{n+1} B → π_n F → π_n E → π_n B` at every term, as pointed sets
  (`range_fiberIncl_eq`, `range_map_eq_fibBoundary_preimage`, `range_fibBoundary_eq`);
* naturality in maps of fibrations over `B` (`liftAct_natural`, `fibBoundary_natural`, ...);
* the low-degree statements: two classes of `F` become equal in `E` iff they are in one orbit
  (`map_fiberIncl_eq_iff_exists_liftAct`, `joined_iff_exists_liftAct`), and the stabilizer of the
  basepoint is the image of `π_{n+1}(E, e) → π_{n+1}(B, b)` (`stabilizer_eq_range`).
-/

open scoped unitInterval Topology Topology.Homotopy
open Set

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### Coordinates of `I^{m+1} = I^m × I` -/

@[simp]
theorem sp_ins {m : ℕ} (q : Cube m × I) : StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q) = q :=
  StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.apply_symm_apply q

@[simp]
theorem ins_sp {m : ℕ} (z : Cube (m + 1)) : ins (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z) = z :=
  StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.symm_apply_apply z

theorem ins_apply_last {m : ℕ} (y : Cube m) (t : I) : ins (y, t) (Fin.last m) = t := by
  have := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm_snd_eq (ins (y, t))
  rw [sp_ins] at this
  exact this.symm

theorem ins_apply_castSucc {m : ℕ} (y : Cube m) (t : I) (i : Fin m) :
    ins (y, t) i.castSucc = y i := by
  have := splitAtLastComm_fst_apply (ins (y, t)) i
  rw [sp_ins] at this
  exact this.symm

theorem ins_update {m : ℕ} (y : Cube m) (t : I) (i : Fin m) (w : I) :
    ins (Function.update y i w, t) = Function.update (ins (y, t)) i.castSucc w := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [ins_apply_last, Function.update_of_ne (Fin.castSucc_lt_last i).ne', ins_apply_last]
  | cast k =>
    rw [ins_apply_castSucc]
    by_cases h : k = i
    · subst h; simp
    · rw [Function.update_of_ne h, Function.update_of_ne (Fin.castSucc_injective _ |>.ne h),
        ins_apply_castSucc]

theorem update_ins_last {m : ℕ} (y : Cube m) (t w : I) :
    Function.update (ins (y, t)) (Fin.last m) w = ins (y, w) := by
  funext j
  induction j using Fin.lastCases with
  | last => rw [Function.update_self, ins_apply_last]
  | cast k =>
    rw [Function.update_of_ne (Fin.castSucc_lt_last k).ne, ins_apply_castSucc, ins_apply_castSucc]

theorem ins_mem_boundary_zero {m : ℕ} (y : Cube m) : ins (y, 0) ∈ cubeBoundary (m + 1) :=
  (ins_mem_cubeBoundary_iff y 0).2 (Or.inl rfl)

theorem ins_mem_boundary_one {m : ℕ} (y : Cube m) : ins (y, 1) ∈ cubeBoundary (m + 1) :=
  (ins_mem_cubeBoundary_iff y 1).2 (Or.inr (Or.inl rfl))

theorem ins_mem_boundary_of {m : ℕ} {y : Cube m} (hy : y ∈ cubeBoundary m) (t : I) :
    ins (y, t) ∈ cubeBoundary (m + 1) :=
  (ins_mem_cubeBoundary_iff y t).2 (Or.inr (Or.inr hy))

/-- Pointwise formula for concatenation of generalized loops along a coordinate. -/
theorem genLoop_transAt_apply {N : Type u} {X : Type v} [TopologicalSpace X] [DecidableEq N]
    {x : X} (i : N) (f g : Ω^ N X x) (t : I^N) :
    GenLoop.transAt i f g t = if (t i : ℝ) ≤ 1 / 2 then
      f (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i)))
    else g (Function.update t i (Set.projIcc 0 1 zero_le_one (2 * t i - 1))) := by
  simp only [GenLoop.transAt, GenLoop.coe_copy]

theorem projIcc_two_mul_half :
    Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2)) = 1 := by
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, Set.projIcc_right]; rfl

theorem projIcc_two_mul_half_sub :
    Set.projIcc (0 : ℝ) 1 zero_le_one (2 * (1 / 2) - 1) = 0 := by
  rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, Set.projIcc_left]; rfl

theorem continuous_projIcc_two_mul {X : Type w} [TopologicalSpace X] {f : X → I}
    (hf : Continuous f) (c : ℝ) :
    Continuous fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * f x - c) :=
  continuous_projIcc.comp ((continuous_const.mul (continuous_subtype_val.comp hf)).sub
    continuous_const)

theorem continuous_projIcc_two_mul' {X : Type w} [TopologicalSpace X] {f : X → I}
    (hf : Continuous f) : Continuous fun x => Set.projIcc (0 : ℝ) 1 zero_le_one (2 * f x) :=
  continuous_projIcc.comp (continuous_const.mul (continuous_subtype_val.comp hf))

section Lifting

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-! ### Lifting squares -/

/-- Lifting over the square `(I^n × I) × I`, with cube coordinates `(y, u)` and lifting coordinate
`v`: prescribed bottom `v = 0`, prescribed faces `u = 0` and `u = 1`, and constant sides
`y ∈ ∂I^n`. -/
theorem lift_square (hp : IsSerreFibration p) {n : ℕ} (e₀ : E) (f₀ S0 S1 : C(Cube n × I, E))
    (H : C((Cube n × I) × I, B))
    (hf₀b : ∀ y ∈ cubeBoundary n, ∀ u, f₀ (y, u) = e₀)
    (hS0b : ∀ y ∈ cubeBoundary n, ∀ v, S0 (y, v) = e₀)
    (hS1b : ∀ y ∈ cubeBoundary n, ∀ v, S1 (y, v) = e₀)
    (h0 : ∀ y, S0 (y, 0) = f₀ (y, 0)) (h1 : ∀ y, S1 (y, 0) = f₀ (y, 1))
    (hH0 : ∀ q, H (q, 0) = p (f₀ q))
    (hHS0 : ∀ y v, H ((y, 0), v) = p (S0 (y, v)))
    (hHS1 : ∀ y v, H ((y, 1), v) = p (S1 (y, v)))
    (hHb : ∀ y ∈ cubeBoundary n, ∀ u v, H ((y, u), v) = p e₀) :
    ∃ M : C((Cube n × I) × I, E), (∀ q, M (q, 0) = f₀ q) ∧ (∀ y v, M ((y, 0), v) = S0 (y, v)) ∧
      (∀ y v, M ((y, 1), v) = S1 (y, v)) ∧ (∀ y ∈ cubeBoundary n, ∀ u v, M ((y, u), v) = e₀) ∧
      ∀ q, p (M q) = H q := by
  classical
  have hspc : Continuous (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n)) :=
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.continuous
  let S : Cube (n + 1) × I → E := fun q =>
    if (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2 = 0 then S0 ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).1, q.2)
    else if (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2 = 1 then
      S1 ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).1, q.2)
    else e₀
  have hS_ins : ∀ y u v, S (ins (y, u), v) =
      if u = 0 then S0 (y, v) else if u = 1 then S1 (y, v) else e₀ := fun y u v => by
    simp only [S, sp_ins]
  have hc0 : ContinuousOn S ({z | (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).2 = 0} ×ˢ univ) :=
    (S0.continuous.comp ((continuous_fst.comp (hspc.comp continuous_fst)).prodMk
      continuous_snd)).continuousOn.congr fun q hq => by
        have h0' : (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2 = 0 := hq.1
        simp only [S, h0', ↓reduceIte]; rfl
  have hc1 : ContinuousOn S ({z | (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).2 = 1} ×ˢ univ) :=
    (S1.continuous.comp ((continuous_fst.comp (hspc.comp continuous_fst)).prodMk
      continuous_snd)).continuousOn.congr fun q hq => by
        have h1' : (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2 = 1 := hq.1
        simp only [S, h1', one_ne_zero, ↓reduceIte]; rfl
  have hc2 : ContinuousOn S ({z | (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).1 ∈ cubeBoundary n} ×ˢ univ) :=
    continuousOn_const.congr fun q hq => by
      simp only [S]; split_ifs
      · exact hS0b _ hq.1 _
      · exact hS1b _ hq.1 _
      · rfl
  have cl0 : IsClosed ({z | (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n) z).2 = 0} ×ˢ (univ : Set I)) :=
    (isClosed_eq (continuous_snd.comp hspc) continuous_const).prod isClosed_univ
  have cl1 : IsClosed ({z | (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n) z).2 = 1} ×ˢ (univ : Set I)) :=
    (isClosed_eq (continuous_snd.comp hspc) continuous_const).prod isClosed_univ
  have cl2 : IsClosed ({z | (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n) z).1 ∈ cubeBoundary n} ×ˢ
      (univ : Set I)) :=
    ((isClosed_cubeBoundary n).preimage (continuous_fst.comp hspc)).prod isClosed_univ
  have hS : ContinuousOn S (cubeBoundary (n + 1) ×ˢ univ) :=
    ((hc0.union_of_isClosed hc1 cl0 cl1).union_of_isClosed hc2 (cl0.union cl1) cl2).mono
      fun q hq => by
        rcases (mem_cubeBoundary_iff_split q.1).1 hq.1 with h | h | h
        · exact Or.inl (Or.inl ⟨h, trivial⟩)
        · exact Or.inl (Or.inr ⟨h, trivial⟩)
        · exact Or.inr ⟨h, trivial⟩
  let f₀' : C(Cube (n + 1), E) := ⟨fun z => f₀ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z),
    f₀.continuous.comp hspc⟩
  let H' : C(Cube (n + 1) × I, B) := ⟨fun q => H (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1, q.2),
    H.continuous.comp ((hspc.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨L, hL0, hLS, hpL⟩ := (hp.hasRLPSet_diskCylinder (n + 1)).lift_diskCylinder f₀' S hS
    (fun z hz => by
      obtain ⟨⟨y, u⟩, rfl⟩ := ins.surjective z
      rw [hS_ins]
      show _ = f₀ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u)))
      rw [sp_ins]
      rcases (ins_mem_cubeBoundary_iff y u).1 hz with h | h | h
      · subst h; simp [h0]
      · subst h; simp [h1]
      · split_ifs
        · subst_vars; exact h0 y
        · subst_vars; exact h1 y
        · exact (hf₀b y h u).symm)
    H' (fun z => hH0 _)
    (fun z hz s => by
      obtain ⟨⟨y, u⟩, rfl⟩ := ins.surjective z
      rw [hS_ins]
      show H (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u)), s) = _
      rw [sp_ins]
      rcases (ins_mem_cubeBoundary_iff y u).1 hz with h | h | h
      · subst h; simp [hHS0]
      · subst h; simp [hHS1]
      · split_ifs
        · subst_vars; exact hHS0 y s
        · subst_vars; exact hHS1 y s
        · exact hHb y h u s)
  refine ⟨⟨fun q => L (ins q.1, q.2), L.continuous.comp ((ins.continuous.comp continuous_fst).prodMk
    continuous_snd)⟩, fun q => ?_, fun y v => ?_, fun y v => ?_, fun y hy u v => ?_, fun q => ?_⟩
  · show L (ins q, 0) = f₀ q
    rw [hL0]; show f₀ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q)) = f₀ q; rw [sp_ins]
  · show L (ins (y, 0), v) = S0 (y, v)
    rw [hLS _ (ins_mem_boundary_zero y), hS_ins]; simp
  · show L (ins (y, 1), v) = S1 (y, v)
    rw [hLS _ (ins_mem_boundary_one y), hS_ins]; simp
  · show L (ins (y, u), v) = e₀
    rw [hLS _ (ins_mem_boundary_of hy u), hS_ins]
    split_ifs
    · exact hS0b y hy v
    · exact hS1b y hy v
    · rfl
  · show p (L (ins q.1, q.2)) = H q
    rw [hpL]; show H (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q.1), q.2) = H q; rw [sp_ins]

/-! ### The fiber and lifts of loops -/

/-- The fiber `p⁻¹(b)`, with the subspace topology. -/
def fiber (p : C(E, B)) (b : B) : Set E := {x | p x = b}

/-- The inclusion of the fiber. -/
def fiberIncl (p : C(E, B)) (b : B) : C(fiber p b, E) := ⟨Subtype.val, continuous_subtype_val⟩

theorem fiber_spec {b : B} (x : fiber p b) : p x.1 = b := x.2

@[simp]
theorem fiberIncl_apply (b : B) (x : fiber p b) : fiberIncl p b x = x.1 := rfl

/-- A map into `E` landing in the fiber, as a map into the fiber. -/
def toFiber {X : Type w} [TopologicalSpace X] (b : B) (f : C(X, E)) (h : ∀ x, p (f x) = b) :
    C(X, fiber p b) :=
  ⟨fun x => ⟨f x, h x⟩, f.continuous.subtype_mk _⟩

@[simp]
theorem toFiber_apply_val {X : Type w} [TopologicalSpace X] (b : B) (f : C(X, E))
    (h : ∀ x, p (f x) = b) (x : X) : (toFiber b f h x).1 = f x := rfl

/-- `L : I^n × I → E` lifts the `(n+1)`-loop `β` (lifting coordinate the last one), starts at the
`n`-cube `γ` and is constant at `e` on `∂I^n × I`. -/
def IsFibLift (p : C(E, B)) {n : ℕ} {b : B} (e : E) (β : Ω^ (Fin (n + 1)) B b) (γ : Cube n → E)
    (L : C(Cube n × I, E)) : Prop :=
  (∀ y, L (y, 0) = γ y) ∧ (∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = e) ∧
    ∀ y t, p (L (y, t)) = β (ins (y, t))

theorem exists_isFibLift (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (β : Ω^ (Fin (n + 1)) B b) (γ : Ω^ (Fin n) (fiber p b) e) :
    ∃ L, IsFibLift p e.1 β (fun y => (γ y).1) L := by
  obtain ⟨L, h0, hS, hpL⟩ := (hp.hasRLPSet_diskCylinder n).lift_diskCylinder
    ⟨fun y => (γ y).1, continuous_subtype_val.comp γ.1.continuous⟩ (fun _ => e.1)
    continuousOn_const (fun y hy => by
      show e.1 = (γ y).1
      rw [GenLoop.boundary γ y hy])
    ⟨fun q => β (ins q), β.1.continuous.comp ins.continuous⟩
    (fun y => by
      show β (ins (y, 0)) = p (γ y).1
      rw [GenLoop.boundary β _ (ins_mem_boundary_zero y), (γ y).2])
    (fun y hy s => by
      show β (ins (y, s)) = p e.1
      rw [GenLoop.boundary β _ (ins_mem_boundary_of hy s), e.2])
  exact ⟨L, h0, hS, fun y t => hpL (y, t)⟩

/-- The end face of a lift, an `n`-loop in the fiber. -/
def fibEnd {n : ℕ} {b : B} (e : fiber p b) {β : Ω^ (Fin (n + 1)) B b} {γ : Cube n → E}
    {L : C(Cube n × I, E)} (hL : IsFibLift p e.1 β γ L) : Ω^ (Fin n) (fiber p b) e :=
  ⟨toFiber b (L.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩) fun y => by
      show p (L (y, 1)) = b
      rw [hL.2.2]; exact GenLoop.boundary β _ (ins_mem_boundary_one y),
    fun y hy => Subtype.ext (hL.2.1 y hy 1)⟩

@[simp]
theorem fibEnd_apply {n : ℕ} {b : B} (e : fiber p b) {β : Ω^ (Fin (n + 1)) B b} {γ : Cube n → E}
    {L : C(Cube n × I, E)} (hL : IsFibLift p e.1 β γ L) (y : Cube n) :
    (fibEnd e hL y).1 = L (y, 1) := rfl

/-- End faces of lifts of homotopic loops from homotopic starting loops are homotopic. -/
theorem fibEnd_homotopic (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    {β β' : Ω^ (Fin (n + 1)) B b} (hβ : GenLoop.Homotopic β β')
    {γ γ' : Ω^ (Fin n) (fiber p b) e} (hγ : GenLoop.Homotopic γ γ')
    {L L' : C(Cube n × I, E)} (hL : IsFibLift p e.1 β (fun y => (γ y).1) L)
    (hL' : IsFibLift p e.1 β' (fun y => (γ' y).1) L') :
    GenLoop.Homotopic (fibEnd e hL) (fibEnd e hL') := by
  obtain ⟨Hβ⟩ := hβ
  obtain ⟨Hγ⟩ := hγ
  have hβb : ∀ s, ∀ z ∈ cubeBoundary (n + 1), Hβ (s, z) = b := fun s z hz => by
    rw [Hβ.eq_fst s hz]; exact GenLoop.boundary β z hz
  obtain ⟨M, -, hM0, hM1, hMb, hpM⟩ := lift_square hp e.1
    ⟨fun q => (Hγ (q.2, q.1)).1, continuous_subtype_val.comp (Hγ.continuous.comp
      (continuous_snd.prodMk continuous_fst))⟩ L L'
    ⟨fun q => Hβ (q.1.2, ins (q.1.1, q.2)), Hβ.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk
        (ins.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))⟩
    (fun y hy u => by
      show (Hγ (u, y)).1 = e.1
      rw [Hγ.eq_fst u hy]; exact congrArg Subtype.val (GenLoop.boundary γ y hy))
    (fun y hy v => hL.2.1 y hy v) (fun y hy v => hL'.2.1 y hy v)
    (fun y => by
      show L (y, 0) = (Hγ (0, y)).1
      rw [hL.1, Hγ.apply_zero]; rfl)
    (fun y => by
      show L' (y, 0) = (Hγ (1, y)).1
      rw [hL'.1, Hγ.apply_one]; rfl)
    (fun q => by
      show Hβ (q.2, ins (q.1, 0)) = p (Hγ (q.2, q.1)).1
      rw [hβb _ _ (ins_mem_boundary_zero _), (Hγ (q.2, q.1)).2])
    (fun y v => by
      show Hβ (0, ins (y, v)) = p (L (y, v))
      rw [Hβ.apply_zero, hL.2.2]; rfl)
    (fun y v => by
      show Hβ (1, ins (y, v)) = p (L' (y, v))
      rw [Hβ.apply_one, hL'.2.2]; rfl)
    (fun y hy u v => by
      show Hβ (u, ins (y, v)) = p e.1
      rw [hβb _ _ (ins_mem_boundary_of hy v), e.2])
  refine genLoop_homotopic_of_cyl _ _
    (toFiber b (M.comp ⟨fun q => (q, 1), continuous_id.prodMk continuous_const⟩) fun q => by
      show p (M (q, 1)) = b
      rw [hpM]; exact hβb _ _ (ins_mem_boundary_one _))
    (fun y => Subtype.ext (hM0 y 1)) (fun y => Subtype.ext (hM1 y 1))
    (fun y hy t => Subtype.ext (hMb y hy t 1))

/-! ### The action of `π_{n+1}(B, b)` on `π_n(F, e)` and the connecting map -/

/-- The end face of the chosen lift. -/
def liftActLoop (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (β : Ω^ (Fin (n + 1)) B b) (γ : Ω^ (Fin n) (fiber p b) e) : Ω^ (Fin n) (fiber p b) e :=
  fibEnd e (exists_isFibLift hp e β γ).choose_spec

/-- Lifting `(n+1)`-loops of the base, as homotopies of `n`-cubes in the last coordinate, starting at
`n`-loops of the fiber: `π_{n+1}(B, b) → π_n(F, e) → π_n(F, e)`. -/
def liftAct (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) B b → HomotopyGroup (Fin n) (fiber p b) e →
      HomotopyGroup (Fin n) (fiber p b) e :=
  Quotient.lift₂ (fun β γ => (⟦liftActLoop hp e β γ⟧ : HomotopyGroup (Fin n) (fiber p b) e))
    fun _ _ _ _ hβ hγ => Quotient.sound (fibEnd_homotopic hp e hβ hγ _ _)

/-- `liftAct` is computed by any lift. -/
theorem liftAct_mk (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (β : Ω^ (Fin (n + 1)) B b) (γ : Ω^ (Fin n) (fiber p b) e) {L : C(Cube n × I, E)}
    (hL : IsFibLift p e.1 β (fun y => (γ y).1) L) :
    liftAct hp e n ⟦β⟧ ⟦γ⟧ = ⟦fibEnd e hL⟧ :=
  Quotient.sound (fibEnd_homotopic hp e (GenLoop.Homotopic.refl β) (GenLoop.Homotopic.refl γ) _ hL)

/-- **The connecting map** `∂ : π_{n+1}(B, b) → π_n(F, e)`: lift an `(n+1)`-loop, as a homotopy of
`n`-cubes in its last coordinate, starting constantly at `e` and constant at `e` on `∂I^n`; its end
face is an `n`-loop of the fiber. -/
def fibBoundary (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (g : HomotopyGroup (Fin (n + 1)) B b) : HomotopyGroup (Fin n) (fiber p b) e :=
  liftAct hp e n g ⟦GenLoop.const⟧

/-- The connecting map is computed by any lift starting constantly at `e`. -/
theorem fibBoundary_mk (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (β : Ω^ (Fin (n + 1)) B b) {L : C(Cube n × I, E)} (hL : IsFibLift p e.1 β (fun _ => e.1) L) :
    fibBoundary hp e n ⟦β⟧ = ⟦fibEnd e hL⟧ :=
  liftAct_mk hp e β GenLoop.const hL

/-! ### Exactness -/

/-- The composite `π_n F → π_n E → π_n B` is trivial. -/
theorem map_map_fiberIncl {b : B} (e : fiber p b) (n : ℕ) (c : HomotopyGroup (Fin n) (fiber p b) e) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec e)
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) c) =
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) B b) := by
  induction c using Quotient.inductionOn with
  | h γ => exact congrArg _ (GenLoop.ext _ _ fun y => fiber_spec (γ y))

/-- **Exactness at `π_n(E, e)`**: the image of `π_n F → π_n E` is the kernel of `π_n E → π_n B`. -/
theorem range_fiberIncl_eq (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ) :
    Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberIncl p b)
        (rfl : fiberIncl p b e = e.1)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) p (fiber_spec e) ⁻¹'
        {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) B b)} := by
  ext α
  constructor
  · rintro ⟨c, rfl⟩
    exact map_map_fiberIncl e n c
  · intro h
    induction α using Quotient.inductionOn with
    | h α =>
    have h' : (⟦StableAdams.CubicalRelativeHomotopy.GenLoop.map p (fiber_spec e) α⟧ : HomotopyGroup (Fin n) B b) =
      ⟦GenLoop.const⟧ := h
    obtain ⟨K⟩ := Quotient.exact h'
    obtain ⟨M, hM0, hMS, hpM⟩ := (hp.hasRLPSet_diskCylinder n).lift_diskCylinder α.1
      (fun _ => e.1) continuousOn_const (fun y hy => (GenLoop.boundary α y hy).symm)
      ⟨fun q => K (q.2, q.1), K.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
      (fun y => by show K (0, y) = p (α y); rw [K.apply_zero]; rfl)
      (fun y hy s => by
        show K (s, y) = p e.1
        rw [K.eq_fst s hy]
        show p (α y) = p e.1
        rw [GenLoop.boundary α y hy]; rfl)
    let γ : Ω^ (Fin n) (fiber p b) e :=
      ⟨toFiber b (M.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩) fun y => by
          show p (M (y, 1)) = b
          rw [hpM]; show K (1, y) = b; rw [K.apply_one]; rfl,
        fun y hy => Subtype.ext (hMS y hy 1)⟩
    exact ⟨⟦γ⟧, (Quotient.sound (genLoop_homotopic_of_cyl α _ M hM0 (fun y => rfl)
      (fun y hy t => hMS y hy t))).symm⟩

/-- The composite `π_{n+1} E → π_{n+1} B → π_n F` is trivial. -/
theorem fibBoundary_map (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (α : HomotopyGroup (Fin (n + 1)) E e.1) :
    fibBoundary hp e n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec e) α) =
      (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber p b) e) := by
  induction α using Quotient.inductionOn with
  | h α =>
  have hL : IsFibLift p e.1 (StableAdams.CubicalRelativeHomotopy.GenLoop.map p (fiber_spec e) α) (fun _ => e.1)
      ⟨fun q => α (ins q), α.1.continuous.comp ins.continuous⟩ :=
    ⟨fun y => GenLoop.boundary α _ (ins_mem_boundary_zero y),
      fun y hy t => GenLoop.boundary α _ (ins_mem_boundary_of hy t), fun y t => rfl⟩
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, fibBoundary_mk hp e _ hL]
  exact congrArg _ (GenLoop.ext _ _ fun y =>
    Subtype.ext (GenLoop.boundary α _ (ins_mem_boundary_one y)))

/-- **Exactness at `π_{n+1}(B, b)`**: the image of `π_{n+1} E → π_{n+1} B` is the kernel of the
connecting map `∂ : π_{n+1} B → π_n F`. -/
theorem range_map_eq_fibBoundary_preimage (hp : IsSerreFibration p) {b : B} (e : fiber p b)
    (n : ℕ) :
    Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) p (fiber_spec e)) =
      fibBoundary hp e n ⁻¹' {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber p b) e)} := by
  ext g
  constructor
  · rintro ⟨α, rfl⟩
    exact fibBoundary_map hp e n α
  · intro h
    induction g using Quotient.inductionOn with
    | h β =>
    obtain ⟨L, hL⟩ := exists_isFibLift hp e β GenLoop.const
    have h' : fibBoundary hp e n ⟦β⟧ = ⟦GenLoop.const⟧ := h
    rw [fibBoundary_mk hp e β hL] at h'
    obtain ⟨G⟩ := Quotient.exact h'
    obtain ⟨M, -, hMS0, hMS1, hMb, hpM⟩ := lift_square hp e.1 L (ContinuousMap.const _ e.1)
      ⟨fun q => (G (q.2, q.1)).1, continuous_subtype_val.comp
        (G.continuous.comp (continuous_snd.prodMk continuous_fst))⟩
      ⟨fun q => β (ins q.1), β.1.continuous.comp (ins.continuous.comp continuous_fst)⟩
      (fun y hy u => hL.2.1 y hy u) (fun _ _ _ => rfl)
      (fun y hy v => by
        show (G (v, y)).1 = e.1
        rw [G.eq_fst v hy]; exact hL.2.1 y hy 1)
      (fun y => (hL.1 y).symm)
      (fun y => by show (G (0, y)).1 = L (y, 1); rw [G.apply_zero]; rfl)
      (fun q => by show β (ins q) = p (L q); exact (hL.2.2 q.1 q.2).symm)
      (fun y v => by
        show β (ins (y, 0)) = p e.1
        rw [GenLoop.boundary β _ (ins_mem_boundary_zero y), e.2])
      (fun y v => by
        show β (ins (y, 1)) = p (G (v, y)).1
        rw [GenLoop.boundary β _ (ins_mem_boundary_one y), (G (v, y)).2])
      (fun y hy u v => by
        show β (ins (y, u)) = p e.1
        rw [GenLoop.boundary β _ (ins_mem_boundary_of hy u), e.2])
    let α : Ω^ (Fin (n + 1)) E e.1 :=
      ⟨⟨fun z => M (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z, 1), M.continuous.comp
          (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.continuous.prodMk continuous_const)⟩, fun z hz => by
        obtain ⟨⟨y, u⟩, rfl⟩ := ins.surjective z
        show M (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u)), 1) = e.1
        rw [sp_ins]
        rcases (ins_mem_cubeBoundary_iff y u).1 hz with h | h | h
        · subst h; exact hMS0 y 1
        · subst h; rw [hMS1]; show (G (1, y)).1 = e.1; rw [G.apply_one]; rfl
        · exact hMb y h u 1⟩
    refine ⟨⟦α⟧, ?_⟩
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
    exact congrArg _ (GenLoop.ext _ _ fun z => by
      show p (M (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z, 1)) = β z
      rw [hpM]; show β (ins (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z)) = β z; rw [ins_sp])

/-- The composite `π_{n+1} B → π_n F → π_n E` is trivial. -/
theorem map_fiberIncl_fibBoundary (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (g : HomotopyGroup (Fin (n + 1)) B b) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1)
      (fibBoundary hp e n g) = (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) E e.1) := by
  induction g using Quotient.inductionOn with
  | h β =>
  obtain ⟨L, hL⟩ := exists_isFibLift hp e β GenLoop.const
  rw [fibBoundary_mk hp e β hL, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  exact Quotient.sound (genLoop_homotopic_of_cyl _ _
    ⟨fun q => L (q.1, σ q.2), L.continuous.comp (continuous_fst.prodMk
      (unitInterval.continuous_symm.comp continuous_snd))⟩
    (fun y => by show L (y, σ 0) = L (y, 1); rw [unitInterval.symm_zero])
    (fun y => by show L (y, σ 1) = e.1; rw [unitInterval.symm_one]; exact hL.1 y)
    (fun y hy t => hL.2.1 y hy _))

/-- **Exactness at `π_n(F, e)`**: the image of the connecting map is the kernel of
`π_n F → π_n E`. -/
theorem range_fibBoundary_eq (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ) :
    Set.range (fibBoundary hp e n) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin n) (fiberIncl p b) (rfl : fiberIncl p b e = e.1) ⁻¹'
        {(⟦GenLoop.const⟧ : HomotopyGroup (Fin n) E e.1)} := by
  ext c
  constructor
  · rintro ⟨g, rfl⟩
    exact map_fiberIncl_fibBoundary hp e n g
  · intro h
    induction c using Quotient.inductionOn with
    | h γ =>
    have h' : (⟦StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) γ⟧ :
      HomotopyGroup (Fin n) E e.1) = ⟦GenLoop.const⟧ := h
    obtain ⟨K⟩ := Quotient.exact h'
    have hK1 : ∀ y, K (1, y) = e.1 := fun y => K.apply_one y
    have hK0 : ∀ y, K (0, y) = (γ y).1 := fun y => K.apply_zero y
    have hKb : ∀ s, ∀ y ∈ cubeBoundary n, K (s, y) = e.1 := fun s y hy => by
      rw [K.eq_fst s hy]; exact congrArg Subtype.val (GenLoop.boundary γ y hy)
    have hsp := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n) |>.continuous
    let β : Ω^ (Fin (n + 1)) B b :=
      ⟨⟨fun z => p (K (σ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).2, (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).1)),
        p.continuous.comp (K.continuous.comp ((unitInterval.continuous_symm.comp
          (continuous_snd.comp hsp)).prodMk (continuous_fst.comp hsp)))⟩, fun z hz => by
        obtain ⟨⟨y, u⟩, rfl⟩ := ins.surjective z
        show p (K (σ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u))).2,
          (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u))).1)) = b
        rw [sp_ins]
        rcases (ins_mem_cubeBoundary_iff y u).1 hz with h | h | h
        · subst h; rw [unitInterval.symm_zero, hK1]; exact e.2
        · subst h; rw [unitInterval.symm_one, hK0]; exact (γ y).2
        · rw [hKb _ _ h]; exact e.2⟩
    have hL : IsFibLift p e.1 β (fun _ => e.1)
        ⟨fun q => K (σ q.2, q.1), K.continuous.comp ((unitInterval.continuous_symm.comp
          continuous_snd).prodMk continuous_fst)⟩ :=
      ⟨fun y => by show K (σ 0, y) = e.1; rw [unitInterval.symm_zero, hK1],
        fun y hy t => hKb _ y hy,
        fun y t => by
          show p (K (σ t, y)) = p (K (σ (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, t))).2,
            (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, t))).1))
          rw [sp_ins]⟩
    refine ⟨⟦β⟧, ?_⟩
    rw [fibBoundary_mk hp e β hL]
    exact congrArg _ (GenLoop.ext _ _ fun y => Subtype.ext (by
      show K (σ 1, y) = (γ y).1
      rw [unitInterval.symm_one, hK0]))

/-! ### The action of `π_{n+1}(B, b)` on `π_n(F, e)` -/

theorem liftAct_one (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (c : HomotopyGroup (Fin n) (fiber p b) e) : liftAct hp e n 1 c = c := by
  induction c using Quotient.inductionOn with
  | h γ =>
  have hL : IsFibLift p e.1 (GenLoop.const : Ω^ (Fin (n + 1)) B b) (fun y => (γ y).1)
      ⟨fun q => (γ q.1).1, continuous_subtype_val.comp (γ.1.continuous.comp continuous_fst)⟩ :=
    ⟨fun y => rfl, fun y hy t => congrArg Subtype.val (GenLoop.boundary γ y hy),
      fun y t => fiber_spec (γ y)⟩
  rw [HomotopyGroup.one_def, liftAct_mk hp e _ γ hL]
  exact congrArg _ (GenLoop.ext _ _ fun y => rfl)

/-- Lifting a product lifts the second factor first: `(g * h) • c = g • (h • c)`. -/
theorem liftAct_mul (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (g h : HomotopyGroup (Fin (n + 1)) B b) (c : HomotopyGroup (Fin n) (fiber p b) e) :
    liftAct hp e n (g * h) c = liftAct hp e n g (liftAct hp e n h c) := by
  induction g using Quotient.inductionOn with
  | h ω =>
  induction h using Quotient.inductionOn with
  | h ω' =>
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L', hL'⟩ := exists_isFibLift hp e ω' γ
  obtain ⟨L, hL⟩ := exists_isFibLift hp e ω (fibEnd e hL')
  have hm := (HomotopyGroup.mul_spec (i := Fin.last n) (p := ω) (q := ω') :
    ((· * ·) : _ → _ → HomotopyGroup (Fin (n + 1)) B b) ⟦ω⟧ ⟦ω'⟧ = _)
  beta_reduce at hm
  let L'' : C(Cube n × I, E) :=
    ⟨fun q => if (q.2 : ℝ) ≤ 1 / 2 then L' (q.1, Set.projIcc 0 1 zero_le_one (2 * q.2 - 0))
      else L (q.1, Set.projIcc 0 1 zero_le_one (2 * q.2 - 1)), by
      refine Continuous.if_le (L'.continuous.comp (continuous_fst.prodMk
          (continuous_projIcc_two_mul continuous_snd 0)))
        (L.continuous.comp (continuous_fst.prodMk (continuous_projIcc_two_mul continuous_snd 1)))
        (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq => ?_
      rw [hq, sub_zero, projIcc_two_mul_half, projIcc_two_mul_half_sub, hL.1]
      rfl⟩
  have hv : ∀ y t, L'' (y, t) = if (t : ℝ) ≤ 1 / 2 then
      L' (y, Set.projIcc 0 1 zero_le_one (2 * t - 0))
      else L (y, Set.projIcc 0 1 zero_le_one (2 * t - 1)) := fun _ _ => rfl
  have hL'' : IsFibLift p e.1 (GenLoop.transAt (Fin.last n) ω' ω) (fun y => (γ y).1) L'' := by
    refine ⟨fun y => ?_, fun y hy t => ?_, fun y t => ?_⟩
    · rw [hv, ite_eq_left (by norm_num), Set.Icc.coe_zero, mul_zero, sub_zero, Set.projIcc_left]
      exact hL'.1 y
    · rw [hv]; split_ifs
      · exact hL'.2.1 y hy _
      · exact hL.2.1 y hy _
    · rw [hv, genLoop_transAt_apply, ins_apply_last, update_ins_last, update_ins_last]
      split_ifs
      · rw [hL'.2.2, sub_zero]
      · rw [hL.2.2]
  rw [hm, liftAct_mk hp e _ γ hL'', liftAct_mk hp e ω' γ hL', liftAct_mk hp e ω _ hL]
  refine congrArg _ (GenLoop.ext _ _ fun y => Subtype.ext ?_)
  show L'' (y, 1) = L (y, 1)
  rw [hv, ite_eq_right (by norm_num), Set.Icc.coe_one, show (2 : ℝ) * 1 - 1 = 1 by norm_num,
    Set.projIcc_right]
  rfl

/-- Two classes of the fiber have the same image in `π_n(E, e)` iff they lie in one orbit of the
lifting action. -/
theorem map_fiberIncl_eq_iff_exists_liftAct (hp : IsSerreFibration p) {b : B} (e : fiber p b)
    (n : ℕ) (c c' : HomotopyGroup (Fin n) (fiber p b) e) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) c =
        StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) c' ↔
      ∃ g, liftAct hp e n g c = c' := by
  induction c using Quotient.inductionOn with
  | h γ =>
  induction c' using Quotient.inductionOn with
  | h γ' =>
  constructor
  · intro h
    have h' : (⟦StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) γ⟧ :
      HomotopyGroup (Fin n) E e.1) = ⟦StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberIncl p b) rfl γ'⟧ := h
    obtain ⟨K⟩ := Quotient.exact h'
    have hK0 : ∀ y, K (0, y) = (γ y).1 := fun y => K.apply_zero y
    have hK1 : ∀ y, K (1, y) = (γ' y).1 := fun y => K.apply_one y
    have hKb : ∀ s, ∀ y ∈ cubeBoundary n, K (s, y) = e.1 := fun s y hy => by
      rw [K.eq_fst s hy]; exact congrArg Subtype.val (GenLoop.boundary γ y hy)
    have hsp := StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n) |>.continuous
    let ω : Ω^ (Fin (n + 1)) B b :=
      ⟨⟨fun z => p (K ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).2, (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm z).1)),
        p.continuous.comp (K.continuous.comp ((continuous_snd.comp hsp).prodMk
          (continuous_fst.comp hsp)))⟩, fun z hz => by
        obtain ⟨⟨y, u⟩, rfl⟩ := ins.surjective z
        show p (K ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u))).2,
          (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, u))).1)) = b
        rw [sp_ins]
        rcases (ins_mem_cubeBoundary_iff y u).1 hz with h | h | h
        · subst h; rw [hK0]; exact fiber_spec (γ y)
        · subst h; rw [hK1]; exact fiber_spec (γ' y)
        · rw [hKb _ _ h]; exact fiber_spec e⟩
    have hL : IsFibLift p e.1 ω (fun y => (γ y).1)
        ⟨fun q => K (q.2, q.1), K.continuous.comp (continuous_snd.prodMk continuous_fst)⟩ :=
      ⟨fun y => hK0 y, fun y hy t => hKb _ y hy,
        fun y t => by
          show p (K (t, y)) = p (K ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, t))).2,
            (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins (y, t))).1))
          rw [sp_ins]⟩
    refine ⟨⟦ω⟧, ?_⟩
    rw [liftAct_mk hp e ω γ hL]
    exact congrArg _ (GenLoop.ext _ _ fun y => Subtype.ext (hK1 y))
  · rintro ⟨g, hg⟩
    induction g using Quotient.inductionOn with
    | h ω =>
    obtain ⟨L, hL⟩ := exists_isFibLift hp e ω γ
    rw [liftAct_mk hp e ω γ hL] at hg
    rw [← hg]
    exact Quotient.sound (genLoop_homotopic_of_cyl _ _ L hL.1 (fun y => rfl) hL.2.1)

/-- **The stabilizer of the basepoint** is the image of `π_{n+1}(E, e) → π_{n+1}(B, b)`. -/
theorem stabilizer_eq_range (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ) :
    {g | liftAct hp e n g ⟦GenLoop.const⟧ = ⟦GenLoop.const⟧} =
      Set.range (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (n + 1)) p (fiber_spec e)) :=
  (range_map_eq_fibBoundary_preimage hp e n).symm

/-! ### Points of the fiber and `π₀` -/

/-- The class in `π₀(X, x₀)` of a point. -/
def pt0 {X : Type w} [TopologicalSpace X] (x₀ x : X) : HomotopyGroup (Fin 0) X x₀ :=
  ⟦(genLoopHomeoOfIsEmpty (Fin 0) x₀).symm x⟧

theorem pt0_eq_iff {X : Type w} [TopologicalSpace X] (x₀ x x' : X) :
    pt0 x₀ x = pt0 x₀ x' ↔ Joined x x' := by
  rw [← (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x₀)).injective.eq_iff]
  exact Quotient.eq (r := pathSetoid X)

/-- **Low degree**: two points of the fiber lie in the same path component of `E` iff their
components lie in one orbit of `π₁(B, b)`. -/
theorem joined_iff_exists_liftAct (hp : IsSerreFibration p) {b : B} (e : fiber p b)
    (x x' : fiber p b) :
    Joined x.1 x'.1 ↔ ∃ g : HomotopyGroup (Fin 1) B b, liftAct hp e 0 g (pt0 e x) = pt0 e x' := by
  rw [← pt0_eq_iff e.1]
  exact map_fiberIncl_eq_iff_exists_liftAct hp e 0 (pt0 e x) (pt0 e x')

/-! ### The connecting map is a homomorphism in positive degrees -/

/-- The slice of a lift at time `t`, a generalized loop of `E`. -/
def liftSlice {n : ℕ} {b : B} {e : fiber p b} {β : Ω^ (Fin (n + 1)) B b} {γ : Cube n → E}
    {L : C(Cube n × I, E)} (hL : IsFibLift p e.1 β γ L) (t : I) : Ω^ (Fin n) E e.1 :=
  ⟨⟨fun y => L (y, t), L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun y hy => hL.2.1 y hy t⟩

theorem fibBoundary_mul (hp : IsSerreFibration p) {b : B} (e : fiber p b) (m : ℕ)
    (g h : HomotopyGroup (Fin (m + 2)) B b) :
    fibBoundary hp e (m + 1) (g * h) = fibBoundary hp e (m + 1) g * fibBoundary hp e (m + 1) h := by
  induction g using Quotient.inductionOn with
  | h β =>
  induction h using Quotient.inductionOn with
  | h β' =>
  obtain ⟨L, hL⟩ := exists_isFibLift hp e β GenLoop.const
  obtain ⟨L', hL'⟩ := exists_isFibLift hp e β' GenLoop.const
  let i : Fin (m + 1) := 0
  have hm := (HomotopyGroup.mul_spec (i := i.castSucc) (p := β) (q := β') :
    ((· * ·) : _ → _ → HomotopyGroup (Fin (m + 2)) B b) ⟦β⟧ ⟦β'⟧ = _)
  beta_reduce at hm
  let L'' : C(Cube (m + 1) × I, E) :=
    ⟨fun q => if (q.1 i : ℝ) ≤ 1 / 2 then
        L' (Function.update q.1 i (Set.projIcc 0 1 zero_le_one (2 * q.1 i)), q.2)
      else L (Function.update q.1 i (Set.projIcc 0 1 zero_le_one (2 * q.1 i - 1)), q.2), by
      have hci : Continuous fun q : Cube (m + 1) × I => q.1 i :=
        (continuous_apply i).comp continuous_fst
      refine Continuous.if_le (L'.continuous.comp ((continuous_fst.update i
          (continuous_projIcc_two_mul' hci)).prodMk continuous_snd))
        (L.continuous.comp ((continuous_fst.update i
          (continuous_projIcc_two_mul hci 1)).prodMk continuous_snd))
        (continuous_subtype_val.comp hci) continuous_const fun q hq => ?_
      rw [hq, projIcc_two_mul_half, projIcc_two_mul_half_sub]
      have h1 : Function.update q.1 i (1 : I) ∈ cubeBoundary (m + 1) :=
        ⟨i, Or.inr (Function.update_self _ _ _)⟩
      have h0 : Function.update q.1 i (0 : I) ∈ cubeBoundary (m + 1) :=
        ⟨i, Or.inl (Function.update_self _ _ _)⟩
      exact (hL'.2.1 _ h1 _).trans (hL.2.1 _ h0 _).symm⟩
  have hv : ∀ y t, L'' (y, t) = GenLoop.transAt i (liftSlice hL' t) (liftSlice hL t) y :=
    fun y t => by
      rw [genLoop_transAt_apply]
      rfl
  have hL'' : IsFibLift p e.1 (GenLoop.transAt i.castSucc β' β) (fun _ => e.1) L'' := by
    refine ⟨fun y => ?_, fun y hy t => ?_, fun y t => ?_⟩
    · show (if (y i : ℝ) ≤ 1 / 2 then _ else _) = e.1
      split_ifs
      · exact hL'.1 _
      · exact hL.1 _
    · rw [hv]; exact GenLoop.boundary _ y hy
    · show p (if (y i : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [genLoop_transAt_apply, ins_apply_castSucc, ← ins_update, ← ins_update]
      split_ifs
      · exact hL'.2.2 _ _
      · exact hL.2.2 _ _
  have hend : fibEnd e hL'' = GenLoop.transAt i (fibEnd e hL') (fibEnd e hL) :=
    GenLoop.ext _ _ fun y => Subtype.ext (by
      show (if (y i : ℝ) ≤ 1 / 2 then _ else _) = _
      rw [genLoop_transAt_apply]
      split_ifs <;> rfl)
  rw [hm, fibBoundary_mk hp e _ hL'', fibBoundary_mk hp e β hL, fibBoundary_mk hp e β' hL', hend]
  exact (HomotopyGroup.mul_spec (i := i)).symm

/-- **The connecting map is a group homomorphism** `π_{m+2}(B, b) →* π_{m+1}(F, e)`. -/
def fibBoundaryHom (hp : IsSerreFibration p) {b : B} (e : fiber p b) (m : ℕ) :
    HomotopyGroup (Fin (m + 2)) B b →* HomotopyGroup (Fin (m + 1)) (fiber p b) e :=
  MonoidHom.mk' (fibBoundary hp e (m + 1)) (fibBoundary_mul hp e m)

@[simp]
theorem fibBoundaryHom_apply (hp : IsSerreFibration p) {b : B} (e : fiber p b) (m : ℕ)
    (g : HomotopyGroup (Fin (m + 2)) B b) : fibBoundaryHom hp e m g = fibBoundary hp e (m + 1) g :=
  rfl

/-! ### Naturality -/

section Natural

variable {E' : Type w} [TopologicalSpace E'] {p' : C(E', B)}

/-- A map of spaces over `B` restricts to the fibers. -/
def fiberMap (a : C(E, E')) (ha : p'.comp a = p) (b : B) : C(fiber p b, fiber p' b) :=
  toFiber b (a.comp (fiberIncl p b)) fun x => by
    show p' (a x.1) = b
    exact (congrArg (fun f : C(E, B) => f x.1) ha).trans x.2

@[simp]
theorem fiberMap_apply_val (a : C(E, E')) (ha : p'.comp a = p) (b : B) (x : fiber p b) :
    (fiberMap a ha b x).1 = a x.1 := rfl

/-- Naturality of the lifting action in maps of Serre fibrations over `B`. -/
theorem liftAct_natural (hp : IsSerreFibration p) (hp' : IsSerreFibration p') (a : C(E, E'))
    (ha : p'.comp a = p) {b : B} (e : fiber p b) (n : ℕ) (g : HomotopyGroup (Fin (n + 1)) B b)
    (c : HomotopyGroup (Fin n) (fiber p b) e) :
    liftAct hp' (fiberMap a ha b e) n g (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl (liftAct hp e n g c) := by
  induction g using Quotient.inductionOn with
  | h β =>
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, hL⟩ := exists_isFibLift hp e β γ
  have ha' : ∀ x, p' (a x) = p x := fun x => congrArg (fun f : C(E, B) => f x) ha
  have hL' : IsFibLift p' (fiberMap a ha b e).1 β
      (fun y => ((StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberMap a ha b) rfl γ) y).1) (a.comp L) :=
    ⟨fun y => by show a (L (y, 0)) = a (γ y).1; rw [hL.1],
      fun y hy t => by show a (L (y, t)) = a e.1; rw [hL.2.1 y hy t],
      fun y t => by show p' (a (L (y, t))) = _; rw [ha', hL.2.2]⟩
  rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, liftAct_mk hp' _ β _ hL', liftAct_mk hp e β γ hL,
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk]
  exact congrArg _ (GenLoop.ext _ _ fun y => rfl)

/-- **Naturality of the connecting map** in maps of Serre fibrations over `B`. -/
theorem fibBoundary_natural (hp : IsSerreFibration p) (hp' : IsSerreFibration p') (a : C(E, E'))
    (ha : p'.comp a = p) {b : B} (e : fiber p b) (n : ℕ) (g : HomotopyGroup (Fin (n + 1)) B b) :
    fibBoundary hp' (fiberMap a ha b e) n g =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl (fibBoundary hp e n g) := by
  have h1 : (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber p' b) (fiberMap a ha b e)) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl
        (⟦GenLoop.const⟧ : HomotopyGroup (Fin n) (fiber p b) e) := by
    rw [StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.GenLoop.map_const]
  rw [fibBoundary, h1]
  exact liftAct_natural hp hp' a ha e n g _

/-- Naturality of `π_n F → π_n E`. -/
theorem map_fiberIncl_natural (a : C(E, E')) (ha : p'.comp a = p) {b : B} (e : fiber p b) (n : ℕ)
    (c : HomotopyGroup (Fin n) (fiber p b) e) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p' b) rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberMap a ha b) rfl c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) c) := by
  induction c using Quotient.inductionOn with
  | h γ => exact congrArg _ (GenLoop.ext _ _ fun y => rfl)

/-- Naturality of `π_n E → π_n B`. -/
theorem map_proj_natural (a : C(E, E')) (ha : p'.comp a = p) {b : B} (e : fiber p b) (n : ℕ)
    (α : HomotopyGroup (Fin n) E e.1) :
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p' (fiber_spec (fiberMap a ha b e))
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl α) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec e) α := by
  induction α using Quotient.inductionOn with
  | h α => exact congrArg _ (GenLoop.ext _ _ fun y => congrArg (fun f : C(E, B) => f (α y)) ha)

end Natural

end Lifting

end StableAdams.ArithmeticFractureSquare.Serre
