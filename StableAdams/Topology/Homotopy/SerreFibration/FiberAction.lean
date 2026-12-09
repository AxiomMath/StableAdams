module

public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Linter.Style

@[expose] public section

/-!
# The action of `π₁` of the total space on the homotopy groups of the fiber

Let `p : E → B` be a Serre fibration (cube
tests, `IsSerreFibration`), `b : B`, `F = p⁻¹(b)` and `e ∈ F`.

* `loopAct`: for a loop `ℓ` of `E` at `e` and an `n`-loop `a` of `F` at `e`, lift the homotopy
  `(z, t) ↦ p(ℓ t)` of `n`-cubes, starting at `a` and following `ℓ(t)` on `∂I^n × I` (a single
  relative disk-cylinder lift, no lifting function on the whole fiber), and take the end face. It is
  well defined on homotopy classes, computed by any loop lift (`loopAct_mk`), and the unit acts
  trivially (`loopAct_one`).
* `ordAct`: the ordinary action of `π₁(X, x)` on `π_n(X, x)` of any space, the same construction
  for the trivial fibration `X → Unit`; `ordAct_mk` computes it with any cube family whose boundary
  follows the loop. In degree one it is conjugation (`ordAct_one_eq_conj`).
* `loopAct_map_fiberIncl`: the action of `π₁(E, e)` restricted along `π₁(F, e) → π₁(E, e)` is the
  ordinary action of `π₁(F, e)`.
* naturality of the ordinary action in maps of spaces (`ordAct_natural`).
* consequences: if `π₁(E, e)` is trivial, `π₁(F, e)` acts trivially on every `π_n(F, e)` and is
  commutative (`ordAct_fiber_eq_self`, `fiber_pi1_comm`); if `π₁(B, b)` is trivial and `E` is path
  connected, `F` is path connected (`pathConnectedSpace_fiber`).
-/

open scoped unitInterval Topology Topology.Homotopy
open Set

noncomputable section

universe u v w

namespace StableAdams.ArithmeticFractureSquare.Serre

/-! ### Lifting squares with sides following a map of the square -/

section Square

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- Lifting over the square `(I^n × I) × I`, with cube coordinates `(y, u)` and lifting coordinate
`v`: prescribed bottom `v = 0`, prescribed faces `u = 0` and `u = 1`, and sides `y ∈ ∂I^n`
following a prescribed map `sq` of the `(u, v)`-square. -/
theorem lift_square_sides (hp : IsSerreFibration p) {n : ℕ} (f₀ S0 S1 : C(Cube n × I, E))
    (sq : C(I × I, E)) (H : C((Cube n × I) × I, B))
    (hf₀b : ∀ y ∈ cubeBoundary n, ∀ u, f₀ (y, u) = sq (u, 0))
    (hS0b : ∀ y ∈ cubeBoundary n, ∀ v, S0 (y, v) = sq (0, v))
    (hS1b : ∀ y ∈ cubeBoundary n, ∀ v, S1 (y, v) = sq (1, v))
    (h0 : ∀ y, S0 (y, 0) = f₀ (y, 0)) (h1 : ∀ y, S1 (y, 0) = f₀ (y, 1))
    (hH0 : ∀ q, H (q, 0) = p (f₀ q))
    (hHS0 : ∀ y v, H ((y, 0), v) = p (S0 (y, v)))
    (hHS1 : ∀ y v, H ((y, 1), v) = p (S1 (y, v)))
    (hHb : ∀ y ∈ cubeBoundary n, ∀ u v, H ((y, u), v) = p (sq (u, v))) :
    ∃ M : C((Cube n × I) × I, E), (∀ q, M (q, 0) = f₀ q) ∧ (∀ y v, M ((y, 0), v) = S0 (y, v)) ∧
      (∀ y v, M ((y, 1), v) = S1 (y, v)) ∧
      (∀ y ∈ cubeBoundary n, ∀ u v, M ((y, u), v) = sq (u, v)) ∧ ∀ q, p (M q) = H q := by
  classical
  have hspc : Continuous (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (n := n)) :=
    StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm.continuous
  let S : Cube (n + 1) × I → E := fun q =>
    if (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2 = 0 then S0 ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).1, q.2)
    else if (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2 = 1 then
      S1 ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).1, q.2)
    else sq ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2, q.2)
  have hS_ins : ∀ y u v, S (ins (y, u), v) =
      if u = 0 then S0 (y, v) else if u = 1 then S1 (y, v) else sq (u, v) := fun y u v => by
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
    (sq.continuous.comp ((continuous_snd.comp (hspc.comp continuous_fst)).prodMk
      continuous_snd)).continuousOn.congr fun q hq => by
      show S q = sq ((StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm q.1).2, q.2)
      simp only [S]; split_ifs with ha hb
      · rw [hS0b _ hq.1, ha]
      · rw [hS1b _ hq.1, hb]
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
  · show L (ins (y, u), v) = sq (u, v)
    rw [hLS _ (ins_mem_boundary_of hy u), hS_ins]
    split_ifs with ha hb
    · rw [hS0b y hy v, ha]
    · rw [hS1b y hy v, hb]
    · rfl
  · show p (L (ins q.1, q.2)) = H q
    rw [hpL]; show H (StableAdams.CubicalRelativeHomotopy.Cube.splitAtLastComm (ins q.1), q.2) = H q; rw [sp_ins]

end Square

/-! ### Loops as paths -/

section Loops

variable {X : Type u} [TopologicalSpace X] {x : X}

/-- The path traced by a `1`-loop. -/
def lp (ℓ : Ω^ (Fin 1) X x) : C(I, X) :=
  ⟨fun t => ℓ (fun _ => t), ℓ.1.continuous.comp (continuous_pi fun _ => continuous_id)⟩

@[simp]
theorem lp_apply (ℓ : Ω^ (Fin 1) X x) (t : I) : lp ℓ t = ℓ (fun _ => t) := rfl

theorem lp_zero (ℓ : Ω^ (Fin 1) X x) : lp ℓ 0 = x :=
  GenLoop.boundary ℓ _ ⟨0, Or.inl rfl⟩

theorem lp_one (ℓ : Ω^ (Fin 1) X x) : lp ℓ 1 = x :=
  GenLoop.boundary ℓ _ ⟨0, Or.inr rfl⟩

theorem lp_const (t : I) : lp (GenLoop.const : Ω^ (Fin 1) X x) t = x := rfl

end Loops

section Lifting

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-! ### Lifts whose boundary follows a loop of the total space -/

/-- `L : I^n × I → E` starts at the `n`-cube `γ`, follows the loop `ℓ` of `E` on `∂I^n × I`, and
lies over the path `p ∘ ℓ`. -/
def IsLoopLift (p : C(E, B)) {n : ℕ} {x : E} (ℓ : Ω^ (Fin 1) E x) (γ : Cube n → E)
    (L : C(Cube n × I, E)) : Prop :=
  (∀ y, L (y, 0) = γ y) ∧ (∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = lp ℓ t) ∧
    ∀ y t, p (L (y, t)) = p (lp ℓ t)

theorem exists_isLoopLift (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (ℓ : Ω^ (Fin 1) E e.1) (γ : Ω^ (Fin n) (fiber p b) e) :
    ∃ L, IsLoopLift p ℓ (fun y => (γ y).1) L := by
  obtain ⟨L, h0, hS, hpL⟩ := (hp.hasRLPSet_diskCylinder n).lift_diskCylinder
    ⟨fun y => (γ y).1, continuous_subtype_val.comp γ.1.continuous⟩ (fun q => lp ℓ q.2)
    ((lp ℓ).continuous.comp continuous_snd).continuousOn (fun y hy => by
      show lp ℓ 0 = (γ y).1
      rw [lp_zero, GenLoop.boundary γ y hy])
    ⟨fun q => p (lp ℓ q.2), p.continuous.comp ((lp ℓ).continuous.comp continuous_snd)⟩
    (fun y => by
      show p (lp ℓ 0) = p (γ y).1
      rw [lp_zero, e.2, (γ y).2])
    (fun y hy s => rfl)
  exact ⟨L, h0, hS, fun y t => hpL (y, t)⟩

/-- The end face of a loop lift, an `n`-loop of the fiber. -/
def loopEnd {n : ℕ} {b : B} (e : fiber p b) {ℓ : Ω^ (Fin 1) E e.1} {γ : Cube n → E}
    {L : C(Cube n × I, E)} (hL : IsLoopLift p ℓ γ L) : Ω^ (Fin n) (fiber p b) e :=
  ⟨toFiber b (L.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩) fun y => by
      show p (L (y, 1)) = b
      rw [hL.2.2, lp_one]; exact e.2,
    fun y hy => Subtype.ext ((hL.2.1 y hy 1).trans (lp_one ℓ))⟩

@[simp]
theorem loopEnd_apply {n : ℕ} {b : B} (e : fiber p b) {ℓ : Ω^ (Fin 1) E e.1} {γ : Cube n → E}
    {L : C(Cube n × I, E)} (hL : IsLoopLift p ℓ γ L) (y : Cube n) :
    (loopEnd e hL y).1 = L (y, 1) := rfl

/-- End faces of loop lifts along homotopic loops from homotopic starting cubes are homotopic. -/
theorem loopEnd_homotopic (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    {ℓ ℓ' : Ω^ (Fin 1) E e.1} (hℓ : GenLoop.Homotopic ℓ ℓ')
    {γ γ' : Ω^ (Fin n) (fiber p b) e} (hγ : GenLoop.Homotopic γ γ')
    {L L' : C(Cube n × I, E)} (hL : IsLoopLift p ℓ (fun y => (γ y).1) L)
    (hL' : IsLoopLift p ℓ' (fun y => (γ' y).1) L') :
    GenLoop.Homotopic (loopEnd e hL) (loopEnd e hL') := by
  obtain ⟨Hℓ⟩ := hℓ
  obtain ⟨Hγ⟩ := hγ
  let sq : C(I × I, E) := ⟨fun q => Hℓ (q.1, fun _ => q.2),
    Hℓ.continuous.comp (continuous_fst.prodMk (continuous_pi fun _ => continuous_snd))⟩
  have hsq0 : ∀ u, sq (u, 0) = e.1 := fun u => by
    show Hℓ (u, fun _ => 0) = e.1
    rw [Hℓ.eq_fst u ⟨0, Or.inl rfl⟩]; exact lp_zero ℓ
  have hsq1 : ∀ u, sq (u, 1) = e.1 := fun u => by
    show Hℓ (u, fun _ => 1) = e.1
    rw [Hℓ.eq_fst u ⟨0, Or.inr rfl⟩]; exact lp_one ℓ
  have hsql : ∀ v, sq (0, v) = lp ℓ v := fun v => Hℓ.apply_zero _
  have hsqr : ∀ v, sq (1, v) = lp ℓ' v := fun v => Hℓ.apply_one _
  obtain ⟨M, -, hM0, hM1, hMb, hpM⟩ := lift_square_sides hp
    ⟨fun q => (Hγ (q.2, q.1)).1, continuous_subtype_val.comp (Hγ.continuous.comp
      (continuous_snd.prodMk continuous_fst))⟩ L L' sq
    ⟨fun q => p (sq (q.1.2, q.2)), p.continuous.comp (sq.continuous.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
    (fun y hy u => by
      show (Hγ (u, y)).1 = sq (u, 0)
      rw [Hγ.eq_fst u hy, hsq0]; exact congrArg Subtype.val (GenLoop.boundary γ y hy))
    (fun y hy v => by rw [hsql]; exact hL.2.1 y hy v)
    (fun y hy v => by rw [hsqr]; exact hL'.2.1 y hy v)
    (fun y => by
      show L (y, 0) = (Hγ (0, y)).1
      rw [hL.1, Hγ.apply_zero]; rfl)
    (fun y => by
      show L' (y, 0) = (Hγ (1, y)).1
      rw [hL'.1, Hγ.apply_one]; rfl)
    (fun q => by
      show p (sq (q.2, 0)) = p (Hγ (q.2, q.1)).1
      rw [hsq0, e.2, (Hγ (q.2, q.1)).2])
    (fun y v => by
      show p (sq (0, v)) = p (L (y, v))
      rw [hsql, hL.2.2])
    (fun y v => by
      show p (sq (1, v)) = p (L' (y, v))
      rw [hsqr, hL'.2.2])
    (fun y hy u v => rfl)
  refine genLoop_homotopic_of_cyl _ _
    (toFiber b (M.comp ⟨fun q => (q, 1), continuous_id.prodMk continuous_const⟩) fun q => by
      show p (M (q, 1)) = b
      rw [hpM]; show p (sq (q.2, 1)) = b; rw [hsq1]; exact e.2)
    (fun y => Subtype.ext (hM0 y 1)) (fun y => Subtype.ext (hM1 y 1))
    (fun y hy t => Subtype.ext ((hMb y hy t 1).trans (hsq1 t)))

/-! ### The action of `π₁(E, e)` on `π_n(F, e)` -/

/-- The end face of the chosen loop lift. -/
def loopActLoop (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (ℓ : Ω^ (Fin 1) E e.1) (γ : Ω^ (Fin n) (fiber p b) e) : Ω^ (Fin n) (fiber p b) e :=
  loopEnd e (exists_isLoopLift hp e ℓ γ).choose_spec

/-- **The action of `π₁(E, e)` on `π_n(F, e)`**: lift the homotopy `(z, t) ↦ p(ℓ t)` of `n`-cubes,
starting at the `n`-loop and following the loop `ℓ` on the boundary, and take the end face. -/
def loopAct (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ) :
    HomotopyGroup (Fin 1) E e.1 → HomotopyGroup (Fin n) (fiber p b) e →
      HomotopyGroup (Fin n) (fiber p b) e :=
  Quotient.lift₂ (fun ℓ γ => (⟦loopActLoop hp e ℓ γ⟧ : HomotopyGroup (Fin n) (fiber p b) e))
    fun _ _ _ _ hℓ hγ => Quotient.sound (loopEnd_homotopic hp e hℓ hγ _ _)

/-- `loopAct` is computed by any loop lift. -/
theorem loopAct_mk (hp : IsSerreFibration p) {n : ℕ} {b : B} (e : fiber p b)
    (ℓ : Ω^ (Fin 1) E e.1) (γ : Ω^ (Fin n) (fiber p b) e) {L : C(Cube n × I, E)}
    (hL : IsLoopLift p ℓ (fun y => (γ y).1) L) :
    loopAct hp e n ⟦ℓ⟧ ⟦γ⟧ = ⟦loopEnd e hL⟧ :=
  Quotient.sound (loopEnd_homotopic hp e (GenLoop.Homotopic.refl ℓ) (GenLoop.Homotopic.refl γ) _ hL)

theorem loopAct_one (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (c : HomotopyGroup (Fin n) (fiber p b) e) : loopAct hp e n 1 c = c := by
  induction c using Quotient.inductionOn with
  | h γ =>
  have hL : IsLoopLift p (GenLoop.const : Ω^ (Fin 1) E e.1) (fun y => (γ y).1)
      ⟨fun q => (γ q.1).1, continuous_subtype_val.comp (γ.1.continuous.comp continuous_fst)⟩ :=
    ⟨fun y => rfl, fun y hy t => congrArg Subtype.val (GenLoop.boundary γ y hy),
      fun y t => (fiber_spec (γ y)).trans (fiber_spec e).symm⟩
  rw [HomotopyGroup.one_def, loopAct_mk hp e _ γ hL]
  exact congrArg _ (GenLoop.ext _ _ fun y => rfl)

end Lifting

/-! ### The ordinary action of `π₁(X, x)` on `π_n(X, x)` -/

section Ordinary

variable {X : Type u} [TopologicalSpace X]

/-- The fiber of `X → Unit` as a space over the point. -/
abbrev unitFib (X : Type u) [TopologicalSpace X] : C(X, Unit) := ContinuousMap.const X ()

/-- A point of `X` as a point of the fiber of `X → Unit`. -/
abbrev unitPt (x : X) : fiber (unitFib X) () := ⟨x, rfl⟩

/-- `X` into the fiber of `X → Unit`. -/
def toUnitFiber (X : Type u) [TopologicalSpace X] : C(X, fiber (unitFib X) ()) :=
  toFiber () (ContinuousMap.id X) fun _ => rfl

theorem unitPt_val (x : X) : fiberIncl (unitFib X) () (unitPt x) = x := rfl

theorem toUnitFiber_apply (x : X) : toUnitFiber X x = unitPt x := rfl

/-- **The ordinary action** of `π₁(X, x)` on `π_n(X, x)`: the loop action of the trivial fibration
`X → Unit`, i.e. extend an `n`-loop to a cube family whose boundary follows the loop, and take the
end face. -/
def ordAct (X : Type u) [TopologicalSpace X] (x : X) (n : ℕ) :
    HomotopyGroup (Fin 1) X x → HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) X x :=
  fun g c => StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl (unitFib X) ()) (unitPt_val x)
    (loopAct (isSerreFibration_toUnit X) (unitPt x) n g
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (toUnitFiber X) (toUnitFiber_apply x) c))

/-- The end face of a cube family. -/
def ordEnd {n : ℕ} {x : X} (ℓ : Ω^ (Fin 1) X x) (L : C(Cube n × I, X))
    (hs : ∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = lp ℓ t) : Ω^ (Fin n) X x :=
  ⟨L.comp ⟨fun y => (y, 1), continuous_id.prodMk continuous_const⟩,
    fun y hy => (hs y hy 1).trans (lp_one ℓ)⟩

@[simp]
theorem ordEnd_apply {n : ℕ} {x : X} (ℓ : Ω^ (Fin 1) X x) (L : C(Cube n × I, X))
    (hs : ∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = lp ℓ t) (y : Cube n) :
    ordEnd ℓ L hs y = L (y, 1) := rfl

/-- The ordinary action is computed by any cube family starting at the `n`-loop whose boundary
follows the loop. -/
theorem ordAct_mk {n : ℕ} {x : X} (ℓ : Ω^ (Fin 1) X x) (γ : Ω^ (Fin n) X x)
    (L : C(Cube n × I, X)) (h0 : ∀ y, L (y, 0) = γ y)
    (hs : ∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = lp ℓ t) :
    ordAct X x n ⟦ℓ⟧ ⟦γ⟧ = ⟦ordEnd ℓ L hs⟧ := by
  have hL : IsLoopLift (unitFib X) ℓ
      (fun y => ((StableAdams.CubicalRelativeHomotopy.GenLoop.map (toUnitFiber X) (toUnitFiber_apply x) γ) y).1) L :=
    ⟨h0, hs, fun _ _ => rfl⟩
  exact (congrArg (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl (unitFib X) ()) (unitPt_val x))
    (loopAct_mk (isSerreFibration_toUnit X) (unitPt x) ℓ
      (StableAdams.CubicalRelativeHomotopy.GenLoop.map (toUnitFiber X) (toUnitFiber_apply x) γ) hL)).trans
    (congrArg (fun q => (⟦q⟧ : HomotopyGroup (Fin n) X x)) (GenLoop.ext _ _ fun y => rfl))

theorem exists_ordLift {n : ℕ} {x : X} (ℓ : Ω^ (Fin 1) X x) (γ : Ω^ (Fin n) X x) :
    ∃ L : C(Cube n × I, X), (∀ y, L (y, 0) = γ y) ∧
      ∀ y ∈ cubeBoundary n, ∀ t, L (y, t) = lp ℓ t := by
  obtain ⟨L, h0, hS, -⟩ := ((isSerreFibration_toUnit X).hasRLPSet_diskCylinder n).lift_diskCylinder
    γ.1 (fun q => lp ℓ q.2) ((lp ℓ).continuous.comp continuous_snd).continuousOn
    (fun y hy => by
      show lp ℓ 0 = γ y
      rw [lp_zero, GenLoop.boundary γ y hy])
    (ContinuousMap.const _ ()) (fun _ => rfl) (fun _ _ _ => rfl)
  exact ⟨L, h0, hS⟩

/-- **Naturality of the ordinary action** in maps of spaces. -/
theorem ordAct_natural {Y : Type v} [TopologicalSpace Y] (f : C(X, Y)) (x : X) (n : ℕ)
    (g : HomotopyGroup (Fin 1) X x) (c : HomotopyGroup (Fin n) X x) :
    ordAct Y (f x) n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl g) (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl c) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map f rfl (ordAct X x n g c) := by
  induction g using Quotient.inductionOn with
  | h ℓ =>
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, h0, hs⟩ := exists_ordLift ℓ γ
  rw [ordAct_mk ℓ γ L h0 hs, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk,
    StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_mk,
    ordAct_mk (StableAdams.CubicalRelativeHomotopy.GenLoop.map f rfl ℓ) (StableAdams.CubicalRelativeHomotopy.GenLoop.map f rfl γ) (f.comp L)
      (fun y => congrArg f (h0 y)) (fun y hy t => congrArg f (hs y hy t))]
  exact congrArg _ (GenLoop.ext _ _ fun y => rfl)

/-! ### Degree one: the ordinary action is conjugation -/

/-- `1`-loops homotopic as paths are homotopic as generalized loops. -/
theorem genLoop_homotopic_of_path {x : X} (a₁ a₂ : Ω^ (Fin 1) X x)
    (h : Path.Homotopic (genLoopEquivOfUnique (Fin 1) a₁) (genLoopEquivOfUnique (Fin 1) a₂)) :
    GenLoop.Homotopic a₁ a₂ := by
  obtain ⟨H⟩ := h
  refine
    ⟨⟨⟨⟨fun tx ↦ H (tx.fst, tx.snd default), H.continuous.comp ?_⟩, fun y ↦ ?_, fun y ↦ ?_⟩, ?_⟩⟩
  · fun_prop
  · exact (H.apply_zero _).trans (congr_arg a₁ (eq_const_of_unique y).symm)
  · exact (H.apply_one _).trans (congr_arg a₂ (eq_const_of_unique y).symm)
  · rintro t y ⟨i, iH⟩
    cases Unique.eq_default i
    exact (H.eq_fst _ iH).trans (congr_arg a₁ (eq_const_of_unique y).symm)

theorem genLoopEquivOfUnique_symmAt {x : X} (ℓ : Ω^ (Fin 1) X x) :
    genLoopEquivOfUnique (Fin 1) (GenLoop.symmAt 0 ℓ) = (genLoopEquivOfUnique (Fin 1) ℓ).symm := by
  ext t
  show (GenLoop.symmAt 0 ℓ) (fun _ => t) = ℓ (fun _ => σ t)
  simp only [GenLoop.symmAt, GenLoop.coe_copy]
  exact congrArg ℓ (funext fun j => by simp [Subsingleton.elim j 0])

theorem path_trans_apply_congr {a b c a' b' c' : X} (f : Path a b) (g : Path b c)
    (f' : Path a' b') (g' : Path b' c') (hf : ∀ s, f s = f' s) (hg : ∀ s, g s = g' s) (s : I) :
    (f.trans g) s = (f'.trans g') s := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hf _
  · exact hg _

theorem path_apply_congr {a b : X} (ω : Path a b) {s s' : I} (h : (s : ℝ) = s') : ω s = ω s' :=
  congrArg ω (Subtype.ext h)

/-- The initial segment `s ↦ ω(s t)` of a loop. -/
def segPath {x : X} (ω : Path x x) (t : I) : Path x (ω t) where
  toFun s := ω ⟨(s : ℝ) * t, unitInterval.mul_mem s.2 t.2⟩
  continuous_toFun := ω.continuous.comp ((continuous_subtype_val.mul continuous_const).subtype_mk _)
  source' := (path_apply_congr ω (by simp)).trans ω.source
  target' := path_apply_congr ω (one_mul _)

theorem segPath_zero {x : X} (ω : Path x x) (s : I) : segPath ω 0 s = x :=
  (path_apply_congr ω (by simp)).trans ω.source

theorem segPath_one {x : X} (ω : Path x x) (s : I) : segPath ω 1 s = ω s :=
  path_apply_congr ω (mul_one _)

theorem continuous_segPath {x : X} (ω : Path x x) :
    Continuous fun q : I × I => segPath ω q.1 q.2 :=
  ω.continuous.comp (((continuous_subtype_val.comp continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _)

/-- The loops `ω|[0,t]⁻¹ ⋆ γ ⋆ ω|[0,t]` at `ω(t)`. -/
def conjFam {x : X} (ω γ : Path x x) (t : I) : Path (ω t) (ω t) :=
  (segPath ω t).symm.trans (γ.trans (segPath ω t))

theorem continuous_conjFam {x : X} (ω γ : Path x x) :
    Continuous fun q : I × I => conjFam ω γ q.1 q.2 :=
  Path.trans_continuous_family (fun t => (segPath ω t).symm)
    (Path.symm_continuous_family _ (continuous_segPath ω)) (fun t => γ.trans (segPath ω t))
    (Path.trans_continuous_family (fun _ : I => γ) (γ.continuous.comp continuous_snd) _
      (continuous_segPath ω))

/-- The square `(y, t) ↦ conjFam ω γ t y`: bottom `1 ⋆ γ ⋆ 1`, sides `ω`, top `ω⁻¹ ⋆ γ ⋆ ω`. -/
def conjCube {x : X} (ω γ : Path x x) : C(Cube 1 × I, X) :=
  (⟨↿(conjFam ω γ), continuous_conjFam ω γ⟩ : C(I × I, X)).comp
    ⟨fun q => (q.2, q.1 0),
      continuous_snd.prodMk ((continuous_apply (0 : Fin 1)).comp continuous_fst)⟩

theorem conjCube_apply {x : X} (ω γ : Path x x) (y : Cube 1) (t : I) :
    conjCube ω γ (y, t) = conjFam ω γ t (y 0) := rfl

/-- **In degree one the ordinary action is conjugation**: `g • h = g * h * g⁻¹`. -/
theorem ordAct_one_eq_conj (x : X) (g h : HomotopyGroup (Fin 1) X x) :
    ordAct X x 1 g h = g * h * g⁻¹ := by
  induction g using Quotient.inductionOn with
  | h ℓ =>
  induction h using Quotient.inductionOn with
  | h γ =>
  have hd : ∀ y : Cube 1, y default = y 0 := fun y => congrArg y (Subsingleton.elim _ _)
  let γ₀ : Ω^ (Fin 1) X x := (genLoopEquivOfUnique (Fin 1)).symm
    ((Path.refl x).symm.trans ((genLoopEquivOfUnique (Fin 1) γ).trans (Path.refl x)))
  let δ : Ω^ (Fin 1) X x := (genLoopEquivOfUnique (Fin 1)).symm
    ((genLoopEquivOfUnique (Fin 1) ℓ).symm.trans
      ((genLoopEquivOfUnique (Fin 1) γ).trans (genLoopEquivOfUnique (Fin 1) ℓ)))
  have hs : ∀ y ∈ cubeBoundary 1, ∀ t, conjCube (genLoopEquivOfUnique (Fin 1) ℓ)
      (genLoopEquivOfUnique (Fin 1) γ) (y, t) = lp ℓ t := by
    rintro y ⟨i, hi | hi⟩ t <;> rw [Subsingleton.elim i 0] at hi <;> rw [conjCube_apply, hi]
    · exact (conjFam _ _ t).source
    · exact (conjFam _ _ t).target
  have h0 : ∀ y, conjCube (genLoopEquivOfUnique (Fin 1) ℓ) (genLoopEquivOfUnique (Fin 1) γ)
      (y, 0) = γ₀ y := fun y => by
    rw [conjCube_apply]
    show _ = ((Path.refl x).symm.trans ((genLoopEquivOfUnique (Fin 1) γ).trans (Path.refl x)))
      (y default)
    rw [hd y]
    exact path_trans_apply_congr _ _ _ _ (fun s => by
        rw [Path.symm_apply, Path.symm_apply, Function.comp_apply, Function.comp_apply,
          segPath_zero]
        rfl)
      (fun s => path_trans_apply_congr _ _ _ _ (fun _ => rfl)
        (fun s => by rw [segPath_zero]; rfl) s) _
  have hγ₀ : (⟦γ₀⟧ : HomotopyGroup (Fin 1) X x) = ⟦γ⟧ := by
    refine Quotient.sound (genLoop_homotopic_of_path γ₀ γ ?_)
    rw [show genLoopEquivOfUnique (Fin 1) γ₀ = (Path.refl x).symm.trans
      ((genLoopEquivOfUnique (Fin 1) γ).trans (Path.refl x)) from Equiv.apply_symm_apply _ _]
    exact (Path.Homotopic.hcomp (Path.Homotopic.refl _) (Path.Homotopic.trans_refl _)).trans
      (Path.Homotopic.refl_trans _)
  have hconj : ∀ a c : HomotopyGroup (Fin 1) X x, a = ⟦ℓ⟧ → c = ⟦γ⟧ → a * c * a⁻¹ = ⟦δ⟧ := by
    rintro a c rfl rfl
    rw [HomotopyGroup.inv_spec (i := (0 : Fin 1))]
    have hm1 := (HomotopyGroup.mul_spec (i := (0 : Fin 1)) (p := ℓ) (q := γ) :
      ((· * ·) : _ → _ → HomotopyGroup (Fin 1) X x) ⟦ℓ⟧ ⟦γ⟧ = _)
    beta_reduce at hm1
    rw [hm1]
    have hm2 := (HomotopyGroup.mul_spec (i := (0 : Fin 1)) (p := GenLoop.transAt 0 γ ℓ)
      (q := GenLoop.symmAt 0 ℓ) :
      ((· * ·) : _ → _ → HomotopyGroup (Fin 1) X x) ⟦GenLoop.transAt 0 γ ℓ⟧
        ⟦GenLoop.symmAt 0 ℓ⟧ = _)
    beta_reduce at hm2
    rw [hm2]
    congr 1
    apply (genLoopEquivOfUnique (Fin 1)).injective
    rw [show genLoopEquivOfUnique (Fin 1) δ = (genLoopEquivOfUnique (Fin 1) ℓ).symm.trans
      ((genLoopEquivOfUnique (Fin 1) γ).trans (genLoopEquivOfUnique (Fin 1) ℓ))
      from Equiv.apply_symm_apply _ _]
    have h0d : (0 : Fin 1) = default := Subsingleton.elim _ _
    rw [h0d, HomotopyGroup.genLoopEquivOfUnique_transAt, HomotopyGroup.genLoopEquivOfUnique_transAt,
      ← h0d, genLoopEquivOfUnique_symmAt]
  rw [← hγ₀, ordAct_mk ℓ γ₀ _ h0 hs, hconj _ _ rfl hγ₀]
  refine congrArg _ (GenLoop.ext _ _ fun y => ?_)
  rw [ordEnd_apply, conjCube_apply]
  show _ = ((genLoopEquivOfUnique (Fin 1) ℓ).symm.trans
      ((genLoopEquivOfUnique (Fin 1) γ).trans (genLoopEquivOfUnique (Fin 1) ℓ))) (y default)
  rw [hd y]
  exact path_trans_apply_congr _ _ _ _ (fun s => by
      rw [Path.symm_apply, Path.symm_apply, Function.comp_apply, Function.comp_apply,
        segPath_one])
    (fun s => path_trans_apply_congr _ _ _ _ (fun _ => rfl) (fun s => segPath_one _ s) s) _

end Ordinary

/-! ### Restriction to `π₁` of the fiber, naturality, and consequences -/

section Restriction

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)}

/-- **The ordinary action of `π₁(F, e)` is the restriction** of the action of `π₁(E, e)` along the
inclusion `π₁(F, e) → π₁(E, e)`. -/
theorem loopAct_map_fiberIncl (hp : IsSerreFibration p) {b : B} (e : fiber p b) (n : ℕ)
    (g : HomotopyGroup (Fin 1) (fiber p b) e) (c : HomotopyGroup (Fin n) (fiber p b) e) :
    loopAct hp e n (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) g) c =
      ordAct (fiber p b) e n g c := by
  induction g using Quotient.inductionOn with
  | h ℓ =>
  induction c using Quotient.inductionOn with
  | h γ =>
  obtain ⟨L, h0, hs⟩ := exists_ordLift ℓ γ
  have hL : IsLoopLift p (StableAdams.CubicalRelativeHomotopy.GenLoop.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) ℓ)
      (fun y => (γ y).1)
      ((fiberIncl p b).comp L) :=
    ⟨fun y => congrArg Subtype.val (h0 y), fun y hy t => congrArg Subtype.val (hs y hy t),
      fun y t => (L (y, t)).2.trans (lp ℓ t).2.symm⟩
  rw [ordAct_mk ℓ γ L h0 hs]
  exact (loopAct_mk hp e _ γ hL).trans
    (congrArg (fun q => (⟦q⟧ : HomotopyGroup (Fin n) (fiber p b) e))
      (GenLoop.ext _ _ fun y => Subtype.ext rfl))

/-- If `π₁(E, e)` is trivial, `π₁(F, e)` acts trivially on `π_n(F, e)` for every `n`. -/
theorem ordAct_fiber_eq_self (hp : IsSerreFibration p) {b : B} (e : fiber p b)
    (hE : Subsingleton (HomotopyGroup (Fin 1) E e.1)) (n : ℕ)
    (g : HomotopyGroup (Fin 1) (fiber p b) e) (c : HomotopyGroup (Fin n) (fiber p b) e) :
    ordAct (fiber p b) e n g c = c := by
  rw [← loopAct_map_fiberIncl hp e n g c, @Subsingleton.elim _ hE (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) (rfl : fiberIncl p b e = e.1) g) 1,
    loopAct_one]

/-- If `π₁(E, e)` is trivial, `π₁(F, e)` is commutative. -/
theorem fiber_pi1_comm (hp : IsSerreFibration p) {b : B} (e : fiber p b)
    (hE : Subsingleton (HomotopyGroup (Fin 1) E e.1)) (g h : HomotopyGroup (Fin 1) (fiber p b) e) :
    g * h = h * g := by
  have h1 := ordAct_fiber_eq_self hp e hE 1 g h
  rw [ordAct_one_eq_conj] at h1
  exact mul_inv_eq_iff_eq_mul.mp h1

/-- If `π₁(B, b)` is trivial and `E` is path connected, the fiber is path connected. -/
theorem pathConnectedSpace_fiber (hp : IsSerreFibration p) {b : B} (e : fiber p b)
    [PathConnectedSpace E] (hB : Subsingleton (HomotopyGroup (Fin 1) B b)) :
    PathConnectedSpace (fiber p b) where
  nonempty := ⟨e⟩
  joined x x' := by
    obtain ⟨g, hg⟩ := (joined_iff_exists_liftAct hp e x x').1 (PathConnectedSpace.joined _ _)
    rw [Subsingleton.elim g 1, liftAct_one] at hg
    exact (pt0_eq_iff e x x').1 hg

end Restriction

end StableAdams.ArithmeticFractureSquare.Serre
