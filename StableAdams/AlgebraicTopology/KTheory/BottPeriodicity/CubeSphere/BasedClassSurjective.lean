module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.FreeClassOrbit
import StableAdams.AlgebraicTopology.KTheory.Telescope.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every telescope class on the cube sphere of the right virtual rank is based

* `loopOf f`: a map `CSph (n+1) → Y` as a generalized loop at its boundary value; `descendLoop_loopOf`;
* **`cubeCls_mk_eq_transport`**: transporting along any path from `f(∗)` to `y` (`collarHomotopyAlong`)
  gives a based class with the same free class;
* **`cubeToTCls_surjective`**: every `c : TCls (CSph (n+1))` with `tvrank c = vrank b` is `cubeToTCls (n+1) b a`
  (paths inside a virtual-rank component: `joined_of_vrank_eq`);
* **`cubeToTClsEquiv`**: with trivial `π₁`-action, `cubeToTCls (n+1) b` is a bijection onto the
  classes of virtual rank `vrank b` (`rankCls`).
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom TauCeti
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

variable {Y : Type} [TopologicalSpace Y]

/-- A map on the cube sphere as a generalized loop at its boundary value. -/
def loopOf {n : ℕ} (f : C(CSph (n + 1), Y)) : Ω^ (Fin (n + 1)) Y (f (bdPt n)) :=
  ⟨f.comp (qS (n + 1)), fun z hz => by
    change f (qS (n + 1) z) = f (bdPt n)
    rw [qS_boundary hz]⟩

theorem descendLoop_loopOf {n : ℕ} (f : C(CSph (n + 1), Y)) : descendLoop (loopOf f) = f :=
  ContinuousMap.ext fun z => by induction z using Quotient.inductionOn with | h a => rfl

/-- A homotopy along a path (not necessarily a loop) descends to a free homotopy. -/
def freeOfAlongPath {n : ℕ} {x y : Y} {γ : Path x y} {p : Ω^ (Fin (n + 1)) Y x} {q : Ω^ (Fin (n + 1)) Y y}
    (H : GenLoop.HomotopyAlong γ p q) : (descendLoop p).Homotopy (descendLoop q) where
  toFun z := Quotient.lift (fun a => H.toHomotopy (z.1, a)) (fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · change H.toHomotopy (z.1, a) = H.toHomotopy (z.1, b)
        rw [H.map_boundary z.1 a ha, H.map_boundary z.1 b hb]) z.2
  continuous_toFun := (isQuotientMap_qS (n + 1)).continuous_lift_prod_right (f := qS (n + 1)) (by
    exact H.toHomotopy.continuous)
  map_zero_left z := by
    induction z using Quotient.inductionOn with | h a => exact H.toHomotopy.apply_zero a
  map_one_left z := by
    induction z using Quotient.inductionOn with | h a => exact H.toHomotopy.apply_one a

/-- **Transport to the basepoint does not change the free class.** -/
theorem cubeCls_mk_eq_transport {n : ℕ} (f : C(CSph (n + 1), Y)) {y : Y} (γ : Path (f (bdPt n)) y) :
    cubeCls (n + 1) (⟦GenLoop.transport γ (loopOf f)⟧ : HomotopyGroup (Fin (n + 1)) Y y) =
      Quotient.mk _ f := by
  change Quotient.mk _ (descendLoop (GenLoop.transport γ (loopOf f))) = Quotient.mk _ f
  refine Quotient.sound ?_
  have H := freeOfAlongPath (GenLoop.collarHomotopyAlong γ (loopOf f))
  rw [descendLoop_loopOf] at H
  exact ⟨H.symm⟩

/-- **Every class of virtual rank `vrank b` is in the image.** -/
theorem cubeToTCls_surjective (n : ℕ) (b : Tel) (c : TCls (CSph (n + 1)))
    (hc : tvrank c = fun _ => vrank b) : ∃ a, cubeToTCls (n + 1) b a = c := by
  induction c using Quotient.inductionOn with | h f => ?_
  have hv : vrank (f (bdPt n)) = vrank b := congrFun hc (bdPt n)
  let γ : Path (f (bdPt n)) b := (joined_of_vrank_eq hv).somePath
  exact ⟨⟦GenLoop.transport γ (loopOf f)⟧, cubeCls_mk_eq_transport f γ⟩

/-- The telescope classes of fixed virtual rank. -/
def rankCls (n : ℕ) (b : Tel) : Type := {c : TCls (CSph (n + 1)) // tvrank c = fun _ => vrank b}

/-- **With trivial `π₁`-action, `π_{n+1}(T, b)` is the set of telescope classes of rank `vrank b` on the cube
sphere.** -/
def cubeToTClsEquiv (n : ℕ) (b : Tel)
    (htriv : ∀ (g : FundamentalGroup Tel b) (a : HomotopyGroup (Fin (n + 1)) Tel b), g • a = a) :
    HomotopyGroup (Fin (n + 1)) Tel b ≃ rankCls n b :=
  Equiv.ofBijective (fun a => ⟨cubeToTCls (n + 1) b a, tvrank_cubeToTCls n b a⟩)
    ⟨fun a a' h => cubeToTCls_injective_of_trivial n b htriv (congrArg Subtype.val h),
      fun c => by
        obtain ⟨a, ha⟩ := cubeToTCls_surjective n b c.1 c.2
        exact ⟨a, Subtype.ext ha⟩⟩

theorem cubeToTClsEquiv_apply (n : ℕ) (b : Tel)
    (htriv : ∀ (g : FundamentalGroup Tel b) (a : HomotopyGroup (Fin (n + 1)) Tel b), g • a = a)
    (a : HomotopyGroup (Fin (n + 1)) Tel b) : (cubeToTClsEquiv n b htriv a).1 = cubeToTCls (n + 1) b a := rfl

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
