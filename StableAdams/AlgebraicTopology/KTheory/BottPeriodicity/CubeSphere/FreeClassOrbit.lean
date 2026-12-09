module

public import StableAdams.AlgebraicTopology.KTheory.BottPeriodicity.CubeSphere.Basic
public import TauCeti.Topology.Homotopy.HomotopyGroup.FundamentalGroupAction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Free classes on the cube sphere are exactly the `π₁`-orbits of based classes

* `bdPt`: the collapsed boundary point of `CSph (n+1)`;
* `alongOfFree`: a free homotopy of descended loops is a homotopy along the loop traced by the boundary point;
  `freeOfAlong`: conversely a homotopy along a loop descends to a free homotopy;
* **`cubeCls_eq_iff_orbit`**: `cubeCls (n+1) a = cubeCls (n+1) b ↔ b ∈ π₁(Y, y) · a` (with
  `homotopyGroup_mem_orbit_iff_exists_homotopyAlong`);
* **`cubeCls_injective_of_trivial`**: if `π₁(Y, y)` acts trivially on `π_{n+1}(Y, y)`, `cubeCls` is injective; in
  particular for `cubeToTCls` on the telescope.
-/

noncomputable section

open CategoryTheory Topology StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.KGeom TauCeti
open scoped unitInterval Topology.Homotopy

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable

variable {Y : Type} [TopologicalSpace Y] {y : Y}

/-- The corner of the cube. -/
def corner (n : ℕ) : I^(Fin (n + 1)) := fun _ => 0

theorem corner_mem (n : ℕ) : corner n ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩

/-- The collapsed boundary point. -/
def bdPt (n : ℕ) : CSph (n + 1) := qS (n + 1) (corner n)

theorem qS_boundary {n : ℕ} {z : I^(Fin (n + 1))} (hz : z ∈ Cube.boundary (Fin (n + 1))) :
    qS (n + 1) z = bdPt n :=
  Quotient.sound (Or.inr ⟨hz, corner_mem n⟩)

/-- **A free homotopy of descended loops is a homotopy along the boundary loop.** -/
def alongOfFree {n : ℕ} {p q : Ω^ (Fin (n + 1)) Y y} (F : (descendLoop p).Homotopy (descendLoop q)) :
    Σ γ : Path y y, GenLoop.HomotopyAlong γ p q :=
  ⟨⟨⟨fun t => F (t, bdPt n), by fun_prop⟩,
      (F.apply_zero _).trans (GenLoop.boundary p _ (corner_mem n)),
      (F.apply_one _).trans (GenLoop.boundary q _ (corner_mem n))⟩,
    { toHomotopy :=
        { toFun := fun tz => F (tz.1, qS (n + 1) tz.2)
          continuous_toFun := F.continuous.comp (continuous_fst.prodMk ((qS (n + 1)).continuous.comp continuous_snd))
          map_zero_left := fun z => F.apply_zero _
          map_one_left := fun z => F.apply_one _ }
      map_boundary := fun t z hz => by
        change F (t, qS (n + 1) z) = F (t, bdPt n)
        rw [qS_boundary hz] }⟩

/-- **A homotopy along a loop descends to a free homotopy.** -/
def freeOfAlong {n : ℕ} {γ : Path y y} {p q : Ω^ (Fin (n + 1)) Y y} (H : GenLoop.HomotopyAlong γ p q) :
    (descendLoop p).Homotopy (descendLoop q) where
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

/-- **Free classes on the cube sphere are the `π₁`-orbits.** -/
theorem cubeCls_eq_iff_orbit (n : ℕ) (a b : HomotopyGroup (Fin (n + 1)) Y y) :
    cubeCls (n + 1) a = cubeCls (n + 1) b ↔ b ∈ MulAction.orbit (FundamentalGroup Y y) a := by
  induction a using Quotient.inductionOn with | h p => ?_
  induction b using Quotient.inductionOn with | h q => ?_
  rw [homotopyGroup_mem_orbit_iff_exists_homotopyAlong rfl rfl]
  constructor
  · intro h
    obtain ⟨F⟩ := Quotient.exact h
    obtain ⟨γ, H⟩ := alongOfFree F
    exact ⟨γ, ⟨H⟩⟩
  · rintro ⟨γ, ⟨H⟩⟩
    exact Quotient.sound ⟨freeOfAlong H⟩

/-- **With trivial `π₁`-action, based classes inject into free classes on the cube sphere.** -/
theorem cubeCls_injective_of_trivial (n : ℕ)
    (htriv : ∀ (g : FundamentalGroup Y y) (a : HomotopyGroup (Fin (n + 1)) Y y), g • a = a) :
    Function.Injective (cubeCls (Y := Y) (y := y) (n + 1)) := by
  intro a b h
  obtain ⟨g, hg⟩ := (cubeCls_eq_iff_orbit n a b).1 h
  rw [← hg]
  exact (htriv g a).symm

/-- The telescope case. -/
theorem cubeToTCls_injective_of_trivial (n : ℕ) (b : Tel)
    (htriv : ∀ (g : FundamentalGroup Tel b) (a : HomotopyGroup (Fin (n + 1)) Tel b), g • a = a) :
    Function.Injective (cubeToTCls (n + 1) b) :=
  cubeCls_injective_of_trivial n htriv

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.Stable
