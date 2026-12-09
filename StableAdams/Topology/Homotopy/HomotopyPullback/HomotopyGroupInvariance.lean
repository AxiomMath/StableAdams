module

public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy invariance of the homotopy pullback

For a map of cospans `(a, b, c) : (r, l) → (r', l')` (strictly commuting squares), at strict
points:

* `hoPbMap_hoPoint`: the induced map sends the strict point `(c₀, y₀, const)` to the strict
  point `(c c₀, a y₀, const)`;
* **`bijective_hoPbMap`**: if `a, c` are bijective and `b` injective on `π_{m+1}`, and both
  cospans have surjective `π_{m+2} Y × π_{m+2} C → π_{m+2} B`, then the induced map of homotopy
  pullbacks is bijective on `π_{m+1}`.
-/

open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.PathModels StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

variable {Y B C Y' B' C' : Type*} [TopologicalSpace Y] [TopologicalSpace B] [TopologicalSpace C]
  [TopologicalSpace Y'] [TopologicalSpace B'] [TopologicalSpace C']
  {r : C(Y, B)} {l : C(C, B)} {r' : C(Y', B')} {l' : C(C', B')}
  (a : C(Y, Y')) (b : C(B, B')) (c : C(C, C')) (h1 : r'.comp a = b.comp r)
  (h2 : l'.comp c = b.comp l) {y₀ : Y} {c₀ : C} (h₀ : r y₀ = l c₀)

include h1 h2 h₀ in
/-- The base point equation at the image. -/
lemma hoBase' : r' (a y₀) = l' (c c₀) := by
  rw [← ContinuousMap.comp_apply, h1, ContinuousMap.comp_apply, h₀, ← ContinuousMap.comp_apply,
    ← h2, ContinuousMap.comp_apply]

lemma hoPbMap_hoPoint :
    hoPbMap a b c h1 h2 (hoPoint r l c₀ y₀ h₀) =
      hoPoint r' l' (c c₀) (a y₀) (hoBase' a b c h1 h2 h₀) :=
  Subtype.ext (Prod.ext rfl (mappingPath_ext rfl fun _ =>
    (DFunLike.congr_fun h1 y₀).symm))

lemma hoY_hoPbMap : (hoY r' l').comp (hoPbMap a b c h1 h2) = a.comp (hoY r l) := rfl

lemma hoFst_hoPbMap : (hoFst r' l').comp (hoPbMap a b c h1 h2) = c.comp (hoFst r l) := rfl

/-- **Homotopy invariance of the homotopy pullback** on `π_{m+1}`. -/
theorem bijective_hoPbMap (m : ℕ)
    (ha : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) a (rfl : a y₀ = a y₀)))
    (hc : Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) c (rfl : c c₀ = c c₀)))
    (hb : Function.Injective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) b
      ((DFunLike.congr_fun h2 c₀).symm : b (l c₀) = l' (c c₀))))
    (hs : ∀ w : HomotopyGroup (Fin (m + 2)) B (l c₀),
      ∃ (y : HomotopyGroup (Fin (m + 2)) Y y₀) (c : HomotopyGroup (Fin (m + 2)) C c₀),
        w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r h₀ y * StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l rfl c)
    (hs' : ∀ w : HomotopyGroup (Fin (m + 2)) B' (l' (c c₀)),
      ∃ (y : HomotopyGroup (Fin (m + 2)) Y' (a y₀)) (c' : HomotopyGroup (Fin (m + 2)) C' (c c₀)),
        w = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom r' (hoBase' a b c h1 h2 h₀) y *
          StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom l' rfl c') :
    Function.Bijective (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (N := Fin (m + 1)) (hoPbMap a b c h1 h2)
      (hoPbMap_hoPoint a b c h1 h2 h₀)) := by
  set h₀' := hoBase' a b c h1 h2 h₀
  set F := hoPbMap a b c h1 h2
  set M := StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) F (hoPbMap_hoPoint a b c h1 h2 h₀)
  -- the projections commute with `F`
  have pY : ∀ z, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r' l') rfl (M z) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r l) rfl z) := fun z =>
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (hoY_hoPbMap a b c h1 h2) _ _ _).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)
  have pC : ∀ z, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r' l') rfl (M z) =
      StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r l) rfl z) := fun z =>
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
      ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr (hoFst_hoPbMap a b c h1 h2) _ _ _).trans
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)
  have hMinj : Function.Injective M := by
    refine (injective_iff_map_eq_one M).2 fun z hz => ?_
    refine ho_injective r l h₀ m hs z ?_ ?_
    · apply ha.1
      exact (pY z).symm.trans ((congrArg _ hz).trans
        ((map_one (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) (hoY r' l') rfl)).trans
          (map_one (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) a rfl)).symm))
    · apply hc.1
      exact (pC z).symm.trans ((congrArg _ hz).trans
        ((map_one (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) (hoFst r' l') rfl)).trans
          (map_one (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (m + 1)) c rfl)).symm))
  refine ⟨hMinj, fun z' => ?_⟩
  obtain ⟨y, hy⟩ := ha.2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r' l') rfl z')
  obtain ⟨cc, hcc⟩ := hc.2 (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r' l') rfl z')
  have hbr : (b.comp r) y₀ = l' (c c₀) := by
    show b (r y₀) = l' (c c₀)
    rw [h₀]
    exact (DFunLike.congr_fun h2 c₀).symm
  have hrl : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ y = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl cc := by
    apply hb
    have s1 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map b (DFunLike.congr_fun h2 c₀).symm
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r h₀ y) = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map r' h₀'
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map a rfl y) :=
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
        ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h1.symm hbr h₀' y).trans
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)
    have s2 : StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map b (DFunLike.congr_fun h2 c₀).symm
        (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l rfl cc) = StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map l' rfl
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map c rfl cc) :=
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).trans
        ((StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_congr h2.symm _ rfl cc).trans
          (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_comp_apply _ _ _ _ _).symm)
    rw [s1, s2, hy, hcc]
    exact ho_square r' l' h₀' (m + 1) z'
  obtain ⟨z, hz1, hz2⟩ := ho_pullback r l h₀ m y cc hrl
  refine ⟨z, ?_⟩
  have hw := ho_injective r' l' h₀' m hs' (M z * z'⁻¹) (by
      rw [map_mul, map_inv, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply]
      change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoY r' l') rfl (M z) * _ = 1
      rw [pY, hz1]
      exact (congrArg (fun g : HomotopyGroup (Fin (m + 1)) Y' (a y₀) => g * _) hy).trans
        (mul_inv_cancel _)) (by
      rw [map_mul, map_inv, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply, StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom_apply]
      change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (hoFst r' l') rfl (M z) * _ = 1
      rw [pC, hz2]
      exact (congrArg (fun g : HomotopyGroup (Fin (m + 1)) C' (c c₀) => g * _) hcc).trans
        (mul_inv_cancel _))
  exact mul_inv_eq_one.1 hw

end StableAdams.ArithmeticFractureSquare.ModP
