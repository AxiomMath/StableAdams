module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.LoopClass.Normalization
import Mathlib.Geometry.Convex.ConvexSpace.Defs

@[expose] public section

open scoped unitInterval Topology Topology.Homotopy
open Topology StableAdams.ArithmeticFractureSquare.Serre
set_option backward.isDefEq.respectTransparency false
universe u
noncomputable section
namespace StableAdams.MappingTorusLoopClass

def unitClock (s t : I) : I := clampI ((2 * (t : ℝ) - 1 + s) / (1 + s))

theorem unitClock_start (s : I) : unitClock s 0 = 0 := by
  apply Subtype.ext
  change max 0 (min 1 ((2 * (0 : I) - 1 + (s : ℝ)) / (1+s))) = 0
  have hs : (s : ℝ) ≤ 1 := s.2.2
  have hp : 0 ≤ 1 + (s : ℝ) := by have := s.2.1; linarith
  have hh : (2 * (0 : I) - 1 + (s : ℝ)) / (1+s) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by simp only [Set.Icc.coe_zero]; linarith) hp
  exact max_eq_left (min_le_right _ _ |>.trans hh)

theorem unitClock_end (s : I) : unitClock s 1 = 1 := by
  have hp : 1 + (s : ℝ) ≠ 0 := by have := s.2.1; linarith
  unfold unitClock
  have he : (2 * ((1 : I) : ℝ) - 1 + (s : ℝ)) / (1+s) = 1 := by
    simp only [Set.Icc.coe_one]
    convert div_self hp using 1
    ring
  rw [he, clampI_one]

theorem unitClock_one (t : I) : unitClock 1 t = t := by
  unfold unitClock
  have he : (2 * (t : ℝ) - 1 + ((1 : I) : ℝ)) / (1+(1 : I)) = t := by
    simp only [Set.Icc.coe_one]
    ring
  rw [he, clampI_coe]

theorem continuous_unitClock : Continuous (fun p : I × I => unitClock p.1 p.2) := by
  unfold unitClock
  apply continuous_projIcc.comp
  exact (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const).add
    (continuous_subtype_val.comp continuous_fst)).div
    (continuous_const.add (continuous_subtype_val.comp continuous_fst))
    (fun p => by have := p.1.2.1; change (1 : ℝ) + (p.1 : ℝ) ≠ 0; linarith)

variable {X : Type u} [TopologicalSpace X] {x : X}

def unitLoops (n : ℕ) (i : Fin n) (s : I) (a : Ω^ (Fin n) X x) : Ω^ (Fin n) X x :=
  ⟨⟨fun t => a (Function.update t i (unitClock s (t i))),
    a.1.continuous.comp (continuous_id.update i
      (continuous_unitClock.comp (f := fun t : Fin n → I => (s, t i))
        (continuous_const.prodMk (continuous_apply i))))⟩,
    fun t ht => by
      change a (Function.update t i (unitClock s (t i))) = x
      rcases boundary_cases ht i with h | h
      · rcases h with h | h
        · rw [h, unitClock_start]
          exact a.2 _ ⟨i, Or.inl (Function.update_self _ _ _)⟩
        · rw [h, unitClock_end]
          exact a.2 _ ⟨i, Or.inr (Function.update_self _ _ _)⟩
      · exact a.2 _ (h _)⟩

theorem unitLoops_zero (n : ℕ) (i : Fin n) (a : Ω^ (Fin n) X x) :
    unitLoops n i 0 a = transLeft i GenLoop.const a := by
  apply GenLoop.ext
  intro t
  rw [show transLeft i GenLoop.const a t = GenLoop.transAt i GenLoop.const a t from rfl,
    transAt_apply]
  change a (Function.update t i (unitClock 0 (t i))) = _
  by_cases h : (t i : ℝ) ≤ 1/2
  · rw [ite_eq_left h]
    have he : unitClock 0 (t i) = 0 := by
      apply Subtype.ext
      change max 0 (min 1 ((2 * (t i : ℝ) - 1 + (0 : I)) / (1+(0 : I)))) = 0
      simp only [Set.Icc.coe_zero, add_zero, div_one]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [he]
    exact a.2 _ ⟨i, Or.inl (Function.update_self _ _ _)⟩
  · rw [ite_eq_right h]
    congr 2
    unfold unitClock
    simp only [Set.Icc.coe_zero, add_zero, div_one]

theorem unitLoops_one (n : ℕ) (i : Fin n) (a : Ω^ (Fin n) X x) :
    unitLoops n i 1 a = a := by
  apply GenLoop.ext
  intro t
  change a (Function.update t i (unitClock 1 (t i))) = a t
  rw [unitClock_one, Function.update_eq_self]

def leftUnitHomotopy (n : ℕ) (i : Fin n) :
    (transLeft i (GenLoop.const : Ω^ (Fin n) X x)).Homotopy (ContinuousMap.id _) where
  toFun p := unitLoops n i p.1 p.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp
      ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
        (continuous_snd.update i (continuous_unitClock.comp
          (f := fun q : (I × Ω^ (Fin n) X x) × (Fin n → I) => (q.1.1, q.2 i))
          ((continuous_fst.comp continuous_fst).prodMk
            ((continuous_apply i).comp continuous_snd)))))
  map_zero_left := unitLoops_zero n i
  map_one_left := unitLoops_one n i

theorem normalizedClass_const (n : ℕ) [NeZero n] (i : Fin n)
    (a : HomotopyGroup (Fin 1) (Ω^ (Fin n) X x) GenLoop.const) :
    normalizedClass n i GenLoop.const a = a := by
  have he : inverseTranslate n i (GenLoop.const : Ω^ (Fin n) X x) = transLeft i GenLoop.const := by
    unfold inverseTranslate
    rw [symmAt_const]
  let H : (inverseTranslate n i (GenLoop.const : Ω^ (Fin n) X x)).Homotopy (ContinuousMap.id _) :=
    he ▸ leftUnitHomotopy n i
  rw [normalizedClass_with_path n i GenLoop.const (homotopyTrack H GenLoop.const)]
  exact (basepointChange_homotopy H GenLoop.const 1 a).trans
    (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map_id_apply a)

end StableAdams.MappingTorusLoopClass
