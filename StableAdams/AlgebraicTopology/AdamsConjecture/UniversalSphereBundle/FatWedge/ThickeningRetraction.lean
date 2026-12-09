module

public import StableAdams.Topology.Compactification.OnePoint.PuncturedDeformationRetract
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.PieceFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FatWedge.CollapseFiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Open thickenings of the fat-wedge pieces deform onto the pieces

For a block `A` of the actual rigid bundle and `T : Finset (Fin n)`:

* on each sphere factor `𝕊^i` (`SphT i`), `sphOut` is the outward radial homotopy (`outward` on
  `(ℂ^i)⁺`, constant on `𝕊^0 = *`); `sphNZ i y` is the open condition `y ≠ 0` (vacuous for `i = 0`);
* `thick T = {x | x_t ≠ 0 for t ∈ T}` is an open neighbourhood (`isOpen_thick`) of the piece
  `F_T = {x | x_t = ∞ for t ∈ T}` (`pieceT_subset_thick`);
* **`fibOut T`**: the coordinatewise outward homotopy on the coordinates in `T`, a homotopy of `∏_t V_t`
  that is continuous on `I × thick T` (**`continuousAt_fibOut`**), is the identity at
  time `0` (`fibOut_zero`), lands in `F_T` at time `1` (`fibOut_one_mem`), fixes `F_T` pointwise
  (`fibOut_of_mem`), and preserves every thickening `thick T'` (`fibOut_mem_thick`);
* `thickOut`: the restricted homotopy `I × thick T → thick T` as a continuous map.

So `F_T ⊆ thick T` is a strong deformation retract. All zero-rank factors and the empty index set
are included (for `T = ∅` the homotopy is constant in time).
-/

open Topology Filter OnePoint StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-- The outward radial homotopy on the sphere factor `𝕊^i`. -/
def sphOut : ∀ i, unitInterval × SphT i → SphT i := fun i =>
  match i with
  | 0 => fun _ => PUnit.unit
  | k + 1 => fun p => outward (E := Fin (k + 1) → ℂ) p

/-- The open condition `y ≠ 0` on `𝕊^i` (vacuous on `𝕊^0`). -/
def sphNZ : ∀ i, SphT i → Prop := fun i =>
  match i with
  | 0 => fun _ => True
  | k + 1 => fun y => y ≠ (((0 : Fin (k + 1) → ℂ)) : OnePoint (Fin (k + 1) → ℂ))

theorem sphOut_zero (i : ℕ) (y : SphT i) : sphOut i ((0 : unitInterval), y) = y := by
  cases i with
  | zero => rfl
  | succ k => exact outward_zero (E := Fin (k + 1) → ℂ) y

theorem sphOut_one (i : ℕ) (y : SphT i) : sphOut i ((1 : unitInterval), y) = sphBase i := by
  cases i with
  | zero => rfl
  | succ k => exact outward_one (E := Fin (k + 1) → ℂ) y

theorem sphOut_base (i : ℕ) (s : unitInterval) : sphOut i (s, sphBase i) = sphBase i := by
  cases i with
  | zero => rfl
  | succ k => exact outward_infty (E := Fin (k + 1) → ℂ) s

theorem sphNZ_base (i : ℕ) : sphNZ i (sphBase i) := by
  cases i with
  | zero => trivial
  | succ k => exact infty_ne_coe _

theorem sphNZ_sphOut (i : ℕ) (s : unitInterval) {y : SphT i} (hy : sphNZ i y) : sphNZ i (sphOut i (s, y)) := by
  cases i with
  | zero => trivial
  | succ k => exact outward_ne_zero (E := Fin (k + 1) → ℂ) hy

theorem isOpen_sphNZ (i : ℕ) : IsOpen (Set.ofPred (sphNZ i)) := by
  cases i with
  | zero => exact isOpen_univ
  | succ k => exact isOpen_ne

theorem continuousAt_sphOut (i : ℕ) {s : unitInterval} {y : SphT i} (hy : sphNZ i y) :
    ContinuousAt (sphOut i) (s, y) := by
  cases i with
  | zero => exact continuousAt_const
  | succ k => exact continuousAt_outward (E := Fin (k + 1) → ℂ) hy

variable {n : ℕ} (I : Fin n → ℕ) (A T : Finset (Fin n))

/-- The open thickening `{x | x_t ≠ 0 for t ∈ T}`. -/
def thick : Set (FibX n I A) := Set.ofPred fun x => ∀ t ∈ T, sphNZ (I t) (x t).1

theorem isOpen_thick : IsOpen (thick I A T) := by
  have h : thick I A T = ⋂ t ∈ T, (fun x : FibX n I A => (x t).1) ⁻¹' Set.ofPred (sphNZ (I t)) := by
    ext x
    simp only [thick, Set.mem_iInter, Set.mem_preimage]
    rfl
  rw [h]
  exact isOpen_biInter_finset fun t _ =>
    (isOpen_sphNZ (I t)).preimage (continuous_subtype_val.comp (continuous_apply t))

theorem pieceT_subset_thick : PieceT I A T ⊆ thick I A T := fun x hx t ht => by
  have h : (x t).1 = sphBase (I t) := hx t ht
  change sphNZ (I t) (x t).1
  rw [h]
  exact sphNZ_base _

/-- The coordinate value of the homotopy. -/
def fibOutVal (p : unitInterval × FibX n I A) (t : Fin n) : SphT (I t) :=
  if t ∈ T then sphOut (I t) (p.1, (p.2 t).1) else (p.2 t).1

theorem fibOutVal_mem (p : unitInterval × FibX n I A) (t : Fin n) :
    fibOutVal I A T p t ∈ sphSet (I t) (decide (t ∈ A)) := by
  refine mem_sphSet_of ?_
  by_cases hA : t ∈ A
  · exact Or.inl (decide_eq_true hA)
  · refine Or.inr ?_
    have hb := val_eq_base_of_not_mem I hA (p.2 t)
    unfold fibOutVal
    split_ifs
    · rw [hb, sphOut_base]
    · exact hb

/-- **The coordinatewise outward homotopy on the coordinates in `T`.** -/
def fibOut (p : unitInterval × FibX n I A) : FibX n I A := fun t => ⟨fibOutVal I A T p t, fibOutVal_mem I A T p t⟩

theorem fibOut_val (p : unitInterval × FibX n I A) (t : Fin n) :
    (fibOut I A T p t).1 = if t ∈ T then sphOut (I t) (p.1, (p.2 t).1) else (p.2 t).1 := rfl

theorem fibOut_zero (x : FibX n I A) : fibOut I A T ((0 : unitInterval), x) = x := by
  funext t
  apply Subtype.ext
  rw [fibOut_val]
  split_ifs
  · exact sphOut_zero _ _
  · rfl

theorem fibOut_one_mem (x : FibX n I A) : fibOut I A T ((1 : unitInterval), x) ∈ PieceT I A T := fun t ht => by
  rw [fibOut_val]
  simp only [ht, ↓reduceIte]
  exact sphOut_one _ _

theorem fibOut_of_mem {x : FibX n I A} (hx : x ∈ PieceT I A T) (s : unitInterval) :
    fibOut I A T (s, x) = x := by
  funext t
  apply Subtype.ext
  rw [fibOut_val]
  split_ifs with ht
  · have h : (x t).1 = sphBase (I t) := hx t ht
    change sphOut (I t) (s, (x t).1) = (x t).1
    rw [h, sphOut_base]
  · rfl

theorem fibOut_mem_thick (T' : Finset (Fin n)) {x : FibX n I A} (hx : x ∈ thick I A T') (s : unitInterval) :
    fibOut I A T (s, x) ∈ thick I A T' := fun t ht => by
  rw [fibOut_val]
  split_ifs
  · exact sphNZ_sphOut _ _ (hx t ht)
  · exact hx t ht

/-- **The homotopy is continuous on `I × thick T`.** -/
theorem continuousAt_fibOut {s : unitInterval} {x : FibX n I A} (hx : x ∈ thick I A T) :
    ContinuousAt (fibOut I A T) (s, x) := by
  refine continuousAt_pi.2 fun t => ?_
  refine (Topology.IsInducing.subtypeVal (t := sphSet (I t) (decide (t ∈ A)))).continuousAt_iff.2 ?_
  by_cases ht : t ∈ T
  · have he : (Subtype.val ∘ fun p : unitInterval × FibX n I A => fibOut I A T p t) =
        sphOut (I t) ∘ fun p : unitInterval × FibX n I A => (p.1, (p.2 t).1) := by
      funext p
      change (fibOut I A T p t).1 = _
      rw [fibOut_val]
      simp only [ht, ↓reduceIte]
      rfl
    rw [he]
    exact ContinuousAt.comp (f := fun p : unitInterval × FibX n I A => (p.1, (p.2 t).1))
      (continuousAt_sphOut (I t) (hx t ht))
      (continuous_fst.prodMk (continuous_subtype_val.comp ((continuous_apply t).comp continuous_snd))).continuousAt
  · have he : (Subtype.val ∘ fun p : unitInterval × FibX n I A => fibOut I A T p t) =
        fun p : unitInterval × FibX n I A => (p.2 t).1 := by
      funext p
      change (fibOut I A T p t).1 = _
      rw [fibOut_val]
      simp only [ht, ↓reduceIte]
    rw [he]
    exact (continuous_subtype_val.comp ((continuous_apply t).comp continuous_snd)).continuousAt

/-- The restricted homotopy `I × thick T → thick T` as a continuous map. -/
def thickOut : C(unitInterval × thick I A T, thick I A T) where
  toFun p := ⟨fibOut I A T (p.1, p.2.1), fibOut_mem_thick I A T T p.2.2 p.1⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_iff_continuousAt.2 fun p => ?_
    exact (continuousAt_fibOut I A T (s := p.1) p.2.2).comp
      (f := fun q : unitInterval × thick I A T => (q.1, q.2.1))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
