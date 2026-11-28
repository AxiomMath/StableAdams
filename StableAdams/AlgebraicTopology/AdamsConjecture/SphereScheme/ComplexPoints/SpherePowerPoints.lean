module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.ComplexPoints.SmashPowerPoints
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Analytic points of the positive sphere powers `E^{m+1}`, `S^{m+1}` and of `z^{m+1}`

The complements of the analytic `D^n_s` and `S_s` have coordinates
`ℂ^n ⊔ (SurjLab s × (ℂ^n ∖ 0))` and `* ⊔ (SurjLab s × (ℂ ∖ 0))`; their operators restrict labels,
send constant-one labels to the end (by the actual inclusion for `D^n`) and constant-zero labels to
the basepoint (`dComplOp`, `sComplOp`). The positive graded powers `gradedE (m+1)`, `gradedS (m+1)`
(the existing `smashPow m`, `m + 1` factors, new factor last) have analytic points
`* ⊔ (Fin (m+1) → complement)`, with operators collapsing a tuple as soon as one coordinate is
collapsed and acting coordinatewise otherwise; `zigzagZ (m+1) = zPow m` acts coordinatewise by the
complement collapse `zCompl` (affine end to the terminal end, mixed labels unchanged).

Grade zero (`gradedE 0 = gradedS 0 = B`) is the separately prescribed point and is not covered by
these positive coordinates.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial Topology

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

variable (n : ℕ)

/-! ### Complement coordinates of `D^n` and `S` -/

/-- Complement coordinates of `D^n_s`. -/
abbrev DCompl (s : SimplexCategory) : Type := (Fin n → ℂ) ⊕ (SurjLab s × ({0}ᶜ : Set (Fin n → ℂ)))

/-- Complement coordinates of `S_s`. -/
abbrev SCompl (s : SimplexCategory) : Type := Unit ⊕ (SurjLab s × ({0}ᶜ : Set (Fin 1 → ℂ)))

/-- The analytic complement points of `D^n_s` in coordinates. -/
def DComplCoordHomeo (s : SimplexCategory) : Pt ((sphereSplitD SpecC n).p s) ≃ₜ DCompl n s :=
  (coneComplHomeo (punctStr n) (affStr n) s).symm.trans
    (Homeomorph.sumCongr (affHomeo n) (Homeomorph.prodCongr (Homeomorph.refl _) (punctHomeo n)))

/-- The analytic complement points of `S_s` in coordinates. -/
def SComplCoordHomeo (s : SimplexCategory) : Pt ((sphereSplitS SpecC).p s) ≃ₜ SCompl s :=
  (coneComplHomeo (punctStr 1) (𝟙 SpecC) s).symm.trans
    (Homeomorph.sumCongr unitPt.symm (Homeomorph.prodCongr (Homeomorph.refl _) (punctHomeo 1)))

lemma DPtHomeo_eq (s : SimplexCategory) (w : (Dover SpecC n).ptSimp.obj (op s)) :
    DPtHomeo n s w = Sum.map id (DComplCoordHomeo n s) ((splitPtHomeomorph _).symm w) := by
  obtain ⟨q, rfl⟩ := (splitPtHomeomorph ((sphereSplitD SpecC n).p s)).surjective w
  rw [Homeomorph.symm_apply_apply]
  have : splitPtHomeomorph ((sphereSplitD SpecC n).p s) q = coneCoordHomeo (punctStr n) (affStr n) s
      (Sum.map id (coneComplHomeo (punctStr n) (affStr n) s).symm q) := by
    rw [coneCoordHomeo_eq]
    rcases q with ⟨⟩ | q
    · rfl
    · exact congrArg (splitPtHomeomorph _) (congrArg Sum.inr ((coneComplHomeo _ _ s).apply_symm_apply q).symm)
  rw [this]
  show (Homeomorph.sumCongr _ _) ((coneCoordHomeo _ _ s).symm (coneCoordHomeo _ _ s _)) = _
  rw [Homeomorph.symm_apply_apply]
  rcases q with ⟨⟩ | q <;> rfl

lemma SPtHomeo_eq (s : SimplexCategory) (w : (sphereSplitS SpecC).toOver.ptSimp.obj (op s)) :
    SPtHomeo s w = Sum.map id (SComplCoordHomeo s) ((splitPtHomeomorph _).symm w) := by
  obtain ⟨q, rfl⟩ := (splitPtHomeomorph ((sphereSplitS SpecC).p s)).surjective w
  rw [Homeomorph.symm_apply_apply]
  have : splitPtHomeomorph ((sphereSplitS SpecC).p s) q = coneCoordHomeo (punctStr 1) (𝟙 SpecC) s
      (Sum.map id (coneComplHomeo (punctStr 1) (𝟙 SpecC) s).symm q) := by
    rw [coneCoordHomeo_eq]
    rcases q with ⟨⟩ | q
    · rfl
    · exact congrArg (splitPtHomeomorph _) (congrArg Sum.inr ((coneComplHomeo _ _ s).apply_symm_apply q).symm)
  rw [this]
  show (Homeomorph.sumCongr _ _) ((coneCoordHomeo _ _ s).symm (coneCoordHomeo _ _ s _)) = _
  rw [Homeomorph.symm_apply_apply]
  rcases q with ⟨⟩ | q <;> rfl

variable {n}

/-- The complement operator of `D^n` in coordinates. -/
def dComplOp {r s : SimplexCategory} (θ : r ⟶ s) (c : DCompl n s) : Unit ⊕ DCompl n r :=
  match c with
  | Sum.inl a => Sum.inr (Sum.inl a)
  | Sum.inr (l, v) =>
    if h : Function.Surjective (θ ≫ l.1) then Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v))
    else if (θ ≫ l.1) 0 = 1 then Sum.inr (Sum.inl (v : Fin n → ℂ)) else Sum.inl ()

/-- The complement operator of `S` in coordinates. -/
def sComplOp {r s : SimplexCategory} (θ : r ⟶ s) (c : SCompl s) : Unit ⊕ SCompl r :=
  match c with
  | Sum.inl _ => Sum.inr (Sum.inl ())
  | Sum.inr (l, v) =>
    if h : Function.Surjective (θ ≫ l.1) then Sum.inr (Sum.inr (⟨θ ≫ l.1, h⟩, v))
    else if (θ ≫ l.1) 0 = 1 then Sum.inr (Sum.inl ()) else Sum.inl ()

variable {r s : SimplexCategory} (θ : r ⟶ s)

lemma DPtHomeo_symm_inr (c : DCompl n s) :
    (DPtHomeo n s).symm (Sum.inr c) = splitPtHomeomorph _ (Sum.inr ((DComplCoordHomeo n s).symm c)) := rfl

lemma SPtHomeo_symm_inr (c : SCompl s) :
    (SPtHomeo s).symm (Sum.inr c) = splitPtHomeomorph _ (Sum.inr ((SComplCoordHomeo s).symm c)) := rfl

/-- Analytic `D^n`: every operator on
complement points, in coordinates, by the zero/one/mixed case analysis. -/
theorem dComplOp_spec (c : DCompl n s) :
    Sum.map id (DComplCoordHomeo n r)
        ((sphereSplitD SpecC n).compOp s θ ((DComplCoordHomeo n s).symm c)) = dComplOp θ c := by
  have key : Sum.map id (DComplCoordHomeo n r)
      ((sphereSplitD SpecC n).compOp s θ ((DComplCoordHomeo n s).symm c)) =
      DPtHomeo n r (DOp θ ((DPtHomeo n s).symm (Sum.inr c))) := by
    rw [DPtHomeo_eq, DPtHomeo_symm_inr]
    rfl
  rw [key]
  rcases c with a | ⟨l, v⟩
  · exact DPt_op_end θ a
  · simp only [dComplOp]
    split_ifs with h h1
    · exact DPt_op_mixed_surj θ l v h
    · exact DPt_op_mixed_one θ l v h h1
    · exact DPt_op_mixed_zero θ l v h h1

/-- Analytic `S`: every operator on complement
points, in coordinates. -/
theorem sComplOp_spec (c : SCompl s) :
    Sum.map id (SComplCoordHomeo r)
        ((sphereSplitS SpecC).compOp s θ ((SComplCoordHomeo s).symm c)) = sComplOp θ c := by
  have key : Sum.map id (SComplCoordHomeo r)
      ((sphereSplitS SpecC).compOp s θ ((SComplCoordHomeo s).symm c)) =
      SPtHomeo r (SOp θ ((SPtHomeo s).symm (Sum.inr c))) := by
    rw [SPtHomeo_eq, SPtHomeo_symm_inr]
  rw [key]
  rcases c with ⟨⟩ | ⟨l, v⟩
  · exact SPt_op_end θ
  · simp only [sComplOp]
    split_ifs with h h1
    · exact SPt_op_mixed_surj θ l v h
    · exact SPt_op_mixed_one θ l v h h1
    · exact SPt_op_mixed_zero θ l v h h1

/-! ### The complement collapse `z` -/

/-- The analytic collapse on complement coordinates: the affine end goes to the terminal end,
mixed labels are unchanged. -/
def zCompl {s : SimplexCategory} (c : DCompl 1 s) : SCompl s :=
  match c with
  | Sum.inl _ => Sum.inl ()
  | Sum.inr q => Sum.inr q

theorem zCompl_spec (s : SimplexCategory) (c : DCompl 1 s) :
    Sum.map id (SComplCoordHomeo s)
        (SplitSimplicial.compHom s (zHom SpecC) ((DComplCoordHomeo 1 s).symm c)) = Sum.inr (zCompl c) := by
  have key : Sum.map id (SComplCoordHomeo s)
      (SplitSimplicial.compHom s (zHom SpecC) ((DComplCoordHomeo 1 s).symm c)) =
      SPtHomeo s (zPt s ((DPtHomeo 1 s).symm (Sum.inr c))) := by
    rw [SPtHomeo_eq, DPtHomeo_symm_inr]
  rw [key]
  obtain ⟨-, h2, h3⟩ := zPt_coord s
  rcases c with a | ⟨l, v⟩
  · exact h2 a
  · exact h3 l v

/-! ### Positive powers -/

variable (m : ℕ) (s)

/-- Coordinates of the analytic `E^{m+1}_s`. -/
abbrev EPowCoord : Type := Unit ⊕ (Fin (m + 1) → DCompl 1 s)

/-- Coordinates of the analytic `S^{m+1}_s`. -/
abbrev SPowCoord : Type := Unit ⊕ (Fin (m + 1) → SCompl s)

/-- Positive powers, analytic `E^{m+1}`. -/
def EPowHomeo : (gradedE SpecC (m + 1)).ptSimp.obj (op s) ≃ₜ EPowCoord s m :=
  ((sphereSplitD SpecC 1).powPtCoord s m).trans
    (Homeomorph.sumCongr (Homeomorph.refl Unit) (Homeomorph.piCongrRight fun _ => DComplCoordHomeo 1 s))

/-- Positive powers, analytic `S^{m+1}`. -/
def SPowHomeo : (gradedS SpecC (m + 1)).ptSimp.obj (op s) ≃ₜ SPowCoord s m :=
  ((sphereSplitS SpecC).powPtCoord s m).trans
    (Homeomorph.sumCongr (Homeomorph.refl Unit) (Homeomorph.piCongrRight fun _ => SComplCoordHomeo s))

variable {s}

lemma EPowHomeo_symm_inr (y : Fin (m + 1) → DCompl 1 s) :
    (EPowHomeo s m).symm (Sum.inr y) =
      ((sphereSplitD SpecC 1).powPtCoord s m).symm (Sum.inr fun j => (DComplCoordHomeo 1 s).symm (y j)) := rfl

lemma SPowHomeo_symm_inr (y : Fin (m + 1) → SCompl s) :
    (SPowHomeo s m).symm (Sum.inr y) =
      ((sphereSplitS SpecC).powPtCoord s m).symm (Sum.inr fun j => (SComplCoordHomeo s).symm (y j)) := rfl

/-- The analytic operator of `E^{m+1}`. -/
abbrev EOp (x : (gradedE SpecC (m + 1)).ptSimp.obj (op s)) : (gradedE SpecC (m + 1)).ptSimp.obj (op r) :=
  (gradedE SpecC (m + 1)).ptSimp.map θ.op x

/-- The analytic operator of `S^{m+1}`. -/
abbrev SPowOp (x : (gradedS SpecC (m + 1)).ptSimp.obj (op s)) : (gradedS SpecC (m + 1)).ptSimp.obj (op r) :=
  (gradedS SpecC (m + 1)).ptSimp.map θ.op x

/-- Operators on `E^{m+1}`: the basepoint is
fixed, a tuple with a collapsing coordinate collapses, and otherwise tuples map coordinatewise. -/
theorem EPow_op_base : EPowHomeo r m (EOp θ m ((EPowHomeo s m).symm (Sum.inl ()))) = Sum.inl () := by
  show Sum.map id _ ((sphereSplitD SpecC 1).powPtCoord r m
    ((sphereSplitD SpecC 1).powOp s m θ (((sphereSplitD SpecC 1).powPtCoord s m).symm (Sum.inl ())))) = _
  rw [SplitSimplicial.powPt_op_base]
  rfl

theorem EPow_op_collapse (y : Fin (m + 1) → DCompl 1 s) (j : Fin (m + 1)) (hj : dComplOp θ (y j) = Sum.inl ()) :
    EPowHomeo r m (EOp θ m ((EPowHomeo s m).symm (Sum.inr y))) = Sum.inl () := by
  rw [EPowHomeo_symm_inr]
  show Sum.map id _ ((sphereSplitD SpecC 1).powPtCoord r m ((sphereSplitD SpecC 1).powOp s m θ _)) = _
  rw [SplitSimplicial.powPt_op_collapse θ m _ j]
  · rfl
  · have := dComplOp_spec θ (y j)
    rw [hj] at this
    rcases h : (sphereSplitD SpecC 1).compOp s θ ((DComplCoordHomeo 1 s).symm (y j)) with ⟨⟩ | z
    · rfl
    · rw [h] at this; cases this

theorem EPow_op_survive (y : Fin (m + 1) → DCompl 1 s) (w : Fin (m + 1) → DCompl 1 r)
    (hw : ∀ j, dComplOp θ (y j) = Sum.inr (w j)) :
    EPowHomeo r m (EOp θ m ((EPowHomeo s m).symm (Sum.inr y))) = Sum.inr w := by
  rw [EPowHomeo_symm_inr]
  show Sum.map id _ ((sphereSplitD SpecC 1).powPtCoord r m ((sphereSplitD SpecC 1).powOp s m θ _)) = _
  rw [SplitSimplicial.powPt_op_survive θ m _ (fun j => (DComplCoordHomeo 1 r).symm (w j))]
  · show Sum.inr (fun j => DComplCoordHomeo 1 r ((DComplCoordHomeo 1 r).symm (w j))) = _
    simp
  · intro j
    have := dComplOp_spec θ (y j)
    rw [hw] at this
    rcases h : (sphereSplitD SpecC 1).compOp s θ ((DComplCoordHomeo 1 s).symm (y j)) with ⟨⟩ | z
    · rw [h] at this; cases this
    · rw [h] at this
      simp only [Sum.map_inr, Sum.inr.injEq] at this
      rw [← this, Homeomorph.symm_apply_apply]

/-- Operators on `S^{m+1}`. -/
theorem SPow_op_base : SPowHomeo r m (SPowOp θ m ((SPowHomeo s m).symm (Sum.inl ()))) = Sum.inl () := by
  show Sum.map id _ ((sphereSplitS SpecC).powPtCoord r m
    ((sphereSplitS SpecC).powOp s m θ (((sphereSplitS SpecC).powPtCoord s m).symm (Sum.inl ())))) = _
  rw [SplitSimplicial.powPt_op_base]
  rfl

theorem SPow_op_collapse (y : Fin (m + 1) → SCompl s) (j : Fin (m + 1)) (hj : sComplOp θ (y j) = Sum.inl ()) :
    SPowHomeo r m (SPowOp θ m ((SPowHomeo s m).symm (Sum.inr y))) = Sum.inl () := by
  rw [SPowHomeo_symm_inr]
  show Sum.map id _ ((sphereSplitS SpecC).powPtCoord r m ((sphereSplitS SpecC).powOp s m θ _)) = _
  rw [SplitSimplicial.powPt_op_collapse θ m _ j]
  · rfl
  · have := sComplOp_spec θ (y j)
    rw [hj] at this
    rcases h : (sphereSplitS SpecC).compOp s θ ((SComplCoordHomeo s).symm (y j)) with ⟨⟩ | z
    · rfl
    · rw [h] at this; cases this

theorem SPow_op_survive (y : Fin (m + 1) → SCompl s) (w : Fin (m + 1) → SCompl r)
    (hw : ∀ j, sComplOp θ (y j) = Sum.inr (w j)) :
    SPowHomeo r m (SPowOp θ m ((SPowHomeo s m).symm (Sum.inr y))) = Sum.inr w := by
  rw [SPowHomeo_symm_inr]
  show Sum.map id _ ((sphereSplitS SpecC).powPtCoord r m ((sphereSplitS SpecC).powOp s m θ _)) = _
  rw [SplitSimplicial.powPt_op_survive θ m _ (fun j => (SComplCoordHomeo r).symm (w j))]
  · show Sum.inr (fun j => SComplCoordHomeo r ((SComplCoordHomeo r).symm (w j))) = _
    simp
  · intro j
    have := sComplOp_spec θ (y j)
    rw [hw] at this
    rcases h : (sphereSplitS SpecC).compOp s θ ((SComplCoordHomeo s).symm (y j)) with ⟨⟩ | z
    · rw [h] at this; cases this
    · rw [h] at this
      simp only [Sum.map_inr, Sum.inr.injEq] at this
      rw [← this, Homeomorph.symm_apply_apply]

/-! ### The actual `zigzagZ (m+1) = zPow m` -/

variable (s)

/-- The analytic point map of `zigzagZ (m+1)` in degree `s`. -/
abbrev zPowPt (x : (gradedE SpecC (m + 1)).ptSimp.obj (op s)) : (gradedS SpecC (m + 1)).ptSimp.obj (op s) :=
  (SimpOver.ptSimpMap (zigzagZ SpecC (m + 1))).app (op s) x

/-- The actual `z^{m+1}`: in coordinates the
basepoint is fixed and tuples map coordinatewise by the complement collapse `zCompl`. -/
theorem zPowPt_coord :
    SPowHomeo s m (zPowPt s m ((EPowHomeo s m).symm (Sum.inl ()))) = Sum.inl () ∧
    ∀ y : Fin (m + 1) → DCompl 1 s,
      SPowHomeo s m (zPowPt s m ((EPowHomeo s m).symm (Sum.inr y))) = Sum.inr fun j => zCompl (y j) := by
  refine ⟨?_, fun y => ?_⟩
  · show Sum.map id _ ((sphereSplitS SpecC).powPtCoord s m
      (SplitSimplicial.powPtHom s (zHom SpecC) m (((sphereSplitD SpecC 1).powPtCoord s m).symm (Sum.inl ())))) = _
    rw [SplitSimplicial.powPtHom_base]
    rfl
  · rw [EPowHomeo_symm_inr]
    show Sum.map id _ ((sphereSplitS SpecC).powPtCoord s m (SplitSimplicial.powPtHom s (zHom SpecC) m _)) = _
    rw [SplitSimplicial.powPtHom_survive s (zHom SpecC) m _ (fun j => (SComplCoordHomeo s).symm (zCompl (y j)))]
    · show Sum.inr (fun j => SComplCoordHomeo s ((SComplCoordHomeo s).symm (zCompl (y j)))) = _
      simp
    · intro j
      have := zCompl_spec s (y j)
      rcases h : SplitSimplicial.compHom s (zHom SpecC) ((DComplCoordHomeo 1 s).symm (y j)) with ⟨⟩ | z
      · rw [h] at this; cases this
      · rw [h] at this
        simp only [Sum.map_inr, Sum.inr.injEq] at this
        rw [← this, Homeomorph.symm_apply_apply]

end

end StableAdams.AlgebraicPermutativeCategories
