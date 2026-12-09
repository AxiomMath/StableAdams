module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.SubstringSwap
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RadialFamily.BlockFamily.ExtremeDecompositions
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.PreSpace
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.SphereLeg
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.FusionQuotient.Tensor.PositiveQuotient
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.PointedLabels
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The basepoint relation of the positive face-fusion object

A point of the positive pre-space is a **tip** if one of its blocks sits at the cone point (radius `0`).

* `mcone_eq_base_of_rad`, `rad_xrMC_ptR`, **`eq_ptR_of_rad`**: in the mapping-cone coordinate `xrMC`, the
  radius-`0` points of the realized `(𝒟, GL)` object are exactly the realized basepoint (`MRel.zero`,
  `dXr_ptR`, `dXr_eq_coneSph_xrMC`);
* `tipP`, **`aPre_tip`**, **`bPreP_tip`**: both legs send every tip to the basepoint (`rad_tensN`,
  `realizedDGL_pointedLabels`, `cubeF_tip`);
* `tipP_gPreP`, `tipP_tens_left`, `tipP_tens_right`, `tipP_castP`: tips are stable under the frame action, the tensor
  with anything, and grade transport;
* `ZRelB`, `ZQB`: the positive face-fusion relation together with the identification of all tips, and its quotient;
* `aB`, `bB`, `ptB`, `aB_ptB`, `bB_ptB`: the descended legs and the basepoint;
* **`tensB`**, **`tensB_collapse_left`**, **`tensB_collapse_right`**: the tensor descends, with both collapse laws;
* `gZB`, `castB`, **`tensB_swap`**: the frame action, grade transport and the symmetry descend.
-/

open unitInterval Matrix StableAdams.AlgebraicPermutativeCategories MulOpposite
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

open StableAdams.ArithmeticFractureSquare.DiskSphere StableAdams.ConnectiveComplexKTheory

theorem mcone_eq_base_of_rad {k : ℕ} (z : StableAdams.SimplicialSpaceRealization.MCone (iota k)) (h : (rad z : ℝ) = 0) :
    z = StableAdams.SimplicialSpaceRealization.mcBase := by
  obtain ⟨y, rfl⟩ := Quot.exists_rep z
  rcases y with _ | a | ⟨u, τ⟩
  · rfl
  · exact absurd h one_ne_zero
  · have hτ : τ = 0 := Subtype.ext h
    subst hτ
    exact Quot.sound (StableAdams.SimplicialSpaceRealization.MRel.zero u)

theorem rad_xrMC_ptR (k : ℕ) : (rad (n := k + 1) (xrMC k (dglBlock.ptR (k + 1))) : ℝ) = 0 := by
  by_contra hne
  have h := coneSph_ne_of_rad _ hne
  rw [← dXr_eq_coneSph_xrMC, dXr_ptR] at h
  exact h rfl

/-- **The radius-`0` points of the realized object are the basepoint.** -/
theorem eq_ptR_of_rad {k : ℕ} (X : dglBlock.Xr (k + 1)) (h : (rad (n := k + 1) (xrMC k X) : ℝ) = 0) :
    X = dglBlock.ptR (k + 1) :=
  (xrMC k).injective ((mcone_eq_base_of_rad _ h).trans (mcone_eq_base_of_rad _ (rad_xrMC_ptR k)).symm)

variable {M M' : ℕ}

/-- A point of the positive pre-space with a block at the cone point. -/
def tipP (p : PreP M) : Prop := ∃ j, (rad (p.2.1.2 j) : ℝ) = 0

theorem aStr_tip (n : ℕ) (e : Fin (n + 1) → ℕ) (x : BStr fun b => e b + 1) (h : ∃ j, (rad (x j) : ℝ) = 0) :
    aStr n e x = dglBlock.ptR (gradeN n e + 1) := by
  obtain ⟨j, hj⟩ := h
  refine eq_ptR_of_rad _ ?_
  unfold aStr
  rw [rad_tensN]
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun b _ => (rad _).2.1)
  refine (Finset.inf'_le _ (Finset.mem_univ j)).trans (le_of_eq (Eq.trans ?_ hj))
  exact congrArg (fun z => (rad z : ℝ)) ((xrMC (e j)).apply_symm_apply (x j))

theorem castXr_ptR {k N : ℕ} (h : k = N) : castXr h (dglBlock.ptR (k + 1)) = dglBlock.ptR (N + 1) := by
  subst h
  rfl

/-- **The leg `a` sends every tip to the basepoint.** -/
theorem aPre_tip {p : PreP M} (h : tipP p) : aPre p = dglBlock.ptR (M + 1) := by
  unfold aPre
  rw [aStr_tip _ _ _ h]
  rw [show dglBlock.actR _ (dglBlock.ptR _) (aLab p.1 p.2.1.1) = dglBlock.ptR _ from
    StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedPointed.realizedDGL_pointedLabels _ _]
  exact castXr_ptR _

/-- **The leg `b` sends every tip to `∞`.** -/
theorem bPreP_tip {p : PreP M} (h : tipP p) : bPreP p = OnePoint.infty := by
  obtain ⟨c, ⟨u, x⟩, s⟩ := p
  show bForm _ (epsP c) u (cubeF _ (x, s)) = _
  rw [cubeF_tip _ h s]
  rfl

theorem tipP_gPreP (g : GL (Fin (M + 1)) ℂ) {p : PreP M} (h : tipP p) : tipP (gPreP g p) := h

theorem tipP_castP {A B : ℕ} (hAB : A = B) {p : PreP A} (h : tipP p) : tipP (castP hAB p) := h

theorem tipP_tens_left {p : PreP M} (h : tipP p) (q : PreP M') : tipP (preTens p q) := by
  obtain ⟨⟨n, e, hM⟩, ⟨⟨u, x⟩, s⟩⟩ := p
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := q
  obtain ⟨j, hj⟩ := h
  refine ⟨(appCast n n').symm (Fin.castAdd (n' + 1) j), ?_⟩
  show (rad (appStr n e e' x x' ((appCast n n').symm (Fin.castAdd (n' + 1) j))) : ℝ) = 0
  rw [(rad_cvec_of_heq (appDimL' e e' j) _ _ (appStr_left n e e' x x' j).symm).1.symm]
  exact hj

theorem tipP_tens_right (p : PreP M) {q : PreP M'} (h : tipP q) : tipP (preTens p q) := by
  obtain ⟨⟨n, e, hM⟩, ⟨⟨u, x⟩, s⟩⟩ := p
  obtain ⟨⟨n', e', hM'⟩, ⟨⟨u', x'⟩, s'⟩⟩ := q
  obtain ⟨j, hj⟩ := h
  refine ⟨(appCast n n').symm (Fin.natAdd (n + 1) j), ?_⟩
  show (rad (appStr n e e' x x' ((appCast n n').symm (Fin.natAdd (n + 1) j))) : ℝ) = 0
  rw [(rad_cvec_of_heq (appDimR' e e' j) _ _ (appStr_right n e e' x x' j).symm).1.symm]
  exact hj

/-- **The positive face-fusion relation with all tips identified.** -/
def ZRelB (M : ℕ) (p q : PreP M) : Prop := ZRelP M p q ∨ (tipP p ∧ tipP q)

/-- **The pointed positive face-fusion object.** -/
def ZQB (M : ℕ) : Type := Quot (ZRelB M)

instance (M : ℕ) : TopologicalSpace (ZQB M) := inferInstanceAs (TopologicalSpace (Quot (ZRelB M)))

theorem aPre_relB {p q : PreP M} (r : ZRelB M p q) : aPre p = aPre q := by
  rcases r with r | ⟨hp, hq⟩
  · exact aPre_relP r
  · rw [aPre_tip hp, aPre_tip hq]

theorem bPreP_relB {p q : PreP M} (r : ZRelB M p q) : bPreP p = bPreP q := by
  rcases r with r | ⟨hp, hq⟩
  · exact bPreP_rel r
  · rw [bPreP_tip hp, bPreP_tip hq]

/-- The leg `a` on the pointed object. -/
def aB : ZQB M → dglBlock.Xr (M + 1) := Quot.lift aPre fun _ _ r => aPre_relB r

/-- The leg `b` on the pointed object. -/
def bB : ZQB M → OnePoint (Fin (M + 1) → ℂ) := Quot.lift bPreP fun _ _ r => bPreP_relB r

/-- The tip representative of the basepoint: one block at the cone point. -/
def tipRep (M : ℕ) : PreP M :=
  ⟨⟨0, fun _ => M, rfl⟩, ((1, fun _ => StableAdams.SimplicialSpaceRealization.mcBase), fun _ _ => 0)⟩

theorem tipP_tipRep (M : ℕ) : tipP (tipRep M) := ⟨0, rfl⟩

/-- **The basepoint.** -/
def ptB (M : ℕ) : ZQB M := Quot.mk _ (tipRep M)

theorem ptB_eq {p : PreP M} (h : tipP p) : (Quot.mk _ p : ZQB M) = ptB M :=
  Quot.sound (Or.inr ⟨h, tipP_tipRep M⟩)

theorem aB_ptB (M : ℕ) : aB (ptB M) = dglBlock.ptR (M + 1) := aPre_tip (tipP_tipRep M)

theorem bB_ptB (M : ℕ) : bB (ptB M) = OnePoint.infty := bPreP_tip (tipP_tipRep M)

theorem relB_of_eqvP {p q : PreP M} (h : Relation.EqvGen (ZRelP M) p q) : Relation.EqvGen (ZRelB M) p q :=
  eqvGen_map (r := ZRelP M) (s := ZRelB M) id (fun _ _ r => Or.inl r) h

theorem eqv_tensB_left {p₁ p₂ : PreP M} (r : ZRelB M p₁ p₂) (q : PreP M') :
    ZRelB (M + 1 + M') (preTens p₁ q) (preTens p₂ q) := by
  rcases r with r | ⟨h₁, h₂⟩
  · exact Or.inl (zRelP_tens_left r q)
  · exact Or.inr ⟨tipP_tens_left h₁ q, tipP_tens_left h₂ q⟩

theorem eqv_tensB_right (p : PreP M) {q₁ q₂ : PreP M'} (r : ZRelB M' q₁ q₂) :
    Relation.EqvGen (ZRelB (M + 1 + M')) (preTens p q₁) (preTens p q₂) := by
  rcases r with r | ⟨h₁, h₂⟩
  · exact relB_of_eqvP (eqv_tens_right p r)
  · exact Relation.EqvGen.rel _ _ (Or.inr ⟨tipP_tens_right p h₁, tipP_tens_right p h₂⟩)

/-- **The tensor of the pointed object.** -/
def tensB (z : ZQB M) (z' : ZQB M') : ZQB (M + 1 + M') :=
  Quot.liftOn₂ z z' (fun p p' => Quot.mk _ (preTens p p'))
    (fun p _ _ r => Quot.eqvGen_sound (eqv_tensB_right p r))
    (fun _ _ q r => Quot.sound (eqv_tensB_left r q))

theorem tensB_mk (p : PreP M) (p' : PreP M') :
    tensB (Quot.mk _ p) (Quot.mk _ p') = Quot.mk _ (preTens p p') := rfl

/-- **Left collapse law.** -/
theorem tensB_collapse_left (z' : ZQB M') : tensB (ptB M) z' = ptB (M + 1 + M') := by
  induction z' using Quot.ind with
  | mk p' => exact ptB_eq (tipP_tens_left (tipP_tipRep M) p')

/-- **Right collapse law.** -/
theorem tensB_collapse_right (z : ZQB M) : tensB z (ptB M') = ptB (M + 1 + M') := by
  induction z using Quot.ind with
  | mk p => exact ptB_eq (tipP_tens_right p (tipP_tipRep M'))

theorem zRelB_gPreP (g : GL (Fin (M + 1)) ℂ) {p q : PreP M} (r : ZRelB M p q) :
    ZRelB M (gPreP g p) (gPreP g q) := by
  rcases r with r | ⟨hp, hq⟩
  · exact Or.inl (zRelP_gPreP g r)
  · exact Or.inr ⟨tipP_gPreP g hp, tipP_gPreP g hq⟩

theorem zRelB_castP {A B : ℕ} (h : A = B) {p q : PreP A} (r : ZRelB A p q) :
    ZRelB B (castP h p) (castP h q) := by
  rcases r with r | ⟨hp, hq⟩
  · exact Or.inl (zRelP_castP h r)
  · exact Or.inr ⟨tipP_castP h hp, tipP_castP h hq⟩

/-- The frame action on the pointed object. -/
def gZB (g : GL (Fin (M + 1)) ℂ) : ZQB M → ZQB M := Quot.map (gPreP g) fun _ _ r => zRelB_gPreP g r

/-- Grade transport of the pointed object. -/
def castB {A B : ℕ} (h : A = B) : ZQB A → ZQB B := Quot.map (castP h) fun _ _ r => zRelB_castP h r

theorem gZB_ptB (g : GL (Fin (M + 1)) ℂ) : gZB g (ptB M) = ptB M := ptB_eq (tipP_gPreP g (tipP_tipRep M))

/-- **Strict equivariance of the leg `a` on the pointed object.** -/
theorem aB_frame (g : GL (Fin (M + 1)) ℂ) (z : ZQB M) :
    aB (gZB g z) = dglBlock.actR (M + 1) (aB z) ((glPtMulEquiv (M + 1)).symm g⁻¹) := by
  induction z using Quot.ind with
  | mk p => exact aPre_frame p.1 g p.2.1.1 p.2.1.2 p.2.2

/-- **The symmetry of the tensor on the pointed object.** -/
theorem tensB_swap (z : ZQB M) (z' : ZQB M') :
    gZB (permGL (blockSwap (M + 1) (M' + 1)).symm) (castB (tens_swap_grade M M') (tensB z' z)) = tensB z z' := by
  induction z using Quot.ind with
  | mk p =>
    induction z' using Quot.ind with
    | mk p' => exact Quot.sound (Or.inl (zRelP_tens_swap p p'))

end StableAdams.ArithmeticFractureSquare.Coherent
