module

public import StableAdams.AlgebraicTopology.Completion.PrincipalFibration.CechCrossEffect
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPieceExact
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.SharpGrowth
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalized homology of the Čech cross effects

* `subsingleton_homology_normS_sub`, `subsingleton_homology_M_sub`: a sub-object which is a
  retract of the ambient object as a simplicial module in one cosimplicial degree inherits the
  vanishing of the Moore homology of the normalized piece, resp. of that level;
* `cfRetract k L n`: the retraction of `C^•(CechX k W)` onto the Čech cross effect `U_k W` in
  cosimplicial degree `n` (`x ↦ x - σ ρ x`, iterated; `cfRetract_spec`), built from the simplicial
  section `w ↦ (s w, w)`;
* **`normS_cfCech_vanish`**, **`M0_cfCech_vanish`**: over a field `F` of characteristic zero with
  `ℚ ↠ F`, if `CechX k W` is connected in reduced homology (`H_0(V F) = 0`) then
  `H_j(N^{s+1} U_k W) = 0` for `j ≤ s + 1` and `H_0(U_k W)^0 = 0` (the sharp normalized growth bound
  with `c = 0`).
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree

section Retract

variable {R : Type u} [CommRing R] {A : PtLin R} (F : A.SubFam)

/-- **Normalized homology vanishing passes to a levelwise retract.** -/
theorem subsingleton_homology_normS_sub (m : ℕ) (r : A.L.M (m + 1) ⟶ (PtLin.sub F).L.M (m + 1))
    (hr : ∀ p x (_hx : x ∈ F.S (m + 1) p), ((r.app p).hom x).1 = x) (k : ℕ)
    (h : Subsingleton ((moore (normS A.L m)).homology k)) :
    Subsingleton ((moore (normS (PtLin.sub F).L m)).homology k) := by
  refine subsingleton_homology_normS_of (PtLin.sub F).L m (normMap (PtLin.subIncHom F) m)
    (normι A.L m ≫ r) ?_ k h
  ext p x
  apply Subtype.ext
  exact hr p x.1.1 x.1.2

/-- **Moore homology vanishing passes to a levelwise retract.** -/
theorem subsingleton_homology_M_sub (n : ℕ) (r : A.L.M n ⟶ (PtLin.sub F).L.M n)
    (hr : ∀ p x (_hx : x ∈ F.S n p), ((r.app p).hom x).1 = x) (k : ℕ)
    (h : Subsingleton ((moore (A.L.M n)).homology k)) :
    Subsingleton ((moore ((PtLin.sub F).L.M n)).homology k) :=
  subsingleton_homology_of_retract ((PtLin.subIncHom F).f n) r (by
    ext p x
    apply Subtype.ext
    exact hr p x.1 x.2) k h

end Retract

section Cech

variable {R : Type u} [CommRing R] {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌}

/-- The resolution of the section `w ↦ (s w, w)`, on cross effects. -/
def secCech (k : ℕ) (L : LiftOv q e₀) :
    PtLin.Hom (PtLin.sub (CFCech R k L.W)) (PtLin.sub (CFCech R k L.W.fp)) :=
  (rCech R k L.sec).restrictSub _ _ fun n p x hx => by
    rw [rCech_fL]
    exact cfCech_mapL k _ n x hx

lemma kCX_sub (k n : ℕ) {W W' : Ov q e₀} {p : SimplexCategoryᵒᵖ} (F : LevelHom W W' p)
    (x y : ((RCech R k W).L.M n).obj p) : kCX k n F (x - y) = kCX k n F x - kCX k n F y := by
  apply Subtype.ext
  change mapDomain _ (x.1 - y.1) = mapDomain _ x.1 - mapDomain _ y.1
  exact mapDomain_sub

/-- `ρ σ = 1`. -/
lemma crossRho_secCech (k : ℕ) (L : LiftOv q e₀) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (y : ((PtLin.sub (CFCech R k L.W)).L.M n).obj p) :
    kCX k n (sndL L.W p) ((secCech (R := R) k L).h.fL n p y).1 = y.1 := by
  exact (congrArg (kCX k n (sndL L.W p)) (PtLin.Hom.restrictSub_fL_val _ _ _ _ n p y)).trans
    ((congrArg (kCX k n (sndL L.W p)) (rCech_fL k L.sec n p y.1)).trans
      ((kCX_comp k n _ _ y.1).trans ((kCX_congr k n _ (LevelHom.id _ p) rfl y.1).trans
        (kCX_id k n y.1))))

/-- The projection `x ↦ x - σ ρ x` onto `U_{k+1} W`. -/
def cfProj (k : ℕ) (L : LiftOv q e₀) (n : ℕ) :
    (PtLin.sub (CFCech R k L.W.fp)).L.M n ⟶ (PtLin.sub (CFCech R (k + 1) L.W)).L.M n :=
  liftSub (G := (RCech R (k + 1) L.W).L.M n) _
    (fun θ x hx => (CFCech R (k + 1) L.W).simp_stable n θ x hx)
    ((PtLin.subIncHom (CFCech R k L.W.fp)).f n -
      (crossRhoCech (R := R) k L).h.f n ≫ (secCech (R := R) k L).h.f n ≫
        (PtLin.subIncHom (CFCech R k L.W.fp)).f n) fun p x => by
    refine (mem_CFCech_succ k L.W n p _).2 ⟨?_, ?_⟩
    · exact Submodule.sub_mem _ x.2 ((secCech (R := R) k L).h.fL n p _).2
    · change kCX k n (sndL L.W p) (x.1 - ((secCech (R := R) k L).h.fL n p
        ((crossRhoCech (R := R) k L).h.fL n p x)).1) = 0
      rw [kCX_sub, crossRho_secCech]
      exact sub_eq_zero.2 ((PtLin.Hom.restrictSub_fL_val _ _ _ _ n p x).trans
        (rCech_fL k _ n p _)).symm

lemma cfProj_val (k : ℕ) (L : LiftOv q e₀) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((PtLin.sub (CFCech R k L.W.fp)).L.M n).obj p) :
    (((cfProj (R := R) k L n).app p).hom x).1 = x.1 - ((secCech (R := R) k L).h.fL n p
        ((crossRhoCech (R := R) k L).h.fL n p x)).1 := by
  unfold cfProj liftSub
  change ((((PtLin.subIncHom (CFCech R k L.W.fp)).f n -
    (crossRhoCech (R := R) k L).h.f n ≫ (secCech (R := R) k L).h.f n ≫
      (PtLin.subIncHom (CFCech R k L.W.fp)).f n).app p).hom x) = _
  rw [NatTrans.app_sub, ModuleCat.hom_sub, LinearMap.sub_apply]
  rfl

/-- **The retraction of `C^•(CechX k W)` onto `U_k W`**, in cosimplicial degree `n`. -/
def cfRetract (k : ℕ) (L : LiftOv q e₀) (n : ℕ) :
    (RCech R k L.W).L.M n ⟶ (PtLin.sub (CFCech R k L.W)).L.M n :=
  match k with
  | 0 => liftSub _ (fun θ x hx => (CFCech R 0 L.W).simp_stable n θ x hx) (𝟙 _)
      fun _ _ => Submodule.mem_top
  | k + 1 => cfRetract k L.fp n ≫ cfProj k L n

lemma cfRetract_spec (k : ℕ) : ∀ (L : LiftOv q e₀) (n : ℕ) (p : SimplexCategoryᵒᵖ)
    (x : ((RCech R k L.W).L.M n).obj p), x ∈ (CFCech R k L.W).S n p →
      (((cfRetract (R := R) k L n).app p).hom x).1 = x := by
  induction k with
  | zero => intro _ _ _ _ _; rfl
  | succ k ih =>
    intro L n p x hx
    have hx' := (mem_CFCech_succ k L.W n p x).1 hx
    have hz : ((cfRetract (R := R) k L.fp n).app p).hom (dnCech x) = ⟨dnCech x, hx'.1⟩ :=
      Subtype.ext (ih L.fp n p (dnCech x) hx'.1)
    have h0 : (crossRhoCech (R := R) k L).h.fL n p ⟨dnCech x, hx'.1⟩ = 0 :=
      Subtype.ext ((PtLin.Hom.restrictSub_fL_val _ _ _ _ n p _).trans
        ((rCech_fL k _ n p _).trans hx'.2))
    change (((cfProj (R := R) k L n).app p).hom (((cfRetract (R := R) k L.fp n).app p).hom
      (dnCech x))).1 = x
    have hb : ((secCech (R := R) k L).h.fL n p
        ((crossRhoCech (R := R) k L).h.fL n p ⟨dnCech x, hx'.1⟩)).1 = 0 := by
      rw [h0, map_zero]
      rfl
    rw [hz]
    exact (cfProj_val k L n p _).trans ((congrArg (fun t => dnCech x - t) hb).trans (sub_zero _))

end Cech

section Vanish

variable {F : Type u} [Field F] [CharZero F] (hF : ∀ c : F, ∃ q : ℚ, (q : F) = c)
  {E B : SSet.{u}} {q : E ⟶ B} {e₀ : E _⦋0⦌}

include hF in
/-- **The normalized pieces of the Čech cross effects are `(s+1)`-acyclic**, for a connected
`CechX k W`. -/
theorem normS_cfCech_vanish (k : ℕ) (L : LiftOv q e₀)
    (hX : Subsingleton ((moore (V F (CechX k L.W).V)).homology 0)) (s j : ℕ) (hj : j ≤ s + 1) :
    Subsingleton ((moore (normS (PtLin.sub (CFCech F k L.W)).L s)).homology j) :=
  subsingleton_homology_normS_sub _ s (cfRetract k L (s + 1)) (cfRetract_spec k L (s + 1)) j
    (StageTwo.normalizedGrowth_sharp hF (CechX k L.W).V (CechX k L.W).v₀ 0
      (fun i hi => by
        obtain rfl : i = 0 := by omega
        exact hX) s j (by omega))

omit [CharZero F] in
/-- **The level-zero piece of the Čech cross effects is connected**, for a connected `CechX k W`. -/
theorem M0_cfCech_vanish (k : ℕ) (L : LiftOv q e₀)
    (hX : Subsingleton ((moore (V F (CechX k L.W).V)).homology 0)) :
    Subsingleton ((moore ((PtLin.sub (CFCech F k L.W)).L.M 0)).homology 0) :=
  subsingleton_homology_M_sub _ 0 (cfRetract k L 0) (cfRetract_spec k L 0) 0
    (subsingleton_homology_of_iso (kmodIso F (CechX k L.W).V) 0 hX)

end Vanish

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
