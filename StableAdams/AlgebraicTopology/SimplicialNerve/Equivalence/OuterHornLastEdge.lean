module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.OuterLast
public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.HomotopyExtensionBox
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverseHomotopy
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.OuterHornFirstEdge
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Outer horns missing `m` with a component-invertible last edge

The mirror of `Outer0`: for a horn `Λ^m[m] → N_hc C` (`m = n + 2`) whose last vertex arrow
`f_{m-1, m}` is invertible in `π₀ C`, postcomposition `f_{m-1,m*} : C(x_0, x_{m-1}) → C(x_0, x_m)` is a
weak equivalence of Kan complexes, and the mapping-path trivial fibration extends the known boundary
map of `f_{0, m-1}` and the open-box map of `f_{0m}` (splitting off `t_{m-1}`) compatibly with the top
face. By the cubical description of the horn missing `m`, these give a filler.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe v u

open SSet CubeNerve Binerve CoherentHorn SimpComp CompCat StableAdams.GammaSpaceHomotopyTheory

variable {O : Type u} [EnrichedCategory SSet.{v} O]

section Arith

variable {n : ℕ}

lemma intL_empty (w : Int (ULift.up.{v} (pn n)) (ULift.up (Fin.last (n + 2)))) : False := by
  have h1 : pn n < w.1.down := w.2.1
  have h2 : w.1.down < Fin.last (n + 2) := w.2.2
  have vp := val_pn (n := n)
  simp only [Fin.lt_def, Fin.val_last] at h1 h2
  omega

/-- The unique point of the cube of the interval `[m - 1, m]`. -/
def ptL (n : ℕ) (U : SimplexCategoryᵒᵖ) : (Cube (Int (ULift.up.{v} (pn n)) (ULift.up (Fin.last (n + 2))))).obj U :=
  mkC fun w => (intL_empty w).elim

lemma eq_ptL {U : SimplexCategoryᵒᵖ} (p : (Cube (Int (ULift.up.{v} (pn n)) (ULift.up (Fin.last (n + 2))))).obj U) :
    p = ptL n U := funext fun w => (intL_empty w).elim

lemma ne_cp_of_lt (w : Ip.{v} n) : (⟨w.1, w.2.1, lt_trans w.2.2 pn_lt_last⟩ : Co.{v} n) ≠ cp n := fun e => by
  have h1 : w.1.down < pn n := w.2.2
  have h2 : w.1.down = pn n := congrArg (fun z : Co.{v} n => z.1.down) e
  rw [h2] at h1
  exact lt_irrefl _ h1

end Arith

section Last

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (Fin.last (n + 2)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- **The vertex `f_{m-1, m}`** of the horn missing `m`. -/
noncomputable def fL : (H (xo h (hvL n) (pn n)) (xo h (hvL n) (Fin.last (n + 2))) : SSet.{v}) _⦋0⦌ :=
  (fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last).app (op ⦋0⦌) (ptL n _)

lemma fPcL_app {U : SimplexCategoryᵒᵖ} (p : (Cube (Int (ULift.up.{v} (pn n)) (ULift.up (Fin.last (n + 2))))).obj U) :
    (fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last).app U p =
      (H (xo h (hvL n) (pn n)) (xo h (hvL n) (Fin.last (n + 2)))).map (U.unop.const ⦋0⦌ 0).op (fL h) := by
  have e : p = (Cube _).map (U.unop.const ⦋0⦌ 0).op (ptL n (op ⦋0⦌)) := (eq_ptL p).trans (eq_ptL _).symm
  rw [e, fL]
  exact NatTrans.naturality_apply (fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last) _ _

/-! ### Splitting off `t_{m-1}` -/

/-- `Q^{(0, m)} → Δ[1] × Q^{(0, m-1)}`. -/
def phiL (n : ℕ) : Qc.{v} n ⟶ (Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n) where
  app U := ↾fun x => ((cv x (cp n), mkC fun w => cv x ⟨w.1, w.2.1, lt_trans w.2.2 pn_lt_last⟩) :
    ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U)
  naturality _ _ _ := rfl

/-- The inverse. -/
def psiL (n : ℕ) : (Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n) ⟶ Qc.{v} n where
  app U := ↾fun sy => mkC fun w => if hw : w = cp n then sy.1 else cv sy.2 ⟨w.1, w.2.1, lt_pn_of_ne_cp w hw⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun sy => funext fun w => by
    change (if hw : w = cp n then _ else _) = (Δ[1] : SSet.{v}).map θ (if hw : w = cp n then _ else _)
    split_ifs <;> rfl

lemma psiL_apply {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (Ip.{v} n)).obj U) (w : Co.{v} n) :
    cv ((psiL n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U)) w =
      if hw : w = cp n then s else cv y ⟨w.1, w.2.1, lt_pn_of_ne_cp w hw⟩ := rfl

lemma psiL_phiL {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) : (psiL n).app U ((phiL n).app U x) = x := by
  funext w
  by_cases hw : w = cp n
  · subst hw
    exact (psiL_apply _ _ _).trans (dite_eq_left rfl)
  · exact (psiL_apply _ _ _).trans (dite_eq_right hw)

lemma psiL_cp {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (Ip.{v} n)).obj U) :
    cv ((psiL n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U)) (cp n) = s := by
  rw [psiL_apply, dite_eq_left rfl]

lemma psiL_mem_side {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (Ip.{v} n)).obj U)
    (hy : y ∈ (bd (Ip.{v} n)).obj U) :
    (psiL n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U) ∈ (topBoxL.{v} n).obj U := by
  obtain ⟨w, ε, hw⟩ := (mem_bd y).1 hy
  refine (mem_topBoxL _).2 (Or.inr ⟨⟨w.1, w.2.1, lt_trans w.2.2 pn_lt_last⟩, ne_cp_of_lt w, ε, ?_⟩)
  rw [psiL_apply, dite_eq_right (ne_cp_of_lt w)]
  exact hw

lemma psiL_mem_bot {U : SimplexCategoryᵒᵖ} (y : (Cube (Ip.{v} n)).obj U) :
    (psiL n).app U ((cst 0 U, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U) ∈ (topBoxL.{v} n).obj U :=
  (mem_topBoxL _).2 (Or.inl (psiL_cp _ _))

/-- The side inclusion. -/
noncomputable def sideL (n : ℕ) : (Δ[1] : SSet.{v}) ⊗ ((bd (Ip.{v} n) : (Cube (Ip.{v} n)).Subcomplex) : SSet.{v}) ⟶
    ((topBoxL.{v} n : (Qc.{v} n).Subcomplex) : SSet.{v}) :=
  Subcomplex.lift ((Δ[1] ◁ (bd (Ip.{v} n)).ι) ≫ psiL n) (by
    rintro U _ ⟨⟨s, y⟩, rfl⟩
    exact psiL_mem_side s y.1 y.2)

/-- The bottom inclusion. -/
noncomputable def botL (n : ℕ) : Cube (Ip.{v} n) ⟶ ((topBoxL.{v} n : (Qc.{v} n).Subcomplex) : SSet.{v}) :=
  Subcomplex.lift (lift (SSet.const (vI.{v} 0)) (𝟙 _) ≫ psiL n) (by
    rintro U _ ⟨y, rfl⟩
    change (psiL n).app U (((SSet.const (vI.{v} 0) : Cube (Ip.{v} n) ⟶ Δ[1]).app U y, y) :
      ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U) ∈ _
    rw [const_vI_app]
    exact psiL_mem_bot y)

lemma rdL_psiL {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (Ip.{v} n)).obj U) :
    (rdL _ _ _ (show ULift.up.{v} (pn n) < ULift.up (Fin.last (n + 2)) from pn_lt_last)).app U
      ((psiL n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U)) = y := by
  funext w
  exact (psiL_apply _ _ _).trans (dite_eq_right (ne_cp_of_lt w))

/-! ### The filler -/

/-- **Missing-`m` horns with a component-invertible last vertex fill.** -/
theorem outer_last_fill (hK : ∀ a b : O, KanComplex (H a b)) (hf : IsIso (vArr (fL h))) :
    ∃ σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O,
      h = (horn.{max u v} (n + 2) (Fin.last (n + 2))).ι ≫ σ := by
  let x0 := xo h (hvL n) 0
  let xp := xo h (hvL n) (pn n)
  let xm := xo h (hvL n) (Fin.last (n + 2))
  haveI := hK x0 xp
  haveI := hK x0 xm
  have hl : SSetW.IsWeakEquivalence (post (fL h) x0) := (pre_post_weak_of_isIso (fL h) hf x0).2
  have h0 : lift (SSet.const (vI.{v} 0)) (𝟙 _) ≫ sideL n ≫ g0L h = (bd (Ip.{v} n)).ι ≫ botL n ≫ g0L h := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have h1 : lift (SSet.const (vI.{v} 1)) (𝟙 _) ≫ sideL n ≫ g0L h = g1L h ≫ post (fL h) x0 := by
    ext U ⟨y, hy⟩
    change (g0L h).app U ⟨(psiL n).app U (((SSet.const (vI.{v} 1) : _ ⟶ Δ[1]).app U y, y) :
      ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U), _⟩ =
      (eComp SSet.{v} x0 xp xm).app U ((g1L h).app U ⟨y, hy⟩,
        ((SSet.const (fL h)) : _ ⟶ H xp xm).app U ((g1L h).app U ⟨y, hy⟩))
    have hx1 : cv ((psiL n).app U (((SSet.const (vI.{v} 1) : _ ⟶ Δ[1]).app U y, y) :
        ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U)) (cp n) = cst 1 U := by
      rw [psiL_cp, const_vI_app]
    refine (top_compatL h _ _ hx1).trans ?_
    rw [fPcL_app]
    congr 2
    exact congrArg ((g1L h).app U) (Subtype.ext (rdL_psiL _ _))
  obtain ⟨a, Hh, ha, hside, hbot, htop⟩ :=
    box_extend (post (fL h) x0) hl (bd (Ip.{v} n)).ι (g1L h) (botL n ≫ g0L h) (sideL n ≫ g0L h) h0 h1
  have hbox : (topBoxL.{v} n).ι ≫ phiL n ≫ Hh = g0L h := by
    ext U ⟨x, hx⟩
    show Hh.app U ((phiL n).app U x) = (g0L h).app U ⟨x, hx⟩
    rcases (mem_topBoxL x).1 hx with hx0 | ⟨w, hw, ε, hwε⟩
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hbot U) ((phiL n).app U x).2
      change Hh.app U ((SSet.const (vI.{v} 0) : _ ⟶ Δ[1]).app U ((phiL n).app U x).2, ((phiL n).app U x).2) =
        (g0L h).app U ⟨(psiL n).app U (((SSet.const (vI.{v} 0) : _ ⟶ Δ[1]).app U ((phiL n).app U x).2,
          ((phiL n).app U x).2) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U), _⟩ at e
      have hp : (((SSet.const (vI.{v} 0) : _ ⟶ Δ[1]).app U ((phiL n).app U x).2, ((phiL n).app U x).2) :
          ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U) = (phiL n).app U x := by
        refine Prod.ext ?_ rfl
        rw [const_vI_app]
        exact hx0.symm
      refine (congrArg (Hh.app U) hp.symm).trans (e.trans (congrArg ((g0L h).app U) (Subtype.ext ?_)))
      exact (congrArg ((psiL n).app U) hp).trans (psiL_phiL x)
    · have hmem : ((phiL n).app U x).2 ∈ (bd (Ip.{v} n)).obj U :=
        (mem_bd _).2 ⟨⟨w.1, w.2.1, lt_pn_of_ne_cp w hw⟩, ε, hwε⟩
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hside U)
        ((((phiL n).app U x).1, ⟨((phiL n).app U x).2, hmem⟩) :
          ((Δ[1] : SSet.{v}) ⊗ ((bd (Ip.{v} n) : (Cube (Ip.{v} n)).Subcomplex) : SSet.{v})).obj U)
      exact e.trans (congrArg ((g0L h).app U) (Subtype.ext (psiL_phiL x)))
  have hglue : glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n)) (ULift.up (Fin.last (n + 2))) ≫ phiL n ≫ Hh =
      (a ⊗ₘ fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last) ≫ eComp SSet.{v} _ _ _ := by
    ext U ⟨y, p⟩
    have hφ : (phiL n).app U ((glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up (pn n)) (ULift.up (Fin.last (n + 2)))).app U
        ((y, p) : (Cube (Ip.{v} n) ⊗ Cube (Int (ULift.up.{v} (pn n)) (ULift.up (Fin.last (n + 2)))) : SSet.{v}).obj U)) =
        (((SSet.const (vI.{v} 1) : Cube (Ip.{v} n) ⟶ Δ[1]).app U y, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (Ip.{v} n)).obj U) := by
      refine Prod.ext ?_ ?_
      · rw [const_vI_app]
        exact (glue_apply _ _ _ y p (cp.{v} n)).trans (by
          rw [dite_eq_right (show ¬ (cp.{v} n).1 < ULift.up (pn n) from lt_irrefl _),
            dite_eq_right (show ¬ ULift.up (pn n) < (cp.{v} n).1 from lt_irrefl _)])
      · funext w
        exact (glue_apply _ _ _ y p _).trans (by rw [dite_eq_left w.2.2])
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app htop U) y
    refine (congrArg (Hh.app U) hφ).trans (e.trans ?_)
    change (eComp SSet.{v} x0 xp xm).app U (a.app U y, ((SSet.const (fL h)) : _ ⟶ H xp xm).app U (a.app U y)) =
      (eComp SSet.{v} x0 xp xm).app U
        (a.app U y, (fPc h (hvL n) (pn n) (Fin.last (n + 2)) pn_lt_last.le contL_pn_last).app U p)
    rw [fPcL_app]
    rfl
  obtain ⟨σ, hσ, -, -⟩ := (outer_horn_last_description h).2.2.2.2.2.2 a (phiL n ≫ Hh) ha hbox hglue
  exact ⟨σ, hσ.symm⟩

end Last

end CohEq

end StableAdams.SectionedFibrationClassification
