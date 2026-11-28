module

public import StableAdams.AlgebraicTopology.SimplicialNerve.Equivalence.HomotopyExtensionBox
public import StableAdams.AlgebraicTopology.SimplicialCategory.ComponentInverseHomotopy
public import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.OuterFirst
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.SimplicialNerve.Horn.OuterFirstFiller
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Outer horns missing `0` with a component-invertible first edge

For a locally Kan simplicial category and a horn `Λ^0[m] → N_hc C` (`m = n + 2 ≥ 2`), write
`f_{01}` for the vertex of the (point) cube map of the edge `0 → 1`. If `f_{01}` is invertible in
`π₀ C`, precomposition `λ = f_{01}^* : C(x_1, x_m) → C(x_0, x_m)` is a weak equivalence of Kan
complexes, and the mapping-path trivial fibration (`box_extend`) extends the known boundary map `g₁`
of `f_{1m}` and the known open-box map `g₀` of `f_{0m}` compatibly with the top face `t_1 = 1`. By the
cubical description of the horn missing `0`, these give a filler. Only the first edge is used.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening Limits

namespace StableAdams.SectionedFibrationClassification

namespace CohEq

universe v u

open SSet CubeNerve Binerve CoherentHorn SimpComp CompCat StableAdams.GammaSpaceHomotopyTheory

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Generic cube facts -/

lemma const_vI_app {X : SSet.{v}} (e : Fin 2) {U : SimplexCategoryᵒᵖ} (z : X.obj U) :
    (SSet.const (vI.{v} e) : X ⟶ Δ[1]).app U z = cst e U := by
  apply stdSimplex.objEquiv.injective
  ext i : 3
  rfl

lemma glue_apply {J : Type v} [LinearOrder J] (a c b : J) {U : SimplexCategoryᵒᵖ} (x : (Cube (Int a c)).obj U)
    (y : (Cube (Int c b)).obj U) (w : Int a b) :
    cv ((glue a c b).app U ((x, y) : (Cube (Int a c) ⊗ Cube (Int c b) : SSet.{v}).obj U)) w =
      if h : w.1 < c then cv x ⟨w.1, w.2.1, h⟩ else if h' : c < w.1 then cv y ⟨w.1, h', w.2.2⟩ else cst 1 U := rfl

section Arith

variable {n : ℕ}

lemma int01_empty (w : Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1)) : False := by
  have h1 : (0 : Fin (n + 3)) < w.1.down := w.2.1
  have h2 : w.1.down < (1 : Fin (n + 3)) := w.2.2
  have v1 := val_one' (n := n)
  simp only [Fin.lt_def, Fin.val_zero] at h1 h2
  omega

/-- The unique point of the cube of the interval `[0, 1]`. -/
def pt01 (n : ℕ) (U : SimplexCategoryᵒᵖ) : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1))).obj U :=
  mkC fun w => (int01_empty w).elim

lemma eq_pt01 {U : SimplexCategoryᵒᵖ} (p : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1))).obj U) :
    p = pt01 n U := funext fun w => (int01_empty w).elim

end Arith

section Zero

variable {n : ℕ} (h : (horn.{max u v} (n + 2) (0 : Fin (n + 3)) : SSet.{max u v}) ⟶ hcNerve.{v, u} O)

/-- **The vertex `f_{01}`** of the horn missing `0`. -/
noncomputable def f01 : (H (xo h (hv0 n) 0) (xo h (hv0 n) 1) : SSet.{v}) _⦋0⦌ :=
  (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one).app (op ⦋0⦌) (pt01 n _)

/-- The cube map of `[0, 1]` is constant at `f_{01}`. -/
lemma fPc01_app {U : SimplexCategoryᵒᵖ} (p : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1))).obj U) :
    (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one).app U p =
      (H (xo h (hv0 n) 0) (xo h (hv0 n) 1)).map (U.unop.const ⦋0⦌ 0).op (f01 h) := by
  have e : p = (Cube _).map (U.unop.const ⦋0⦌ 0).op (pt01 n (op ⦋0⦌)) := (eq_pt01 p).trans (eq_pt01 _).symm
  rw [e, f01]
  exact NatTrans.naturality_apply (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one) _ _

/-! ### Splitting off `t_1` -/

/-- `Q^{(0, m)} → Δ[1] × Q^{(1, m)}`, `x ↦ (x_1, x|_{(1, m)})`. -/
def phi0 (n : ℕ) : Qc.{v} n ⟶ (Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n) where
  app U := ↾fun x => ((cv x (c1 n), mkC fun w => cv x ⟨w.1, lt_trans zero_lt_one' w.2.1, w.2.2⟩) :
    ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U)
  naturality _ _ _ := rfl

/-- The inverse `(s, y) ↦ x` with `x_1 = s`, `x|_{(1, m)} = y`. -/
def psi0 (n : ℕ) : (Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n) ⟶ Qc.{v} n where
  app U := ↾fun sy => mkC fun w => if hw : w = c1 n then sy.1 else cv sy.2 ⟨w.1, one_lt_of_ne_c1 w hw, w.2.2⟩
  naturality U V θ := ConcreteCategory.hom_ext _ _ fun sy => funext fun w => by
    change (if hw : w = c1 n then _ else _) = (Δ[1] : SSet.{v}).map θ (if hw : w = c1 n then _ else _)
    split_ifs <;> rfl

lemma psi0_apply {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (I1.{v} n)).obj U) (w : Co.{v} n) :
    cv ((psi0 n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U)) w =
      if hw : w = c1 n then s else cv y ⟨w.1, one_lt_of_ne_c1 w hw, w.2.2⟩ := rfl

lemma psi0_phi0 {U : SimplexCategoryᵒᵖ} (x : (Qc.{v} n).obj U) : (psi0 n).app U ((phi0 n).app U x) = x := by
  funext w
  by_cases hw : w = c1 n
  · subst hw
    exact (psi0_apply _ _ _).trans (dite_eq_left rfl)
  · exact (psi0_apply _ _ _).trans (dite_eq_right hw)

lemma psi0_c1 {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (I1.{v} n)).obj U) :
    cv ((psi0 n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U)) (c1 n) = s := by
  rw [psi0_apply, dite_eq_left rfl]

lemma psi0_mem_side {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (I1.{v} n)).obj U)
    (hy : y ∈ (bd (I1.{v} n)).obj U) :
    (psi0 n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U) ∈ (topBox.{v} n).obj U := by
  obtain ⟨w, ε, hw⟩ := (mem_bd y).1 hy
  refine (mem_topBox _).2 (Or.inr ⟨⟨w.1, lt_trans zero_lt_one' w.2.1, w.2.2⟩, fun e => ?_, ε, ?_⟩)
  · have h1 : (1 : Fin (n + 3)) < w.1.down := w.2.1
    have h2 : w.1.down = 1 := congrArg (fun z : Co.{v} n => z.1.down) e
    rw [h2] at h1
    exact lt_irrefl _ h1
  · have hne : (⟨w.1, lt_trans zero_lt_one' w.2.1, w.2.2⟩ : Co.{v} n) ≠ c1 n := fun e => by
      have h1 : (1 : Fin (n + 3)) < w.1.down := w.2.1
      have h2 : w.1.down = 1 := congrArg (fun z : Co.{v} n => z.1.down) e
      rw [h2] at h1
      exact lt_irrefl _ h1
    change (if hw : _ = c1 n then s else _) = _
    rw [dite_eq_right hne]
    exact hw

lemma psi0_mem_bot {U : SimplexCategoryᵒᵖ} (y : (Cube (I1.{v} n)).obj U) :
    (psi0 n).app U ((cst 0 U, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U) ∈ (topBox.{v} n).obj U :=
  (mem_topBox _).2 (Or.inl (psi0_c1 _ _))

/-- The side inclusion `Δ[1] × ∂Q^{(1, m)} → box`. -/
noncomputable def side0 (n : ℕ) : (Δ[1] : SSet.{v}) ⊗ ((bd (I1.{v} n) : (Cube (I1.{v} n)).Subcomplex) : SSet.{v}) ⟶
    ((topBox.{v} n : (Qc.{v} n).Subcomplex) : SSet.{v}) :=
  Subcomplex.lift ((Δ[1] ◁ (bd (I1.{v} n)).ι) ≫ psi0 n) (by
    rintro U _ ⟨⟨s, y⟩, rfl⟩
    exact psi0_mem_side s y.1 y.2)

/-- The bottom inclusion `Q^{(1, m)} × {0} → box`. -/
noncomputable def bot0 (n : ℕ) : Cube (I1.{v} n) ⟶ ((topBox.{v} n : (Qc.{v} n).Subcomplex) : SSet.{v}) :=
  Subcomplex.lift (lift (SSet.const (vI.{v} 0)) (𝟙 _) ≫ psi0 n) (by
    rintro U _ ⟨y, rfl⟩
    change (psi0 n).app U (((SSet.const (vI.{v} 0) : Cube (I1.{v} n) ⟶ Δ[1]).app U y, y) :
      ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U) ∈ _
    rw [const_vI_app]
    exact psi0_mem_bot y)

lemma rdR_psi0 {U : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{v}).obj U) (y : (Cube (I1.{v} n)).obj U) :
    (rdR _ _ _ (show ULift.up.{v} (0 : Fin (n + 3)) < ULift.up 1 from zero_lt_one')).app U
      ((psi0 n).app U ((s, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U)) = y := by
  funext w
  have hne : (⟨w.1, lt_trans zero_lt_one' w.2.1, w.2.2⟩ : Co.{v} n) ≠ c1 n := fun e => by
    have h1 : (1 : Fin (n + 3)) < w.1.down := w.2.1
    have h2 : w.1.down = 1 := congrArg (fun z : Co.{v} n => z.1.down) e
    rw [h2] at h1
    exact lt_irrefl _ h1
  change (if hw : _ = c1 n then s else _) = _
  rw [dite_eq_right hne]

/-! ### The filler -/

/-- **Missing-`0` horns with a component-invertible first vertex fill.** -/
theorem outer_zero_fill (hK : ∀ a b : O, KanComplex (H a b)) (hf : IsIso (vArr (f01 h))) :
    ∃ σ : (Δ[n + 2] : SSet.{max u v}) ⟶ hcNerve.{v, u} O, h = (horn.{max u v} (n + 2) (0 : Fin (n + 3))).ι ≫ σ := by
  let x0 := xo h (hv0 n) 0
  let x1 := xo h (hv0 n) 1
  let xm := xo h (hv0 n) (Fin.last (n + 2))
  haveI := hK x1 xm
  haveI := hK x0 xm
  have hl : SSetW.IsWeakEquivalence (pre (f01 h) xm) := (pre_post_weak_of_isIso (f01 h) hf xm).1
  have h0 : lift (SSet.const (vI.{v} 0)) (𝟙 _) ≫ side0 n ≫ g0 h = (bd (I1.{v} n)).ι ≫ bot0 n ≫ g0 h := by
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have h1 : lift (SSet.const (vI.{v} 1)) (𝟙 _) ≫ side0 n ≫ g0 h = g1 h ≫ pre (f01 h) xm := by
    ext U ⟨y, hy⟩
    change (g0 h).app U ⟨(psi0 n).app U (((SSet.const (vI.{v} 1) : _ ⟶ Δ[1]).app U y, y) :
      ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U), _⟩ =
      (eComp SSet.{v} x0 x1 xm).app U (((SSet.const (f01 h)) : _ ⟶ H x0 x1).app U ((g1 h).app U ⟨y, hy⟩),
        (g1 h).app U ⟨y, hy⟩)
    have hx1 : cv ((psi0 n).app U (((SSet.const (vI.{v} 1) : _ ⟶ Δ[1]).app U y, y) :
        ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U)) (c1 n) = cst 1 U := by
      rw [psi0_c1, const_vI_app]
    refine (top_compat0 h _ _ hx1).trans ?_
    rw [fPc01_app]
    congr 2
    exact congrArg ((g1 h).app U) (Subtype.ext (rdR_psi0 _ _))
  obtain ⟨a, Hh, ha, hside, hbot, htop⟩ :=
    box_extend (pre (f01 h) xm) hl (bd (I1.{v} n)).ι (g1 h) (bot0 n ≫ g0 h) (side0 n ≫ g0 h) h0 h1
  have hbox : (topBox.{v} n).ι ≫ phi0 n ≫ Hh = g0 h := by
    ext U ⟨x, hx⟩
    show Hh.app U ((phi0 n).app U x) = (g0 h).app U ⟨x, hx⟩
    rcases (mem_topBox x).1 hx with hx0 | ⟨w, hw, ε, hwε⟩
    · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hbot U) ((phi0 n).app U x).2
      change Hh.app U ((SSet.const (vI.{v} 0) : _ ⟶ Δ[1]).app U ((phi0 n).app U x).2, ((phi0 n).app U x).2) =
        (g0 h).app U ⟨(psi0 n).app U (((SSet.const (vI.{v} 0) : _ ⟶ Δ[1]).app U ((phi0 n).app U x).2,
          ((phi0 n).app U x).2) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U), _⟩ at e
      have hp : (((SSet.const (vI.{v} 0) : _ ⟶ Δ[1]).app U ((phi0 n).app U x).2, ((phi0 n).app U x).2) :
          ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U) = (phi0 n).app U x := by
        refine Prod.ext ?_ rfl
        rw [const_vI_app]
        exact hx0.symm
      refine (congrArg (Hh.app U) hp.symm).trans (e.trans (congrArg ((g0 h).app U) (Subtype.ext ?_)))
      exact (congrArg ((psi0 n).app U) hp).trans (psi0_phi0 x)
    · have hmem : ((phi0 n).app U x).2 ∈ (bd (I1.{v} n)).obj U :=
        (mem_bd _).2 ⟨⟨w.1, one_lt_of_ne_c1 w hw, w.2.2⟩, ε, hwε⟩
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hside U)
        ((((phi0 n).app U x).1, ⟨((phi0 n).app U x).2, hmem⟩) :
          ((Δ[1] : SSet.{v}) ⊗ ((bd (I1.{v} n) : (Cube (I1.{v} n)).Subcomplex) : SSet.{v})).obj U)
      exact e.trans (congrArg ((g0 h).app U) (Subtype.ext (psi0_phi0 x)))
  have hglue : glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1) (ULift.up (Fin.last (n + 2))) ≫ phi0 n ≫ Hh =
      (fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one ⊗ₘ a) ≫ eComp SSet.{v} _ _ _ := by
    ext U ⟨p, y⟩
    have hφ : (phi0 n).app U ((glue (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1) (ULift.up (Fin.last (n + 2)))).app U
        ((p, y) : (Cube (Int (ULift.up.{v} (0 : Fin (n + 3))) (ULift.up 1)) ⊗ Cube (I1.{v} n) : SSet.{v}).obj U)) =
        (((SSet.const (vI.{v} 1) : Cube (I1.{v} n) ⟶ Δ[1]).app U y, y) : ((Δ[1] : SSet.{v}) ⊗ Cube (I1.{v} n)).obj U) := by
      refine Prod.ext ?_ ?_
      · rw [const_vI_app]
        exact (glue_apply _ _ _ p y (c1.{v} n)).trans (by rw [dite_eq_right (show ¬ (c1.{v} n).1 < ULift.up 1 from lt_irrefl _),
          dite_eq_right (show ¬ ULift.up 1 < (c1.{v} n).1 from lt_irrefl _)])
      · funext w
        exact (glue_apply _ _ _ p y _).trans (by rw [dite_eq_right (not_lt.2 w.2.1.le), dite_eq_left w.2.1])
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app htop U) y
    refine (congrArg (Hh.app U) hφ).trans (e.trans ?_)
    change (eComp SSet.{v} x0 x1 xm).app U (((SSet.const (f01 h)) : _ ⟶ H x0 x1).app U (a.app U y), a.app U y) =
      (eComp SSet.{v} x0 x1 xm).app U ((fPc h (hv0 n) 0 1 zero_lt_one'.le cont0_zero_one).app U p, a.app U y)
    rw [fPc01_app]
    rfl
  obtain ⟨σ, hσ, -, -⟩ := (outer_horn_zero_description h).2.2.2.2.2.2 a (phi0 n ≫ Hh) ha hbox hglue
  exact ⟨σ, hσ.symm⟩

end Zero

end CohEq

end StableAdams.SectionedFibrationClassification
