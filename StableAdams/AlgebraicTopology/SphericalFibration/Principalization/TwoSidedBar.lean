module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.MonoidContinuity
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Topology.Category.CGWH.MappingSpace.WeakHausdorff
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two-sided bars `B(F(S), G, P)` and the evaluation augmentation

* `rightAct S : ContRightAction (F S) G`, `x · g = (g_j(x_j))_j`;
  `leftAct : ContLeftAction G P`, `g · p = p ∘ (· g)` (for `E` with weak Hausdorff values).
* `bar S = (rightAct S).twoSidedCat leftAct`; its nerve has levels `F(S) ×ₖ Gⁿ ×ₖ P`
  (`StableAdams.SectionedFibrationClassification.ContRightAction.levelHomeomorph₂`).
* `invAug A φ hφ : A.internalNerve ⟶ const Z`: for a continuous function `φ` on objects which is
  invariant along arrows, the augmentation `F ↦ φ(F₀)`.
* **`evAug S`**: the original evaluation augmentation `|B(F(S), G, P)| → E(S)` on the nerve,
  `(x, g₁, …, g_q, p) ↦ p_S(x · g₁ ⋯ g_q)` (`evAug_ofLevel₂`): the value at vertex `0`, which is
  `(x, g₁ ⋯ g_q · p)`.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} {Yf : CWFactors.{u} n} {E : Rig n ⥤ TopCat.{u}}

theorem isWeakHausdorff_Fobj (S : Rig n) : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (Fobj Yf S) :=
  StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2

theorem isWeakHausdorff_GK : StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (GK Yf) :=
  isWeakHausdorff_kify ((isWeakHausdorff_pi₀' _ fun i =>
    isWeakHausdorff_hom (StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2)).subtype _)

instance : UCompactlyGeneratedSpace.{u} (GK Yf) := inferInstance

variable (Yf) in
/-- **The right action of `G` on `F(S)`.** -/
def rightAct (S : Rig n) : ContRightAction (Fobj Yf S) (GK Yf) where
  act := actF
  act_one := actF_one
  act_mul := actF_mul
  cgX := inferInstance
  cgG := inferInstance
  whX := isWeakHausdorff_Fobj S
  whG := isWeakHausdorff_GK
  continuous_mul := kcont_mul
  continuous_act := kcont_actF S

variable (Yf E) in
/-- **The left action of `G` on `P`.** -/
def leftAct (hE : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E.obj S)) : ContLeftAction (GK Yf) (PE Yf E) where
  act := actP
  one_act := actP_one
  mul_act := actP_mul
  cgY := inferInstance
  whY := isWeakHausdorff_PE hE
  continuous_act := kcont_actP

variable (Yf E) in
/-- **The two-sided bar category `B(F(S), G, P)`.** -/
def bar (hE : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E.obj S)) (S : Rig n) : ContArrowCat.{u} :=
  (rightAct Yf S).twoSidedCat (leftAct Yf E hE)

/-! ### Augmentations from arrow-invariant functions -/

/-- The augmentation `N A ⟶ const Z` from a continuous object function invariant along arrows. -/
def invAug (A : ContArrowCat.{u}) {Z : TopCat.{u}} (φ : C(A.Ob, Z))
    (hφ : ∀ m : A.Mor, φ (A.src m) = φ (A.tgt m)) :
    A.internalNerve ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Z where
  app Δ := TopCat.ofHom ⟨fun F : A.Level Δ.unop.len => φ (F.obj 0),
    φ.continuous.comp (ContArrowCat.continuous_obj (A := A) 0)⟩
  naturality Δ Δ' θ := by
    ext F
    change φ ((A.levelMap θ.unop F).obj 0) = φ (F.obj 0)
    have h0 : (0 : Fin (Δ.unop.len + 1)) ≤
        (SimplexCategory.toCat.map θ.unop).toFunctor.obj (0 : Fin (Δ'.unop.len + 1)) :=
      Fin.zero_le _
    have hm := F.map (homOfLE h0)
    have := hφ hm.val
    rw [hm.src_eq, hm.tgt_eq] at this
    exact this.symm

theorem invAug_app (A : ContArrowCat.{u}) {Z : TopCat.{u}} (φ : C(A.Ob, Z))
    (hφ : ∀ m : A.Mor, φ (A.src m) = φ (A.tgt m)) (Δ : SimplexCategoryᵒᵖ) (F : A.Level Δ.unop.len) :
    (invAug A φ hφ).app Δ F = φ (F.obj 0) := rfl

/-! ### The evaluation augmentation -/

/-- Evaluation `F(S) ×ₖ P → E(S)`, `(x, p) ↦ p_S(x)`, in the bar library's `KSpace` convention. -/
def evalOb (S : Rig n) : C(StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × PE Yf E), E.obj S) :=
  (evE Yf E S).comp ((kProdMap (ContinuousMap.id _) (PtoNE Yf E)).comp
    ⟨kspK (Fobj Yf S) (PE Yf E), (kspK _ _).continuous⟩)

theorem evalOb_apply (S : Rig n) (x : Fobj Yf S) (p : PE Yf E) :
    evalOb S (show StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × PE Yf E) from (x, p)) =
      (WithGeneratedByTopology.equiv p).1.1 S x := rfl

variable (Yf E) in
/-- **The original evaluation augmentation** `B(F(S), G, P) ⟶ const E(S)`. -/
def evAug (hE : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E.obj S)) (S : Rig n) :
    (bar Yf E hE S).internalNerve ⟶ (Functor.const SimplexCategoryᵒᵖ).obj (E.obj S) :=
  invAug (bar Yf E hE S) (evalOb S) fun _ => rfl

/-- **The evaluation formula** `(x, g₁, …, g_q, p) ↦ p_S(x · g₁ ⋯ g_q)`. -/
theorem evAug_ofLevel₂ (hE : ∀ S, StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage.IsWeakHausdorff (E.obj S)) (S : Rig n) (q : ℕ)
    (F : (bar Yf E hE S).Level q) :
    (evAug Yf E hE S).app (Opposite.op (SimplexCategory.mk q)) F =
      (WithGeneratedByTopology.equiv ((rightAct Yf S).ofLevel₂ (leftAct Yf E hE) F).2.2).1.1 S
        (actF ((rightAct Yf S).ofLevel₂ (leftAct Yf E hE) F).1
          (ContRightAction.spprod (((rightAct Yf S).ofLevel₂ (leftAct Yf E hE) F).2.1) 0)) := by
  have h1 := (rightAct Yf S).tvertex_ofLevel₂_fst (leftAct Yf E hE) F 0
  have h2 := (rightAct Yf S).tvertex_ofLevel₂_snd (leftAct Yf E hE) F 0
  show evalOb S (F.obj 0) = _
  have e : F.obj 0 = (show StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × PE Yf E) from
      ((show Fobj Yf S × PE Yf E from F.obj 0).1, (show Fobj Yf S × PE Yf E from F.obj 0).2)) := rfl
  rw [e, ← h1, ← h2, evalOb_apply]
  simp only [ContRightAction.tvertex, ContRightAction.pprod_zero]
  rfl

end StableAdams.ConnectiveComplexKTheory.Principalization
