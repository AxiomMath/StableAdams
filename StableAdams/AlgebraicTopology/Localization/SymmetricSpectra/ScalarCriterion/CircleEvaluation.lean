module

public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ScalarCriterion.EvaluationLoop
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanLoopEvaluation
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The circle evaluation loop is the retained Kan loop evaluation; `A_*⁻¹ D_* = s`

For a pointed simplicial set `X` with retained form `K = toSimplicialPointed X` (underlying simplicial
set definitionally `X.right`), and the isomorphism `theta X : Map_*(C, X) ≅ Ωₛ K`:

* `evalSimplicial_theta`: the retained simplicial evaluation `Ωₛ K × Δ[1] ⟶ K` after `theta` is the
  evaluation `evS` after the circle quotient `Δ[1] ⟶ C`;
* **`kanLoopEval_theta`**: `e_K(|theta| z)(τ) = circLoop X z τ` (realized, pointwise);
* **`isWeakHomotopyEquivalence_circLoop`**: for Kan `X.right`, `circLoop X : |Map_*(C, X)| → Ω|X|` is a
  weak homotopy equivalence (`isWeakHomotopyEquivalence_kanLoopEval`);
* `hgMap_bijective_of_weak`: a weak homotopy equivalence induces bijections of `hgMap`;
* **`dPoly_pre_eq_aPoly_pre_pow`**: for Kan `X` with `|Map_*(a_s, X)|` weak, on every
  `π_{k+1}(|Map_*(C, X)|)`, `|Map_*(d_s, X)|_* a = |Map_*(a_s, X)|_* (a ^ s)`, i.e. `A_*⁻¹ D_* = (·)^s`
  (the circle-loop injectivity hypothesis of `dPoly_eq_aPoly_pow` is discharged).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Simplicial Topology unitInterval

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.PolygonCircle
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift

noncomputable section

/-- The retained basepoint of `toSimplicialPointed X` is the pointing of `X`. -/
lemma basepoint_toSP (X : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.basepoint (PointedSSet.toSimplicialPointed.obj X) = X.hom := by
  ext n x
  exact (PointedSSet.hom_app X n x).symm

lemma realBase_toSP (X : PointedSSet.{0}) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.realBase (PointedSSet.toSimplicialPointed.obj X) = rbase X := by
  rw [StableAdams.GammaSpaceHomotopyTheory.PtSSet.realBase, basepoint_toSP]
  rfl

/-- **The retained evaluation after `theta`** is the evaluation `evS` after the circle quotient. -/
lemma evalSimplicial_theta (X : PointedSSet.{0}) :
    (theta X ▷ (Δ[1] : SSet.{0})) ≫ TwoSidedNerveBarComparison.evalSimplicial (PointedSSet.toSimplicialPointed.obj X) =
      (((ihom PointedSSet.circle).obj X).right ◁ SSet.S1.quotient) ≫ evS PointedSSet.circle X := by
  ext n ⟨φ, a⟩
  change (φ : (PointedSSet.basedMaps PointedSSet.circle X).obj n).1.app n (𝟙 n)
      (circleIsoSSet.inv.app n (StableAdams.GammaSpaceHomotopyTheory.CircleQuotient.quot.app n a)) =
    ((ihom.ev PointedSSet.circle).app X).right.app n (PointedSSet.smashMk (SSet.S1.quotient.app n a) φ)
  rw [PointedSSet.ihom_ev_app_right_app_smashMk, ← quot_circleIsoSSet_inv]
  rfl

lemma angle_symm_coe (t : I) :
    angle.symm ((t : ℝ) : Circ) = SSet.toTop.map SSet.S1.quotient (StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo t) := by
  rw [Homeomorph.symm_apply_eq, angle_quotient]

/-- **The realized circle loop is the retained Kan loop evaluation after `theta`.** -/
theorem kanLoopEval_theta (X : PointedSSet.{0}) (z : |((ihom PointedSSet.circle).obj X).right|)
    (t : I) :
    (TwoSidedNerveBarComparison.kanLoopEval (PointedSSet.toSimplicialPointed.obj X) (SSet.toTop.map (theta X) z) t :
      |X.right|) = circLoop X z t := by
  rw [TwoSidedNerveBarComparison.kanLoopEval_apply, productHomeoOfCompact_symm_apply, evLoop_apply, realEv_apply,
    angle_symm_coe]
  have e1 : ((SSet.toTop.map (theta X) z, StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo t) : _ × _) =
      Prod.map (SSet.toTop.map (theta X)) (SSet.toTop.map (𝟙 _))
        (z, StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo t) := by simp
  have e2 : ((z, SSet.toTop.map SSet.S1.quotient (StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo t)) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map SSet.S1.quotient)
        (z, StableAdams.GammaSpaceHomotopyTheory.Spectrum.intervalHomeo t) := by simp
  rw [e1, e2, coordEquiv_symm_naturality, coordEquiv_symm_naturality,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, tensorHom_id, id_tensorHom, evalSimplicial_theta]
  rfl

/-- Loop maps over equal basepoints that agree pointwise have the same weak-equivalence status. -/
lemma weak_of_pointwise {W Y : Type} [TopologicalSpace W] [TopologicalSpace Y] {a b : Y} (h : a = b)
    (f : C(W, Path a a)) (g : C(W, Path b b)) (hfg : ∀ z t, g z t = f z t)
    (hf : IsWeakHomotopyEquivalence f) : IsWeakHomotopyEquivalence g := by
  subst h
  have e : g = f := by ext z t; exact hfg z t
  rw [e]; exact hf

instance isIso_theta (X : PointedSSet.{0}) : IsIso (theta X) :=
  ⟨⟨thetaInv X, theta_thetaInv X, thetaInv_theta X⟩⟩

/-- **The circle evaluation loop is a weak homotopy equivalence** for Kan `X`. -/
theorem isWeakHomotopyEquivalence_circLoop (X : PointedSSet.{0}) [SSet.KanComplex X.right] :
    IsWeakHomotopyEquivalence (circLoop X) := by
  have : SSet.KanComplex (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.obj (PointedSSet.toSimplicialPointed.obj X)) :=
    inferInstanceAs (SSet.KanComplex X.right)
  exact weak_of_pointwise (realBase_toSP X)
    ((TwoSidedNerveBarComparison.kanLoopEval (PointedSSet.toSimplicialPointed.obj X)).comp (SSet.toTop.map (theta X)).hom)
    (circLoop X) (fun z t => (kanLoopEval_theta X z t).symm)
    ((TwoSidedNerveBarComparison.isWeakHomotopyEquivalence_kanLoopEval _).comp
      (SSetW.isWeakEquivalence_of_isIso (theta X)))

/-- A weak homotopy equivalence induces bijections on every positive `hgMap`. -/
lemma hgMap_bijective_of_weak {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {g : C(X, Y)}
    (hw : IsWeakHomotopyEquivalence g) {x : X} {y : Y} (hg : g x = y) (n : ℕ) :
    Function.Bijective (hgMap (N := Fin (n + 1)) g hg) := by
  subst hg
  have e : hgMap (N := Fin (n + 1)) g rfl = homotopyGroupMap (Fin (n + 1)) g x := by
    funext a; induction a using Quotient.inductionOn with | h p => rfl
  rw [e]; exact hw.2 n x

/-- **`A_*⁻¹ D_* = (·)^s`** on every `π_{k+1}(|Map_*(C, X)|)`, for Kan `X`, given that
`|Map_*(a_s, X)|` is a weak homotopy equivalence (the circle-loop injectivity is proved here). -/
theorem dPoly_pre_eq_aPoly_pre_pow (s : ℕ) (hs : 0 < s) (X : PointedSSet.{0}) [SSet.KanComplex X.right]
    (hA : IsWeakHomotopyEquivalence (preC (aPoly s hs) X)) (k : ℕ)
    (a : HomotopyGroup (Fin (k + 1)) |((ihom PointedSSet.circle).obj X).right| (rbase _)) :
    hgMap (preC (dPoly s hs) X) (preC_base _ _) a =
      hgMap (preC (aPoly s hs) X) (preC_base _ _) (a ^ s) :=
  dPoly_eq_aPoly_pow s hs X k (hgMap_bijective_of_weak hA _ k)
    (hgMap_bijective_of_weak (isWeakHomotopyEquivalence_circLoop X) _ k).1 a

end

end StableAdams.ConnectiveComplexKTheory.SymStab
