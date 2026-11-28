module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.GradeFiber
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid sections on the graded May Γ-space

For `P : GradedTPC.{0}` with constant-grade symmetry (`hC`) and pointed labels (`hpt`), the graded special May Γ-space
`mayGraded P` carries rigid sections. With `P' = toFixedSmash hC hpt`:

* `sec n I := rigidSingDiagram P' I`, `S ↦ diag Sing N 𝓜_I^S(𝐧)`, the functor on the rigid category `R(n)`;
* `emb n I S := rigidEmb ≫ fiberIso⁻¹`. It lands in the actual fiber `E_I(𝐧)` of the May Γ-space through the
  identification `fiberIso`;
* `lift d I U := sdiag(d^* : 𝓜_I^U(𝐦) → 𝓜_{d I}^{d_I U}(𝐧))`, the restricted forward reindexing.

The clauses:

* monic embeddings: `rigidEmb` is split by `rigidProj`;
* `emb_incl`: `rigidEmb_incl`;
* full support: `isIso_rigidEmb_top`;
* `lift_emb`: `reindex_rigidEmb` together with `fiberIso_inv_act`;
* `lift_raise`: forced by `emb_incl`, `lift_emb` and mono cancellation (`raise_of_emb`);
* `lift_lower`: the lowering square. The retraction `U ↠ V` is `ι_U ≫ r_V` (`map_retr_eq`). Then use the
  `reindex_lower_sing`, and the inclusion `d_I(V) ⊆ d_I(U)` is retained in the retraction `retr (rigidImage_mono h)`.

`mayRigSObj hC hpt : RigSObj` bundles the result.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.ForwardMay

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-! ### Generic: raising is forced -/

namespace RigS

universe u

variable {G : GradedGamma.{u}}

/-- In any rigid-section data with monic embeddings, `emb_incl` and `lift_emb` force the raising square. -/
theorem raise_of_emb (sec : ∀ (n : ℕ) (I : Vec n), RS n ⥤ SSet.{u})
    (emb : ∀ (n : ℕ) (I : Vec n) (S : RS n), (sec n I).obj S ⟶ G.fiber n I)
    (mono_emb : ∀ n I S, Mono (emb n I S))
    (emb_incl : ∀ (n : ℕ) (I : Vec n) {S T : RS n} (h : S.carrier ⊆ T.carrier),
      (sec n I).map (incl h) ≫ emb n I T = emb n I S)
    (lift : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
      (sec m I).obj U ⟶ (sec n (MonoidGamma.push d I)).obj (imageRS d I U))
    (lift_emb : ∀ {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m),
      lift d I U ≫ emb n _ (imageRS d I U) = emb m I U ≫ G.fiberAct d I)
    {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U V : RS m} (h : U.carrier ⊆ V.carrier) :
    (sec m I).map (incl h) ≫ lift d I V = lift d I U ≫ (sec n _).map (incl (rigidImage_mono h)) := by
  haveI := mono_emb n (MonoidGamma.push d I) (imageRS d I V)
  rw [← cancel_mono (emb n _ (imageRS d I V)), Category.assoc, lift_emb, ← Category.assoc, emb_incl,
    Category.assoc]
  exact (lift_emb d I U).symm.trans (congrArg (lift d I U ≫ ·) (emb_incl n _ _).symm)

end RigS

variable {P : GradedTPC.{0}} (hC : P.ConstantSymmetry) (hpt : StableAdams.ConnectiveComplexKTheory.Graded.PointedLabels P)

/-! ### The forward rigid data -/

/-- The forward rigid diagram in grade `I`. -/
abbrev fwdSec (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{0} :=
  rigidSingDiagram (P' hC hpt) (toNG I)

/-- The rigid retraction `U ↠ V` is the embedding followed by the lowering projection. -/
theorem map_retr_eq {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {Q : FixedSmashData.{0}} {J : NatGrade A a₀}
    {U V : RigidSubset A a₀} (h : V.carrier ⊆ U.carrier) :
    (rigidSingDiagram Q J).map (retr h) = rigidEmb Q J U ≫ rigidProj Q J V := by
  change sdiag.map (rigMap Q J (retr h)).nerveMap =
    sdiag.map (inclFwd Q J U).nerveMap ≫ sdiag.map (lowerFwd Q J V).nerveMap
  exact (sdiag_comp_eq_one _ _ _ (kfext (fun a => Subtype.ext rfl) fun f => Subtype.ext rfl)).symm

/-- The embeddings into the actual May fiber. -/
def mayEmb (n : ℕ) (I : Vec n) (S : RS n) : (fwdSec hC hpt n I).obj S ⟶ (mayGraded P).fiber n I :=
  rigidEmb (P' hC hpt) _ S ≫ (fiberIso P hC hpt I).inv

/-- The lifts. -/
def mayLift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (fwdSec hC hpt m I).obj U ⟶ (fwdSec hC hpt n (MonoidGamma.push d I)).obj (imageRS d I U) :=
  sdiag.map (reindexFwdK (P' hC hpt) (toNG I) d.toFun 0 U).nerveMap

theorem mono_mayEmb (n : ℕ) (I : Vec n) (S : RS n) : Mono (mayEmb hC hpt n I S) := by
  unfold mayEmb; infer_instance

theorem mayEmb_incl (n : ℕ) (I : Vec n) {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (fwdSec hC hpt n I).map (incl h) ≫ mayEmb hC hpt n I T = mayEmb hC hpt n I S := by
  unfold mayEmb
  rw [← Category.assoc, rigidEmb_incl]

theorem isIso_mayEmb_full (n : ℕ) (I : Vec n) : IsIso (mayEmb hC hpt n I (fullRS n)) := by
  have : IsIso (rigidEmb (P' hC hpt) (toNG I) (fullRS n)) :=
    isIso_rigidEmb_top (P := P' hC hpt) (I := toNG I)
  unfold mayEmb; infer_instance

theorem mayLift_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    mayLift hC hpt d I U ≫ mayEmb hC hpt n _ (imageRS d I U) =
      mayEmb hC hpt m I U ≫ (mayGraded P).fiberAct d I := by
  have e1 := reindex_rigidEmb (P := P' hC hpt) (I := toNG I) d.toFun 0 U
  have e2 := fiberIso_inv_act hC hpt d I
  unfold mayEmb mayLift
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIso P hC hpt (MonoidGamma.push d I)).inv) e1).trans
    ((Category.assoc _ _ _).trans ((congrArg (rigidEmb (P' hC hpt) (toNG I) U ≫ ·) e2.symm).trans
      (Category.assoc _ _ _).symm)))

theorem mayLift_lower {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U V : RS m}
    (h : V.carrier ⊆ U.carrier) :
    (fwdSec hC hpt m I).map (retr h) ≫ mayLift hC hpt d I V =
      mayLift hC hpt d I U ≫ (fwdSec hC hpt n _).map (retr (rigidImage_mono h)) := by
  have r1 := map_retr_eq (Q := P' hC hpt) (J := toNG I) h
  have r2 := map_retr_eq (Q := P' hC hpt) (J := toNG (MonoidGamma.push d I))
    (U := imageRS d I U) (V := imageRS d I V) (rigidImage_mono h)
  have e1 := reindex_lower_sing (P := P' hC hpt) (I := toNG I) d.toFun 0 V
  have e2 := reindex_rigidEmb (P := P' hC hpt) (I := toNG I) d.toFun 0 U
  unfold mayLift fwdSec
  refine (congrArg (· ≫ _) r1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (rigidEmb (P' hC hpt) (toNG I) U ≫ ·) e1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ rigidProj (P' hC hpt) (toNG (MonoidGamma.push d I)) (imageRS d I V)) e2.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r2.symm)

/-- **The rigid sections of the graded special May Γ-space.** -/
def mayRigS : RigS (mayGraded P) where
  sec := fwdSec hC hpt
  emb := mayEmb hC hpt
  mono_emb := mono_mayEmb hC hpt
  emb_incl := mayEmb_incl hC hpt
  full := isIso_mayEmb_full hC hpt
  lift := mayLift hC hpt
  lift_emb := mayLift_emb hC hpt
  lift_raise := @fun _ _ d I _ _ h =>
    RigS.raise_of_emb _ _ (mono_mayEmb hC hpt) (mayEmb_incl hC hpt) _ (mayLift_emb hC hpt) d I h
  lift_lower := @fun _ _ d I _ _ h => mayLift_lower hC hpt d I h

/-- The bundled object of `RigS`. -/
def mayRigSObj : RigSObj.{0} := ⟨mayGraded P, mayRigS hC hpt⟩

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
