module

public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.KSpaceGrading
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category
public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.GradedGammaSpace
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Rigid sections on the k-native graded May Γ-space of continuous fixed-smash action data

For continuous fixed-smash action data `P` (no separation, HEP, unit, cofibration or inversion hypothesis), the graded
special May Γ-space `mayGradedK P` carries rigid sections:

* `rigSec P n I := rigidSingDiagram P I`, `S ↦ diag Sing N 𝓜_I^S(𝐧)`, the forward rigid diagram (direct
  forward-record resets, every comparison and arrow label kept);
* `mayEmb P n I S := rigidEmb ≫ fiberIso⁻¹` into the actual grade-`I` fiber; monic (split by `rigidProj`), compatible with
  inclusions, an isomorphism at full support;
* `mayLift P d I U := sdiag(d^* : 𝓜_I^U(𝐦) → 𝓜_{d I}^{d_I U}(𝐧))`, the restricted forward reindexing, with the
  embedding square (`mayLift_emb`), raising (forced, `raise_of_emb`) and lowering (`mayLift_lower`) squares;
* **`mayRigSK P : RigS (mayGradedK P)`** and the bundled `mayRigSObjK P : RigSObj`.

These are the constructions for `GradedTPC` with the same formulas, for arbitrary `FixedSmashData` in any universe.
-/

open CategoryTheory Opposite StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.SectionedFibrationClassification.InversePair StableAdams.GammaSpaceHomotopyTheory
  StableAdams.ConnectiveComplexKTheory.ForwardMay StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.MayGamma

variable (P : FixedSmashData.{u})

/-! ### The forward rigid data -/

/-- The forward rigid diagram in grade `I`. -/
abbrev rigSec (n : ℕ) (I : Vec n) : RS n ⥤ SSet.{u} :=
  rigidSingDiagram P (toNG I)

/-- The rigid retraction `U ↠ V` is the embedding followed by the lowering projection. -/
theorem map_retr_eq {A : Type} [DecidableEq A] [Fintype A] {a₀ : A} {Q : FixedSmashData.{u}} {J : NatGrade A a₀}
    {U V : RigidSubset A a₀} (h : V.carrier ⊆ U.carrier) :
    (rigidSingDiagram Q J).map (retr h) = rigidEmb Q J U ≫ rigidProj Q J V := by
  change sdiag.map (rigMap Q J (retr h)).nerveMap =
    sdiag.map (inclFwd Q J U).nerveMap ≫ sdiag.map (lowerFwd Q J V).nerveMap
  exact (sdiag_comp_eq_one _ _ _ (kfext (fun a => Subtype.ext rfl) fun f => Subtype.ext rfl)).symm

/-- The embeddings into the actual May fiber. -/
def mayEmb (n : ℕ) (I : Vec n) (S : RS n) : (rigSec P n I).obj S ⟶ (mayGradedK P).fiber n I :=
  rigidEmb P _ S ≫ (fiberIso P I).inv

/-- The lifts. -/
def mayLift {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    (rigSec P m I).obj U ⟶ (rigSec P n (MonoidGamma.push d I)).obj (imageRS d I U) :=
  sdiag.map (reindexFwdK P (toNG I) d.toFun 0 U).nerveMap

theorem mono_mayEmb (n : ℕ) (I : Vec n) (S : RS n) : Mono (mayEmb P n I S) := by
  unfold mayEmb; infer_instance

theorem mayEmb_incl (n : ℕ) (I : Vec n) {S T : RS n} (h : S.carrier ⊆ T.carrier) :
    (rigSec P n I).map (incl h) ≫ mayEmb P n I T = mayEmb P n I S := by
  unfold mayEmb
  rw [← Category.assoc, rigidEmb_incl]

theorem isIso_mayEmb_full (n : ℕ) (I : Vec n) : IsIso (mayEmb P n I (fullRS n)) := by
  have : IsIso (rigidEmb P (toNG I) (fullRS n)) :=
    isIso_rigidEmb_top (P := P) (I := toNG I)
  unfold mayEmb; infer_instance

theorem mayLift_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m) :
    mayLift P d I U ≫ mayEmb P n _ (imageRS d I U) =
      mayEmb P m I U ≫ (mayGradedK P).fiberAct d I := by
  have e1 := reindex_rigidEmb (P := P) (I := toNG I) d.toFun 0 U
  have e2 := fiberIso_inv_act (P := P) d I
  unfold mayEmb mayLift
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (fiberIso P (MonoidGamma.push d I)).inv) e1).trans
    ((Category.assoc _ _ _).trans ((congrArg (rigidEmb P (toNG I) U ≫ ·) e2.symm).trans
      (Category.assoc _ _ _).symm)))

theorem mayLift_lower {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) {U V : RS m}
    (h : V.carrier ⊆ U.carrier) :
    (rigSec P m I).map (retr h) ≫ mayLift P d I V =
      mayLift P d I U ≫ (rigSec P n _).map (retr (rigidImage_mono h)) := by
  have r1 := map_retr_eq (Q := P) (J := toNG I) h
  have r2 := map_retr_eq (Q := P) (J := toNG (MonoidGamma.push d I))
    (U := imageRS d I U) (V := imageRS d I V) (rigidImage_mono h)
  have e1 := reindex_lower_sing (P := P) (I := toNG I) d.toFun 0 V
  have e2 := reindex_rigidEmb (P := P) (I := toNG I) d.toFun 0 U
  unfold mayLift rigSec
  refine (congrArg (· ≫ _) r1).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (rigidEmb P (toNG I) U ≫ ·) e1).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ rigidProj P (toNG (MonoidGamma.push d I)) (imageRS d I V)) e2.symm).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r2.symm)

/-- **The rigid sections of the graded special May Γ-space.** -/
def mayRigSK : RigS (mayGradedK P) where
  sec := rigSec P
  emb := mayEmb P
  mono_emb := mono_mayEmb P
  emb_incl := mayEmb_incl P
  full := isIso_mayEmb_full P
  lift := mayLift P
  lift_emb := mayLift_emb P
  lift_raise := @fun _ _ d I _ _ h =>
    GammaSpaceRigidSections.RigS.raise_of_emb _ _ (mono_mayEmb P) (mayEmb_incl P) _ (mayLift_emb P) d I h
  lift_lower := @fun _ _ d I _ _ h => mayLift_lower P d I h

/-- The bundled object of `RigS`. -/
def mayRigSObjK : RigSObj.{u} := ⟨mayGradedK P, mayRigSK P⟩


end StableAdams.ConnectiveComplexKTheory.MayGamma
