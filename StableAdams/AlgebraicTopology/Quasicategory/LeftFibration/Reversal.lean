module

public import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.RightKan

@[expose] public section

/-!
# The ordinal-reversal adapter for horn lifting

Reversal `X ↦ Xᵒᵖ` is an involutive autoequivalence of simplicial sets with `Δ[n]ᵒᵖ ≅ Δ[n]`, under
which the horn inclusion `Λ^i[n] ↪ Δ[n]` corresponds to `Λ^{n - i}[n] ↪ Δ[n]`. Lifting properties
transport along it; hence right and left horn lifting are exchanged and inner horn lifting is
preserved.
-/

open CategoryTheory Simplicial Limits MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open SSet SSet.modelCategoryQuillen

/-- **Lifting properties transport along reversal.** -/
lemma hasLiftingProperty_op_iff {A B X Y : SSet.{u}} (i : A ⟶ B) (p : X ⟶ Y) :
    HasLiftingProperty (opFunctor.map i) (opFunctor.map p) ↔ HasLiftingProperty i p := by
  refine (opEquivalence.toAdjunction.hasLiftingProperty_iff i (opFunctor.map p)).trans ?_
  exact HasLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk (opFunctorCompOpFunctorIso.app X) (opFunctorCompOpFunctorIso.app Y)
      (opFunctorCompOpFunctorIso.hom.naturality p).symm)

/-- The reversed horn, as a map into `Δ[n]`. -/
noncomputable def hornOpLift (n : ℕ) (i : Fin (n + 1)) :
    ((Λ[n, i] : SSet.{u}) : SSet.{u}).op ⟶ (Λ[n, i.rev] : SSet.{u}) :=
  Subcomplex.lift (opFunctor.map Λ[n, i].ι ≫ (stdSimplex.opIso ⦋n⦌).hom) (by
    rintro U _ ⟨x, rfl⟩
    rw [← op_horn]
    change ((stdSimplex.opIso ⦋n⦌).inv.app U ((stdSimplex.opIso ⦋n⦌).hom.app U
      ((opFunctor.map Λ[n, i].ι).app U x))) ∈ Λ[n, i].op.obj U
    rw [← NatTrans.comp_app_apply, Iso.hom_inv_id, NatTrans.id_app, types_id_apply]
    exact x.2)

instance (n : ℕ) (i : Fin (n + 1)) : IsIso (hornOpLift.{u} n i) := by
  have : ∀ U, IsIso ((hornOpLift.{u} n i).app U) := fun U => by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => ?_, fun z => ?_⟩
    · have h' := congrArg (fun w => ((stdSimplex.opIso ⦋n⦌).inv.app U w.1)) h
      simp only at h'
      change (stdSimplex.opIso ⦋n⦌).inv.app U ((stdSimplex.opIso ⦋n⦌).hom.app U _) =
        (stdSimplex.opIso ⦋n⦌).inv.app U ((stdSimplex.opIso ⦋n⦌).hom.app U _) at h'
      rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, Iso.hom_inv_id] at h'
      exact Subtype.ext h'
    · have hz : (stdSimplex.opIso ⦋n⦌).inv.app U z.1 ∈ Λ[n, i].op.obj U := by
        have hz' : z.1 ∈ (Λ[n, i].op.preimage (stdSimplex.opIso.{u} ⦋n⦌).inv).obj U := by
          rw [op_horn]; exact z.2
        exact hz'
      refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
      change (stdSimplex.opIso ⦋n⦌).hom.app U ((stdSimplex.opIso ⦋n⦌).inv.app U z.1) = z.1
      rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app, types_id_apply]
  exact NatIso.isIso_of_isIso_app _

/-- **Reversal sends `Λ^i[n] ↪ Δ[n]` to `Λ^{n - i}[n] ↪ Δ[n]`.** -/
noncomputable def hornOpArrowIso (n : ℕ) (i : Fin (n + 1)) :
    Arrow.mk (opFunctor.map Λ[n, i].ι) ≅ Arrow.mk (horn.{u} n i.rev).ι :=
  Arrow.isoMk (asIso (hornOpLift.{u} n i)) (stdSimplex.opIso ⦋n⦌) rfl

/-- **Horn lifting under reversal**: `Λ^i[n] ↪ Δ[n]` lifts against `pᵒᵖ` iff `Λ^{n - i}[n] ↪ Δ[n]`
lifts against `p`. -/
lemma hasLiftingProperty_horn_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) (n : ℕ) (i : Fin (n + 1)) :
    HasLiftingProperty Λ[n, i].ι (opFunctor.map p) ↔ HasLiftingProperty Λ[n, i.rev].ι p := by
  exact (opEquivalence.toAdjunction.hasLiftingProperty_iff Λ[n, i].ι p).symm.trans
    (HasLiftingProperty.iff_of_arrow_iso_left (hornOpArrowIso n i) p)

/-! ### Left horns and left fibrations -/

/-- The left horn inclusions `Λ^i[n] ↪ Δ[n]`, `n ≥ 1`, `0 ≤ i < n`. -/
inductive leftHornInclusions : MorphismProperty SSet.{u} where
  | intro {n : ℕ} (i : Fin (n + 2)) (h : i < Fin.last (n + 1)) : leftHornInclusions Λ[n + 1, i].ι

/-- Left fibrations: the right lifting class of the left horns. -/
def leftFibrations : MorphismProperty SSet.{u} := leftHornInclusions.rlp

lemma rev_pos_iff {n : ℕ} (i : Fin (n + 2)) : 0 < i.rev ↔ i < Fin.last (n + 1) := by
  rw [Fin.lt_def, Fin.lt_def]
  simp only [Fin.val_rev, Fin.val_zero, Fin.val_last]
  omega

/-- **Reversal exchanges right and left fibrations.** -/
lemma rightFibrations_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    rightFibrations (opFunctor.map p) ↔ leftFibrations p := by
  constructor
  · rintro hp _ _ _ ⟨i, hi⟩
    have := (hasLiftingProperty_horn_op_iff p _ i.rev).1
      (hp _ (rightHornInclusions.intro i.rev ((rev_pos_iff i).2 hi)))
    rwa [Fin.rev_rev] at this
  · rintro hp _ _ _ ⟨i, hi⟩
    exact (hasLiftingProperty_horn_op_iff p _ i).2
      (hp _ (leftHornInclusions.intro i.rev (by rw [← rev_pos_iff, Fin.rev_rev]; exact hi)))

lemma leftFibrations_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    leftFibrations (opFunctor.map p) ↔ rightFibrations p := by
  constructor
  · rintro hp _ _ _ ⟨i, hi⟩
    have := (hasLiftingProperty_horn_op_iff p _ i.rev).1
      (hp _ (leftHornInclusions.intro i.rev (by rw [← rev_pos_iff, Fin.rev_rev]; exact hi)))
    rwa [Fin.rev_rev] at this
  · rintro hp _ _ _ ⟨i, hi⟩
    exact (hasLiftingProperty_horn_op_iff p _ i).2
      (hp _ (rightHornInclusions.intro i.rev ((rev_pos_iff i).2 hi)))

lemma rev_lt_last_iff {n : ℕ} (i : Fin (n + 2)) : i.rev < Fin.last (n + 1) ↔ 0 < i := by
  rw [← rev_pos_iff, Fin.rev_rev]

/-- **Reversal preserves inner fibrations.** -/
lemma innerFibrations_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    innerFibrations (opFunctor.map p) ↔ innerFibrations p := by
  constructor
  · rintro hp _ _ _ ⟨i, h0, hn⟩
    have := (hasLiftingProperty_horn_op_iff p _ i.rev).1
      (hp _ ⟨i.rev, (rev_pos_iff i).2 hn, (rev_lt_last_iff i).2 h0⟩)
    rwa [Fin.rev_rev] at this
  · rintro hp _ _ _ ⟨i, h0, hn⟩
    exact (hasLiftingProperty_horn_op_iff p _ i).2
      (hp _ ⟨i.rev, (rev_pos_iff i).2 hn, (rev_lt_last_iff i).2 h0⟩)

/-! ### Kan complexes under reversal -/

/-- The reversal of the terminal simplicial set is terminal. -/
noncomputable def isTerminal_op_terminal : IsTerminal (opFunctor.obj (⊤_ SSet.{u})) :=
  IsTerminal.ofUniqueHom (fun Y => (opFunctorCompOpFunctorIso.app Y).inv ≫ opFunctor.map (terminal.from _))
    (fun _ _ => opEquivalence.functor.map_injective
      ((cancel_mono (opFunctorCompOpFunctorIso.app (⊤_ SSet.{u})).hom).1 (terminal.hom_ext _ _)))

lemma hasLiftingProperty_terminal_op_iff {A B X : SSet.{u}} (i : A ⟶ B) :
    HasLiftingProperty i (terminal.from (opFunctor.obj X)) ↔ HasLiftingProperty i (opFunctor.map (terminal.from X)) :=
  HasLiftingProperty.iff_of_arrow_iso_right i
    (Arrow.isoMk (Iso.refl _) (terminalIsTerminal.uniqueUpToIso isTerminal_op_terminal)
      (isTerminal_op_terminal.hom_ext _ _))

open HomotopicalAlgebra modelCategoryQuillen in
lemma fibration_iff_horns {X Y : SSet.{u}} (p : X ⟶ Y) :
    Fibration p ↔ ∀ (n : ℕ) (k : Fin (n + 2)), HasLiftingProperty Λ[n + 1, k].ι p := by
  rw [fibration_iff]
  constructor
  · intro h n k
    exact h _ (by simp only [J, MorphismProperty.iSup_iff]; exact ⟨n, ⟨k⟩⟩)
  · intro h _ _ _ hf
    simp only [J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨k⟩⟩ := hf
    exact h n k

open HomotopicalAlgebra in
/-- **Reversal preserves Kan fibrations.** -/
lemma fibration_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) : Fibration (opFunctor.map p) ↔ Fibration p := by
  rw [fibration_iff_horns, fibration_iff_horns]
  refine ⟨fun h n k => ?_, fun h n k => (hasLiftingProperty_horn_op_iff p _ k).2 (h n k.rev)⟩
  have := (hasLiftingProperty_horn_op_iff p _ k.rev).1 (h n k.rev)
  rwa [Fin.rev_rev] at this

open HomotopicalAlgebra in
/-- **Reversal preserves Kan complexes.** -/
lemma kanComplex_op_iff (X : SSet.{u}) : KanComplex (opFunctor.obj X) ↔ KanComplex X := by
  change Fibration (terminal.from _) ↔ Fibration (terminal.from _)
  rw [fibration_iff_horns, fibration_iff_horns]
  simp only [hasLiftingProperty_terminal_op_iff]
  refine ⟨fun h n k => ?_, fun h n k => (hasLiftingProperty_horn_op_iff _ _ k).2 (h n k.rev)⟩
  have := (hasLiftingProperty_horn_op_iff (terminal.from X) _ k.rev).1 (h n k.rev)
  rwa [Fin.rev_rev] at this

/-! ### Left Kan objects -/

/-- **A simplicial set lifting all left horns is a Kan complex.** -/
theorem kanComplex_of_leftKan {Z : SSet.{u}} (hZ : leftFibrations (terminal.from Z)) : KanComplex Z := by
  have h : RightKan (opFunctor.obj Z) := by
    rintro _ _ _ ⟨i, hi⟩
    rw [hasLiftingProperty_terminal_op_iff]
    exact (rightFibrations_op_iff (terminal.from Z)).2 hZ _ (rightHornInclusions.intro i hi)
  exact (kanComplex_op_iff Z).1 (kanComplex_of_rightKan h)

open HomotopicalAlgebra in
/-- **A left fibration between Kan complexes is a Kan fibration.** -/
theorem fibration_of_leftFibration {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    [KanComplex X] [KanComplex Y] : Fibration p := by
  have : KanComplex (opFunctor.obj X) := (kanComplex_op_iff X).2 inferInstance
  have : KanComplex (opFunctor.obj Y) := (kanComplex_op_iff Y).2 inferInstance
  exact (fibration_op_iff p).1 (fibration_of_rightFibration _ ((rightFibrations_op_iff p).2 hp))

end StableAdams.SectionedFibrationClassification
