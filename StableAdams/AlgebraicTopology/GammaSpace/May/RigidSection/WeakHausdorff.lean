module

public import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.Basic
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak Hausdorffness of the rigid coordinate spaces from the May spaces

The coordinate retraction `resetMayF` (and the reset bridge `resetMayF_obMap`) carries the
hypotheses `hWY : IsWeakHausdorff (YP P n I)` and `hWM : IsWeakHausdorff (MP P n I)`. For every graded
topological permutative category `P` with value-unit inversion `hV` they are consequences of the
weak Hausdorffness of the May object and arrow spaces (`isWeakHausdorff_mayTop`,
`isWeakHausdorff_mayArrTop`, from `P.whOb`, `P.whMor`):

* `isWeakHausdorff_of_injective`: weak Hausdorffness pulls back along continuous injections;
* **`whYP hV`**: `YP P n I = V_I ×_k G_I^+` injects continuously into `Ob 𝓜(P)` (summand inclusion
  followed by the inverse coordinate homeomorphism);
* **`whMP hV`**: `MP P n I = G^I ×_k G_I^+` injects continuously into `Mor 𝓜(P)` at the basepoint
  object `(∗, 1)`.

No Hausdorffness of the realized spaces is assumed.
-/

noncomputable section

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC Topology

namespace StableAdams.ConnectiveComplexKTheory.ForwardMay

universe u

/-- Weak Hausdorffness pulls back along continuous injections. -/
theorem isWeakHausdorff_of_injective {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (hY : IsWeakHausdorff Y) {j : X → Y} (hj : Continuous j) (hinj : Function.Injective j) :
    IsWeakHausdorff X := fun K f => by
  have h := hY K ⟨j ∘ f, hj.comp f.continuous⟩
  have : Set.range f = j ⁻¹' Set.range (j ∘ f) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rintro ⟨k, hk⟩; exact ⟨k, hinj hk⟩
  rw [this]
  exact h.preimage hj

variable (P : GradedTPC.{0}) (n : ℕ) (I : {t : Fin (n + 1) // t ≠ 0} → ℕ)
  (hV : ∀ (f : {t : Fin (n + 1) // t ≠ 0} → ℕ) (T : HigherSubsets n),
    ValueUnitInversion (P.G (gradeSum (extGrade f) T.1)))

/-- The coordinate object of `(v, h) ∈ YP`. -/
def yObj (y : StableAdams.ConnectiveComplexKTheory.Graded.YP P n I) : MayTop P.toContPermCat (Fin (n + 1)) 0 :=
  (P.gradedObHomeomorph n hV).symm ⟨I, y⟩

theorem continuous_yObj : Continuous (yObj P n I hV) :=
  (P.gradedObHomeomorph n hV).symm.continuous.comp continuous_sigmaMk

theorem yObj_injective : Function.Injective (yObj P n I hV) := fun y y' h => by
  have := congrArg (P.gradedObHomeomorph n hV) h
  simp only [yObj, Homeomorph.apply_symm_apply] at this
  exact eq_of_heq (Sigma.mk.inj_iff.1 this).2

include hV in
/-- **`hWY` holds for every graded model with value-unit inversion.** -/
theorem whYP : IsWeakHausdorff (StableAdams.ConnectiveComplexKTheory.Graded.YP P n I) :=
  isWeakHausdorff_of_injective (isWeakHausdorff_mayTop (P := P.toContPermCat))
    (continuous_yObj P n I hV) (yObj_injective P n I hV)

/-- The basepoint coordinates `(∗, 1)`. -/
def y₀ : StableAdams.ConnectiveComplexKTheory.Graded.YP P n I :=
  ((show KPi fun t => P.X (I t) from fun t => P.pt (I t)),
    (show GPlus P.G (extGrade I) from fun _ => 1))

/-- The arrow with source coordinates `(∗, 1)` and labels `m`. -/
def mArr (m : StableAdams.ConnectiveComplexKTheory.Graded.MP P n I) : MayArrTop P.toContPermCat (Fin (n + 1)) 0 :=
  (P.gradedMorHomeomorph n hV).symm ⟨I, show P.MorPiece I from (y₀ P n I, m)⟩

theorem continuous_mArr : Continuous (mArr P n I hV) := by
  refine (P.gradedMorHomeomorph n hV).symm.continuous.comp (continuous_sigmaMk.comp ?_)
  exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (StableAdams.ConnectiveComplexKTheory.Graded.MP P n I)
    (StableAdams.ConnectiveComplexKTheory.Graded.YP P n I × StableAdams.ConnectiveComplexKTheory.Graded.MP P n I) _).1
      (continuous_const.prodMk continuous_id)

theorem mArr_injective : Function.Injective (mArr P n I hV) := fun m m' h => by
  have := congrArg (P.gradedMorHomeomorph n hV) h
  simp only [mArr, Homeomorph.apply_symm_apply] at this
  have h2 := eq_of_heq (Sigma.mk.inj_iff.1 this).2
  exact congrArg (fun q : P.MorPiece I => (show _ × _ from q).2) h2

include hV in
/-- **`hWM` holds for every graded model with value-unit inversion.** -/
theorem whMP : IsWeakHausdorff (StableAdams.ConnectiveComplexKTheory.Graded.MP P n I) :=
  isWeakHausdorff_of_injective (isWeakHausdorff_mayArrTop (P := P.toContPermCat))
    (continuous_mArr P n I hV) (mArr_injective P n I hV)

end StableAdams.ConnectiveComplexKTheory.ForwardMay
