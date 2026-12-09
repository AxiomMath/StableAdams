module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.TruncatedCechRefinement
import Mathlib.Tactic.Lemma
import StableAdams.CategoryTheory.Sites.Hypercover.BaseChange
import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCover.CechNerveHypercover
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The displayed Artin splitting statement and its rigid-cover form

`ArtinCechSplitting X` is a Čech splitting property for arbitrary étale surjections `p : U ⟶ X`:
every étale surjection onto a term of the Čech nerve of `p` is refined by the corresponding term
of the Čech nerve of an étale surjection `p' : U' ⟶ X` mapping to `p`. The statement is expected
from M. Artin, *On the joins of Hensel rings* (1971), under `CompactSpace X` and "every finite
subset of `X` lies in an affine open"; those hypotheses are not part of the predicate. It is
consistent with the proof of arXiv 2004.05468, Thm. 7.16. In this file it is a hypothesis.

* `isPHyper_cechOver_of`: the Čech nerve of an étale surjection is an étale hypercovering.
* `exists_rigid_refinement`: every étale surjection over a locally noetherian `X` is refined by
  the total map of a rigid cover, using `RigidHypercover.exists_pointed_hom_of_etale`.
* **`artinSplit_of_artinCechSplitting`**: the displayed form implies the rigid-cover form
  `ArtinSplit`.
* **`truncCechRefine_of_artinCechSplitting`**: hence it implies `TruncCechRefine Ω X n` for
  all `n`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial
open StableAdams.EtaleHomotopyType.HomRestriction Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable (X : Scheme.{u})

/-- **The displayed Artin splitting property** of `X`, for arbitrary étale surjections. -/
def ArtinCechSplitting : Prop :=
  ∀ (n : ℕ) {U : Scheme.{u}} (p : U ⟶ X) [Etale p] [Surjective p] {V : Scheme.{u}}
    (q : V ⟶ (Arrow.mk p).cechNerve.obj (op ⦋n⦌)) [Etale q] [Surjective q],
    ∃ (U' : Scheme.{u}) (p' : U' ⟶ X) (_ : Etale p') (_ : Surjective p') (r : U' ⟶ U)
      (hr : r ≫ p = p' ≫ 𝟙 X) (s : (Arrow.mk p').cechNerve.obj (op ⦋n⦌) ⟶ V),
      s ≫ q = (Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk p') (g := Arrow.mk p) r (𝟙 X) hr)).app
        (op ⦋n⦌)

variable {X}

/-- The Čech nerve of an étale surjection is an étale hypercovering. -/
lemma isPHyper_cechOver_of {U : Scheme.{u}} (p : U ⟶ X) [Etale p] [Surjective p] :
    IsPHyper (etSurj X) (cechOver (Arrow.mk p)) := by
  have hf : Presieve.singleton (Arrow.mk p).hom ∈ Scheme.etalePretopology X :=
    (Scheme.singleton_mem_precoverage_iff (P := @Etale) p).2 ⟨Surjective.surj, inferInstance⟩
  have hH : IsHypercoveringAugmentation Scheme.etalePretopology
      (cechOver (Arrow.mk p) ⋙ Over.forget X) (overAugmentation (cechOver (Arrow.mk p))) :=
    isHypercoveringAugmentation_augmentedCechNerve (Arrow.mk p) Scheme.etalePretopology hf
  have e₀ := etale_surjective_of_singleton_mem _ hH.1
  have eₙ := fun n => etale_surjective_of_singleton_mem _
    (singleton_matchingHom_mem_of_isHypercoveringAugmentation _ _ hH n)
  have : Etale ((cechOver (Arrow.mk p)).obj (op ⦋0⦌)).hom := e₀.1
  have : Surjective ((cechOver (Arrow.mk p)).obj (op ⦋0⦌)).hom := e₀.2
  have : ∀ n, Etale (matchingHom (cechOver (Arrow.mk p)) n) := fun n => (eₙ n).1
  have : ∀ n, Surjective (matchingHom (cechOver (Arrow.mk p)) n) := fun n => (eₙ n).2
  exact isPHyper_etSurj _

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]

variable (Ω) in
/-- **Rigid covers refine étale surjections.** -/
theorem exists_rigid_refinement [IsLocallyNoetherian X] {U : Scheme.{u}} (p : U ⟶ X) [Etale p]
    [Surjective p] :
    ∃ (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω X) (t : A.total ⟶ U), t ≫ p = A.totalMap := by
  have hK := isPHyper_cechOver_of p
  have := etale_zero_of_isPHyper hK
  have := surjective_zero_of_isPHyper hK
  have : ∀ m, Etale (matchingHom (cechOver (Arrow.mk p)) m) := fun m => (hK.2 m).1
  have : ∀ m, Surjective (matchingHom (cechOver (Arrow.mk p)) m) := fun m => (hK.2 m).2
  obtain ⟨R, -, ⟨f⟩⟩ := RigidHypercover.exists_pointed_hom_of_etale (Ω := Ω) (X := X)
    (cechOver (Arrow.mk p))
  refine ⟨R.A₀, R.e₀.inv ≫ (f.app (op ⦋0⦌)).left ≫ CechFace.π (Arrow.mk p) 0 0, ?_⟩
  have h₁ : CechFace.π (Arrow.mk p) 0 0 ≫ p = CechFace.base (Arrow.mk p) 0 :=
    CechFace.π_hom (Arrow.mk p) 0 0
  have h₂ := Over.w (f.app (op ⦋0⦌))
  have h₃ : R.e₀.inv ≫ (R.W.obj (op ⦋0⦌)).hom = R.A₀.totalMap := by
    rw [← R.w₀, Iso.inv_hom_id_assoc]
  have h₂' : (f.app (op ⦋0⦌)).left ≫ CechFace.base (Arrow.mk p) 0 = (R.W.obj (op ⦋0⦌)).hom := h₂
  exact (Category.assoc _ _ _).trans ((congrArg (R.e₀.inv ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg ((f.app (op ⦋0⦌)).left ≫ ·) h₁).trans h₂'))).trans h₃)

lemma mapCechNerve_homMk_comp {A B C : Scheme.{u}} {a : A ⟶ X} {b : B ⟶ X} {c : C ⟶ X}
    (t : A ⟶ B) (ht : t ≫ b = a ≫ 𝟙 X) (r : B ⟶ C) (hr : r ≫ c = b ≫ 𝟙 X) (n : ℕ) :
    (Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk a) (g := Arrow.mk b) t (𝟙 X) ht)).app (op ⦋n⦌) ≫
      (Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk b) (g := Arrow.mk c) r (𝟙 X) hr)).app
        (op ⦋n⦌) =
    (Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk a) (g := Arrow.mk c) (t ≫ r) (𝟙 X)
      (by
        change (t ≫ r) ≫ c = a ≫ 𝟙 X
        rw [Category.assoc, hr, Category.comp_id, ht]))).app (op ⦋n⦌) := by
  rw [← NatTrans.comp_app]
  change (SimplicialObject.cechNerve.map _ ≫ SimplicialObject.cechNerve.map _).app _ =
    (SimplicialObject.cechNerve.map _).app _
  rw [← CategoryTheory.Functor.map_comp]
  congr 3

/-- **The displayed Artin splitting implies its rigid-cover form.** -/
theorem artinSplit_of_artinCechSplitting [IsLocallyNoetherian X]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) (h : ArtinCechSplitting X) :
    ArtinSplit Ω X := by
  intro A k V q _ _
  have hs := etale_surjective_of_singleton_mem _
    (RigidCover.singleton_totalMap_mem_etalePretopology hΩ₀ A)
  have : Surjective A.totalMap := hs.2
  obtain ⟨U', p', hp₁, hp₂, r, hr, s, hs⟩ := h k A.totalMap q
  obtain ⟨A', t, ht⟩ := exists_rigid_refinement Ω p'
  have ht' : t ≫ p' = A'.totalMap ≫ 𝟙 X := by rw [ht, Category.comp_id]
  refine ⟨A', t ≫ r, by rw [Category.assoc, hr, ← Category.assoc, ht']; simp,
    (Arrow.mapCechNerve (Arrow.homMk (f := Arrow.mk A'.totalMap) (g := Arrow.mk p') t (𝟙 X) ht')).app
      (op ⦋k⦌) ≫ s, ?_⟩
  rw [Category.assoc, hs, mapCechNerve_homMk_comp]

/-- **Truncated Čech refinement from the displayed Artin splitting.** -/
theorem truncCechRefine_of_artinCechSplitting [IsLocallyNoetherian X]
    (hΩ₀ : ∀ z : X, Nonempty (X.residueField z ⟶ CommRingCat.of Ω)) (h : ArtinCechSplitting X)
    (n : ℕ) : TruncCechRefine Ω X n :=
  truncCechRefine_of_artinSplit Ω X hΩ₀ (artinSplit_of_artinCechSplitting hΩ₀ h) n

end StableAdams.EtaleHomotopyType
