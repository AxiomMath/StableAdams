module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The product cylinder is a cylinder for Kan–Quillen weak equivalences

The projection `X × Δ[1] → X` is a simplicial homotopy equivalence (with `i₀`, via the homotopy
`((x, s), t) ↦ (x, min(s, t))`), hence a weak equivalence; so are both endpoint inclusions, and
`X ⊔ X → X × Δ[1]` is a monomorphism. Consequently the endpoints of a map `X × Δ[1] → Y` are
simultaneously weak or not, also along finite zigzags.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.SectionedFibrationClassification

namespace ProdCyl

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory SimpWeak

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

lemma min_mono {U : SimplexCategoryᵒᵖ} (s t : (Δ[1] : SSet.{u}).obj U) :
    Monotone (fun i => min ((stdSimplex.objEquiv s).toOrderHom i) ((stdSimplex.objEquiv t).toOrderHom i)) :=
  fun _ _ h => min_le_min ((stdSimplex.objEquiv s).toOrderHom.monotone h) ((stdSimplex.objEquiv t).toOrderHom.monotone h)

/-- `min : Δ[1] × Δ[1] → Δ[1]`. -/
def minΔ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[1] where
  app U := ↾fun st => stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk ⟨_, min_mono st.1 st.2⟩)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

variable (X : SSet.{u})

/-- The homotopy `((x, s), t) ↦ (x, min(s, t))` from `π ≫ i₀` to the identity. -/
noncomputable def minH : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] :=
  lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ minΔ)

lemma minH_zero : ι₀ ≫ minH X = fst X Δ[1] ≫ ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [minH, ι₀]
  · ext U ⟨x, s⟩
    apply stdSimplex.objEquiv.injective
    ext i : 3
    change min ((stdSimplex.objEquiv s).toOrderHom i) 0 = 0
    exact min_eq_right (Fin.zero_le _)

lemma minH_one : ι₁ ≫ minH X = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [minH, ι₁]
  · ext U ⟨x, s⟩
    apply stdSimplex.objEquiv.injective
    ext i : 3
    change min ((stdSimplex.objEquiv s).toOrderHom i) 1 = (stdSimplex.objEquiv s).toOrderHom i
    exact min_eq_left (Fin.le_last _)

lemma ι₀_fst : ι₀ ≫ fst X Δ[1] = 𝟙 X := by simp [ι₀]

lemma ι₁_fst : ι₁ ≫ fst X Δ[1] = 𝟙 X := by simp [ι₁]

/-- **The projection `X × Δ[1] → X` and `i₀` are weak equivalences.** -/
theorem fst_weq : SSetW.IsWeakEquivalence (fst X Δ[1]) ∧ SSetW.IsWeakEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  have h1 : SimpHomotopic (fst X Δ[1] ≫ ι₀) (𝟙 _) :=
    SimpHomotopic.of_homotopy
      { h := minH X
        h₀ := minH_zero X
        h₁ := minH_one X
        rel := bot_tensor_ext _ _ }
  have h2 : SimpHomotopic (ι₀ ≫ fst X Δ[1]) (𝟙 X) := by rw [ι₀_fst]; exact Relation.EqvGen.refl _
  exact simplicial_homotopy_equivalence_weak _ _ h1 h2

lemma weq_iff_comp {A B C : SSet.{u}} (i : A ⟶ B) (h : B ⟶ C) (hi : SSetW.IsWeakEquivalence i) :
    SSetW.IsWeakEquivalence (i ≫ h) ↔ SSetW.IsWeakEquivalence h := by
  rw [← KanQuillen.weakEquivalence_iff, ← KanQuillen.weakEquivalence_iff]
  haveI := (KanQuillen.weakEquivalence_iff i).2 hi
  exact ⟨fun _ => weakEquivalence_of_precomp i h, fun _ => inferInstance⟩

lemma ι₁_weq : SSetW.IsWeakEquivalence (ι₁ : X ⟶ X ⊗ Δ[1]) := by
  have h := (fst_weq X).1
  rw [← KanQuillen.weakEquivalence_iff] at h ⊢
  have : WeakEquivalence (ι₁ ≫ fst X Δ[1]) := by
    rw [ι₁_fst]; exact (KanQuillen.weakEquivalence_iff _).2 (SSetW.isWeakEquivalence_id X)
  exact weakEquivalence_of_postcomp ι₁ (fst X Δ[1])

/-- **Endpoints of a cylinder homotopy are simultaneously weak.** -/
theorem endpoints_weq_iff {Y : SSet.{u}} (H : X ⊗ Δ[1] ⟶ Y) :
    SSetW.IsWeakEquivalence (ι₀ ≫ H) ↔ SSetW.IsWeakEquivalence (ι₁ ≫ H) :=
  (weq_iff_comp _ H (fst_weq X).2).trans (weq_iff_comp _ H (ι₁_weq X)).symm

/-- **Along a finite zigzag of cylinder homotopies.** -/
theorem zigzag_weq_iff {Y : SSet.{u}} {f g : X ⟶ Y}
    (h : Relation.EqvGen (fun a b : X ⟶ Y => ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = a ∧ ι₁ ≫ H = b) f g) :
    SSetW.IsWeakEquivalence f ↔ SSetW.IsWeakEquivalence g := by
  induction h with
  | rel a b hab =>
    obtain ⟨H, rfl, rfl⟩ := hab
    exact endpoints_weq_iff X H
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end ProdCyl

end StableAdams.SectionedFibrationClassification
