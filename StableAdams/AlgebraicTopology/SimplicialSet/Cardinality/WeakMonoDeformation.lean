module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.DeformationRetract
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Deformations of weak monomorphisms between Kan complexes

(A) A monomorphism `j : K → L` of Kan complexes that is a weak equivalence is anodyne, so there is `ρ : L → L` with
image in `j(K)`, identity on `j(K)`, and a homotopy `H` from the identity to `ρ` constant on `j(K)`.
(B) If such `ρ, H` on an ambient `Z` restrict to subcomplexes `K' ⊆ L'` (`ρ(L') ⊆ K'`, `ρ = 1` on `K'`,
`H(L' × Δ[1]) ⊆ L'`), then `K' ⊆ L'` is a weak equivalence (a strong deformation retract).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace KanFill

open SSet SSet.modelCategoryQuillen StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen

/-- A weak monomorphism is anodyne. -/
lemma anodyne_of_mono_weak {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (hj : SSetW.IsWeakEquivalence j) :
    anodyneExtensions j :=
  trivialCofibrations_le_anodyne keyFacts _ ⟨(cofibrations_eq ▸ (monomorphisms.infer_property j) :
    cofibrations SSet.{u} j), hj⟩

/-- **(A) Deformation of a weak monomorphism between Kan complexes.** -/
theorem exists_deformation_of_weak_mono {K L : SSet.{u}} (j : K ⟶ L) [Mono j] (hj : SSetW.IsWeakEquivalence j)
    [KanComplex K] [KanComplex L] :
    ∃ (ρ : L ⟶ L) (H : L ⊗ Δ[1] ⟶ L), Subcomplex.range ρ ≤ Subcomplex.range j ∧ j ≫ ρ = j ∧
      ι₀ ≫ H = 𝟙 L ∧ ι₁ ≫ H = ρ ∧ (Subcomplex.range j).ι ▷ Δ[1] ≫ H = fst _ _ ≫ (Subcomplex.range j).ι := by
  have ha := anodyne_of_mono_weak j hj
  have hlift : HasLiftingProperty j (terminal.from K) := ha _ (mem_fibrations (terminal.from K))
  have sq : CommSq (𝟙 K) j (terminal.from K) (terminal.from L) := ⟨terminal.hom_ext _ _⟩
  let r := sq.lift
  have hr : j ≫ r = 𝟙 K := sq.fac_left
  let ρ := r ≫ j
  have hjρ : j ≫ ρ = j := by rw [← Category.assoc, hr, Category.id_comp]
  have hι : (Subcomplex.range j).ι = inv (Subcomplex.toRange j) ≫ j := by
    rw [IsIso.eq_inv_comp, Subcomplex.toRange_ι]
  have hA : anodyneExtensions (Subcomplex.range j).ι := by
    rw [hι]
    exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) ha
  have h₀ : (Subcomplex.range j).ι ≫ 𝟙 L = ι₀ ≫ fst _ _ ≫ (Subcomplex.range j).ι := by
    rw [Category.comp_id, ← Category.assoc]
    rfl
  have h₁ : (Subcomplex.range j).ι ≫ ρ = ι₁ ≫ fst _ _ ≫ (Subcomplex.range j).ι := by
    rw [hι, Category.assoc, hjρ, ← hι, ← Category.assoc]
    rfl
  obtain ⟨H, hH₀, hH₁, hH⟩ := Milnor.homotopy_extension₂ hA (fst _ _ ≫ (Subcomplex.range j).ι) (𝟙 L) ρ h₀ h₁
  refine ⟨ρ, H, ?_, hjρ, hH₀, hH₁, hH⟩
  rintro U _ ⟨x, rfl⟩
  exact ⟨r.app U x, rfl⟩

/-- **(B) A restricted strong deformation retract is a weak equivalence.** -/
theorem weak_of_restricted_deformation {Z : SSet.{u}} (ρ : Z ⟶ Z) (H : Z ⊗ Δ[1] ⟶ Z) (h₀ : ι₀ ≫ H = 𝟙 Z)
    (h₁ : ι₁ ≫ H = ρ) {K' L' : Z.Subcomplex} (hKL : K' ≤ L')
    (hρ : ∀ (U : SimplexCategoryᵒᵖ) (x : Z.obj U), x ∈ L'.obj U → ρ.app U x ∈ K'.obj U)
    (hρK : ∀ (U : SimplexCategoryᵒᵖ) (x : Z.obj U), x ∈ K'.obj U → ρ.app U x = x)
    (hH : ∀ (U : SimplexCategoryᵒᵖ) (x : Z.obj U) (t : (Δ[1] : SSet.{u}).obj U), x ∈ L'.obj U →
      H.app U (x, t) ∈ L'.obj U) :
    SSetW.IsWeakEquivalence (Subcomplex.homOfLE hKL) := by
  let r' : (L' : SSet.{u}) ⟶ K' := Subcomplex.lift (L'.ι ≫ ρ) (by
    rintro U _ ⟨x, rfl⟩
    exact hρ U x.1 x.2)
  let H' : (L' : SSet.{u}) ⊗ Δ[1] ⟶ L' := Subcomplex.lift (L'.ι ▷ Δ[1] ≫ H) (by
    rintro U _ ⟨⟨x, t⟩, rfl⟩
    exact hH U x.1 t x.2)
  have hr : Subcomplex.homOfLE hKL ≫ r' = 𝟙 _ := by
    rw [← cancel_mono K'.ι]
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact hρK U x.1 x.2
  have e₀ : ι₀ ≫ H' = 𝟙 _ := by
    rw [← cancel_mono L'.ι]
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun φ => φ.app U x.1) h₀
  have e₁ : ι₁ ≫ H' = r' ≫ Subcomplex.homOfLE hKL := by
    rw [← cancel_mono L'.ι]
    refine NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact congrArg (fun φ => φ.app U x.1) h₁
  exact (weak_of_retraction_homotopy _ r' hr ⟨H', e₀, e₁, bot_tensor_ext _ _⟩).1

end KanFill

end StableAdams.SectionedFibrationClassification
