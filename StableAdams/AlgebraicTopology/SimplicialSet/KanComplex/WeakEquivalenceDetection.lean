module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLegNaturality
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.WeakEquivalenceLocalization
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.KanQuillen
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LocalizationHomotopy
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinMap
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Detecting weak equivalences by maps into Kan complexes

**Theorem** (`isWeakEquivalence_of_homotopy_bij`). Let `f : A ⟶ B` be a map of simplicial sets
such that, for every Kan complex `E`, every map `A ⟶ E` is homotopic to one factoring through `f`,
and two maps `B ⟶ E` whose restrictions along `f` are homotopic are homotopic. Then `f` is a weak
equivalence.

Proof: replace `A` and `B` by anodyne extensions `A ⟶ RA`, `B ⟶ RB` into Kan complexes; the
induced `RA ⟶ RB` induces bijections on homotopy classes into every Kan complex, so it is a
homotopy equivalence; conclude by two-out-of-three.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory HomotopicalAlgebra

open SSet.modelCategoryQuillen MorphismProperty

namespace StableAdams.EtaleHomotopyType

open Fat

namespace FatReal

/-- An anodyne extension of a simplicial set into a Kan complex. -/
lemma exists_kanReplacement (A : SSet.{u}) :
    ∃ (R : SSet.{u}) (j : A ⟶ R), anodyneExtensions j ∧ KanComplex R := by
  let F := (functorialFactorizationData anodyneExtensions.{u} (fibrations SSet.{u})).factorizationData
    (terminal.from A)
  refine ⟨F.Z, F.i, F.hi, ?_⟩
  have : Fibration F.p := (fibration_iff _).2 F.hp
  rw [KanComplex, isFibrant_iff]
  have e : terminal.from F.Z = F.p := terminal.hom_ext _ _
  rw [e]
  infer_instance

/-- Maps into a Kan complex that agree in `Ho` are homotopic. -/
lemma homotopic_of_toHo {X Y : SSet.{u}} [KanComplex Y] {f g : X ⟶ Y}
    (h : toHo.map f = toHo.map g) : HoLim.Homotopic f g :=
  HoLim.Homotopic.of_homotopy (homotopy_of_toHo_map_eq h).some

/-- **Weak equivalences are detected by homotopy classes of maps into Kan complexes.** -/
theorem isWeakEquivalence_of_homotopy_bij {A B : SSet.{u}} (f : A ⟶ B)
    (hs : ∀ (E : SSet.{u}) [KanComplex E] (a : A ⟶ E),
      ∃ b : B ⟶ E, Nonempty (SSet.Homotopy (f ≫ b) a))
    (hi : ∀ (E : SSet.{u}) [KanComplex E] (b₁ b₂ : B ⟶ E),
      Nonempty (SSet.Homotopy (f ≫ b₁) (f ≫ b₂)) → Nonempty (SSet.Homotopy b₁ b₂)) :
    SSetW.IsWeakEquivalence f := by
  obtain ⟨RA, jA, hjA, hRA⟩ := exists_kanReplacement A
  obtain ⟨RB, jB, hjB, hRB⟩ := exists_kanReplacement B
  obtain ⟨g, hg⟩ := KanQuillen.exists_ext hjA (f ≫ jB)
  have wA := KanQuillen.anodyneExtensions_le_weakEquivalences _ hjA
  have wB := KanQuillen.anodyneExtensions_le_weakEquivalences _ hjB
  have : IsIso (toHo.map jA) := Localization.inverts toHo SSetW.weakEquivalences _ wA
  have : IsIso (toHo.map jB) := Localization.inverts toHo SSetW.weakEquivalences _ wB
  -- surjectivity on Ho classes through `g`
  have hsurj : ∀ (E : SSet.{u}) [KanComplex E] (ψ : toHo.obj RA ⟶ toHo.obj E),
      ∃ χ : toHo.obj RB ⟶ toHo.obj E, toHo.map g ≫ χ = ψ := by
    intro E _ ψ
    obtain ⟨a, ha⟩ := toHo_map_surjective' (E := E) A (toHo.map jA ≫ ψ)
    obtain ⟨b, ⟨H⟩⟩ := hs E a
    obtain ⟨b', hb'⟩ := KanQuillen.exists_ext hjB b
    refine ⟨toHo.map b', ?_⟩
    rw [← cancel_epi (toHo.map jA), ← Functor.map_comp_assoc, hg, Functor.map_comp_assoc,
      ← Functor.map_comp, hb', ← Functor.map_comp, ← ha]
    exact Q_map_eq_of_homotopy H
  have hinj : ∀ (E : SSet.{u}) [KanComplex E] (χ₁ χ₂ : toHo.obj RB ⟶ toHo.obj E),
      toHo.map g ≫ χ₁ = toHo.map g ≫ χ₂ → χ₁ = χ₂ := by
    intro E _ χ₁ χ₂ hχ
    obtain ⟨b₁, rfl⟩ := toHo_map_surjective' (E := E) RB χ₁
    obtain ⟨b₂, rfl⟩ := toHo_map_surjective' (E := E) RB χ₂
    have e : toHo.map (f ≫ jB ≫ b₁) = toHo.map (f ≫ jB ≫ b₂) := by
      calc toHo.map (f ≫ jB ≫ b₁) = toHo.map ((jA ≫ g) ≫ b₁) := by rw [hg, Category.assoc]
        _ = toHo.map jA ≫ (toHo.map g ≫ toHo.map b₁) := by
          rw [Functor.map_comp, Functor.map_comp, Category.assoc]
        _ = toHo.map jA ≫ (toHo.map g ≫ toHo.map b₂) := by rw [hχ]
        _ = toHo.map ((jA ≫ g) ≫ b₂) := by
          rw [Functor.map_comp, Functor.map_comp, Category.assoc]
        _ = toHo.map (f ≫ jB ≫ b₂) := by rw [hg, Category.assoc]
    obtain ⟨H⟩ := hi E (jB ≫ b₁) (jB ≫ b₂) ((toHo_map_eq_iff_homotopy _ _).1 e)
    rw [← cancel_epi (toHo.map jB), ← Functor.map_comp, ← Functor.map_comp]
    exact Q_map_eq_of_homotopy H
  obtain ⟨χ, hχ⟩ := hsurj RA (𝟙 _)
  obtain ⟨h, rfl⟩ := toHo_map_surjective' (E := RA) RB χ
  have h₁ : toHo.map (g ≫ h) = toHo.map (𝟙 RA) := by rw [Functor.map_comp, hχ, CategoryTheory.Functor.map_id]
  have h₂ : toHo.map (h ≫ g) = toHo.map (𝟙 RB) :=
    hinj RB _ _ (by rw [Functor.map_comp, ← Category.assoc, ← Functor.map_comp, h₁,
      CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.comp_id])
  have wg : SSetW.IsWeakEquivalence g :=
    HoLim.isWeakEquivalence_of_homotopic' g h (homotopic_of_toHo h₁) (homotopic_of_toHo h₂)
  have hfj : SSetW.IsWeakEquivalence (f ≫ jB) := by
    rw [← hg]
    exact SSetW.IsWeakEquivalence.comp wA wg
  exact SSetW.IsWeakEquivalence.of_comp_left wB hfj

end FatReal

end StableAdams.EtaleHomotopyType
