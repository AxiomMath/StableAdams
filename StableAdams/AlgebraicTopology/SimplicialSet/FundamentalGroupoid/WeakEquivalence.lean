module

public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.GroupoidHomotopy
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.LocalizationHomotopy
import StableAdams.AlgebraicGeometry.EtaleHomotopy.CechComparison.FatFamily.ThinMap
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.GroupoidKan
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak equivalences induce equivalences of fundamental groupoids

The combinatorial fundamental groupoid is `Π₁ K = FreeGroupoid (ho K)`. For a map `w : K ⟶ L`
that is a Kan–Quillen weak equivalence (its geometric realization is a weak homotopy equivalence,
`SSetW.IsWeakEquivalence`), the functor `Π₁ w` is an equivalence of categories
(`isEquivalence_pi1_of_isWeakEquivalence`). In particular the unit `K ⟶ Sing |K|` induces an
equivalence `Π₁ K ≌ Π₁ (Sing |K|)` (`isEquivalence_pi1_unit`).

The argument tests against groupoid nerves:

* `isEquivalence_of_test`: a functor `F` of groupoids is an equivalence when precomposition with
  `F` is surjective and injective on isomorphism classes of functors into every groupoid;
* functors `Π₁ K ⥤ G` are maps `K ⟶ N G`, and their isomorphism classes are homotopy classes
  (`NerveHomotopy.nonempty_homotopy_iff`, `FreeGroupoid.liftNatIso`);
* `N G` is Kan, so homotopy classes of maps into it are morphisms of the homotopy category `Ho`,
  where `w` becomes invertible.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace Pi1Invariance

/-- **The groupoid test for equivalences.** -/
theorem isEquivalence_of_test {A B : Type u} [Groupoid.{u} A] [Groupoid.{u} B] (F : A ⥤ B)
    (hs : ∀ (G : Type u) [Groupoid.{u} G] (ψ : A ⥤ G), ∃ χ : B ⥤ G, Nonempty (F ⋙ χ ≅ ψ))
    (hi : ∀ (G : Type u) [Groupoid.{u} G] (χ₁ χ₂ : B ⥤ G),
      Nonempty (F ⋙ χ₁ ≅ F ⋙ χ₂) → Nonempty (χ₁ ≅ χ₂)) : F.IsEquivalence := by
  obtain ⟨R, ⟨α⟩⟩ := hs A (𝟭 A)
  obtain ⟨β⟩ := hi B (R ⋙ F) (𝟭 B)
    ⟨(Functor.associator F R F).symm ≪≫ Functor.isoWhiskerRight α F ≪≫ F.leftUnitor ≪≫
      F.rightUnitor.symm⟩
  exact (CategoryTheory.Equivalence.mk F R α.symm β).isEquivalence_functor

variable {G : Type u} [Groupoid.{u} G]

/-- The functor `Π₁ K ⥤ G` of a map into a groupoid nerve. -/
def Ψ {K : SSet.{u}} (f : K ⟶ nerveFunctor.obj (Cat.of G)) :
    FreeGroupoid K.HomotopyCategory ⥤ G :=
  FreeGroupoid.lift (NerveHomotopy.Φ f)

lemma Ψ_surjective {K : SSet.{u}} (χ : FreeGroupoid K.HomotopyCategory ⥤ G) :
    ∃ f : K ⟶ nerveFunctor.obj (Cat.of G), Ψ f = χ := by
  refine ⟨nerveAdjunction.homEquiv K (Cat.of G) (FreeGroupoid.of _ ⋙ χ).toCatHom, ?_⟩
  unfold Ψ NerveHomotopy.Φ
  rw [Equiv.symm_apply_apply]
  exact (FreeGroupoid.lift_unique (FreeGroupoid.of _ ⋙ χ) χ rfl).symm

lemma Ψ_iso_iff {K : SSet.{u}} (f g : K ⟶ nerveFunctor.obj (Cat.of G)) :
    Nonempty (Ψ f ≅ Ψ g) ↔ Nonempty (SSet.Homotopy f g) := by
  rw [NerveHomotopy.nonempty_homotopy_iff]
  constructor
  · rintro ⟨θ⟩
    exact ⟨eqToIso (FreeGroupoid.lift_spec _).symm ≪≫ Functor.isoWhiskerLeft _ θ ≪≫
      eqToIso (FreeGroupoid.lift_spec _)⟩
  · rintro ⟨θ⟩
    exact ⟨FreeGroupoid.liftNatIso _ _ (eqToIso (FreeGroupoid.lift_spec _) ≪≫ θ ≪≫
      eqToIso (FreeGroupoid.lift_spec _).symm)⟩

lemma Ψ_comp {K L : SSet.{u}} (w : K ⟶ L) (f : L ⟶ nerveFunctor.obj (Cat.of G)) :
    Ψ (w ≫ f) = FreeGroupoid.map (SSet.mapHomotopyCategory w) ⋙ Ψ f := by
  unfold Ψ
  rw [NerveHomotopy.Φ_comp, FreeGroupoid.map_comp_lift]

/-- A weak equivalence induces a bijection on homotopy classes of maps into a Kan complex. -/
lemma homotopy_test {K L E : SSet.{u}} [KanComplex E] {w : K ⟶ L}
    (hw : SSetW.IsWeakEquivalence w) :
    (∀ t : K ⟶ E, ∃ s : L ⟶ E, Nonempty (SSet.Homotopy (w ≫ s) t)) ∧
      (∀ s₁ s₂ : L ⟶ E, Nonempty (SSet.Homotopy (w ≫ s₁) (w ≫ s₂)) →
        Nonempty (SSet.Homotopy s₁ s₂)) := by
  have : IsIso (toHo.map w) := Localization.inverts toHo SSetW.weakEquivalences w hw
  constructor
  · intro t
    obtain ⟨s, hs⟩ := Fat.toHo_map_surjective' (E := E) L (inv (toHo.map w) ≫ toHo.map t)
    refine ⟨s, (toHo_map_eq_iff_homotopy _ _).1 ?_⟩
    rw [Functor.map_comp, hs, IsIso.hom_inv_id_assoc]
  · intro s₁ s₂ h
    have h' := (toHo_map_eq_iff_homotopy _ _).2 h
    rw [Functor.map_comp, Functor.map_comp] at h'
    exact (toHo_map_eq_iff_homotopy _ _).1 ((cancel_epi _).1 h')

/-- **Weak equivalences induce equivalences of combinatorial fundamental groupoids.** -/
theorem isEquivalence_pi1_of_isWeakEquivalence {K L : SSet.{u}} (w : K ⟶ L)
    (hw : SSetW.IsWeakEquivalence w) :
    (FreeGroupoid.map (SSet.mapHomotopyCategory w)).IsEquivalence := by
  refine isEquivalence_of_test _ (fun G _ ψ => ?_) (fun G _ χ₁ χ₂ h => ?_)
  · have : KanComplex (nerveFunctor.obj (Cat.of G)) := kanComplex_nerve G
    obtain ⟨t, rfl⟩ := Ψ_surjective ψ
    obtain ⟨s, hs⟩ := (homotopy_test (E := nerveFunctor.obj (Cat.of G)) hw).1 t
    obtain ⟨θ⟩ := (Ψ_iso_iff _ _).2 hs
    exact ⟨Ψ s, ⟨eqToIso (Ψ_comp w s).symm ≪≫ θ⟩⟩
  · have : KanComplex (nerveFunctor.obj (Cat.of G)) := kanComplex_nerve G
    obtain ⟨s₁, rfl⟩ := Ψ_surjective χ₁
    obtain ⟨s₂, rfl⟩ := Ψ_surjective χ₂
    obtain ⟨θ⟩ := h
    have h' : Nonempty (SSet.Homotopy (w ≫ s₁) (w ≫ s₂)) :=
      (Ψ_iso_iff _ _).1 ⟨eqToIso (Ψ_comp w s₁) ≪≫ θ ≪≫ eqToIso (Ψ_comp w s₂).symm⟩
    exact (Ψ_iso_iff _ _).2 ((homotopy_test (E := nerveFunctor.obj (Cat.of G)) hw).2 _ _ h')

/-- **The unit `K ⟶ Sing |K|` induces an equivalence of combinatorial fundamental groupoids.** -/
theorem isEquivalence_pi1_unit (K : SSet.{u}) :
    (FreeGroupoid.map (SSet.mapHomotopyCategory (sSetTopAdj.unit.app K))).IsEquivalence :=
  isEquivalence_pi1_of_isWeakEquivalence _ (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.isWeakEquivalence_unit K)

end Pi1Invariance

end StableAdams.EtaleHomotopyType
