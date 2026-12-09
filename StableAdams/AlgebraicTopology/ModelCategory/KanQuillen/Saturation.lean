module

public import Mathlib.CategoryTheory.Localization.Construction
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.RealizationReplacement
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.SimplicialHomotopy
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.ULiftWeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Saturation of the Kan–Quillen weak equivalences

A map of simplicial sets that becomes an isomorphism in the localization `W⁻¹ SSet` at the
Kan–Quillen weak equivalences is a weak equivalence.

**Proof.**
* `hRel`: `a ~ b` when the realizations `|a|`, `|b|` are homotopic. This is a congruence, so
  `hK := SSet/~` is a category.
* `hF := Q ⋙ (SSet ⥤ hK)`, where `Q = Sing |·|` (`ProperModelDerivedPullback.Qo`), inverts weak equivalences
  (`hF_inverts`). If `f` is weak then so is `Q f`, a map of Kan complexes. Whitehead for Kan
  complexes (`StableAdams.SectionedFibrationClassification.ULiftW.kan_whitehead`) then gives a simplicial homotopy inverse.
* If `W.Q f` is an isomorphism, then so is `hF f`. Choose a representative `g` of its inverse. Then
  `|Q f ∘ g|` and `|g ∘ Q f|` are homotopic to identities, so `|Q f|` is a weak homotopy equivalence
  (`of_comp_of_comp`). Finally `f` is weak by naturality of the weak unit `η : 1 ⟶ Q`.

Main result: **`weak_of_isIso_Q`**.
-/

open CategoryTheory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.KanQuillenSaturation

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SimpWeak

/-- **Homotopy of realizations** as a relation on maps of simplicial sets. -/
def hRel : HomRel SSet.{u} := fun _ _ a b => ((SSet.toTop.map a).hom).Homotopic (SSet.toTop.map b).hom

instance hRel_precomp : HomRel.IsStableUnderPrecomp hRel.{u} where
  comp_left f g g' h := by
    change ((SSet.toTop.map (f ≫ g)).hom).Homotopic (SSet.toTop.map (f ≫ g')).hom
    rw [toTop_comp_hom, toTop_comp_hom]
    exact h.comp (ContinuousMap.Homotopic.refl _)

instance hRel_postcomp : HomRel.IsStableUnderPostcomp hRel.{u} where
  comp_right {_ _ _} f f' g h := by
    change ((SSet.toTop.map (f ≫ g)).hom).Homotopic (SSet.toTop.map (f' ≫ g)).hom
    rw [toTop_comp_hom, toTop_comp_hom]
    exact (ContinuousMap.Homotopic.refl _).comp h

instance hRel_congruence : Congruence hRel.{u} where
  equivalence := fun {_ _} => ⟨fun _ => ContinuousMap.Homotopic.refl _, fun h => ContinuousMap.Homotopic.symm h,
    fun h h' => ContinuousMap.Homotopic.trans h h'⟩

/-- The category of simplicial sets and homotopy classes of realized maps. -/
abbrev hK := Quotient hRel.{u}

/-- `X ↦ Q X`, `f ↦ [Q f]`. -/
def hF : SSet.{u} ⥤ hK.{u} := Qo.{u} ⋙ Quotient.functor hRel.{u}

/-- `Q` preserves weak equivalences. -/
theorem weak_Qo_map {X Y : SSet.{u}} {f : X ⟶ Y} (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence (Qo.map f) := by
  have e : f ≫ η.app Y = η.app X ≫ Qo.map f := η.naturality f
  have h : SSetW.IsWeakEquivalence (η.app X ≫ Qo.map f) := e ▸ hf.comp (η_weak Y)
  exact SSetW.IsWeakEquivalence.of_comp_right (η_weak X) h

lemma hF_map_eq_of_homotopy {X Y : SSet.{u}} {a b : Qo.obj X ⟶ Qo.obj Y} (H : SSet.Homotopy a b) :
    (Quotient.functor hRel.{u}).map a = (Quotient.functor hRel.{u}).map b :=
  CategoryTheory.Quotient.sound _ (realization_homotopic (SimpHomotopic.of_homotopy H))

/-- **`hF` inverts weak equivalences.** -/
theorem hF_inverts : (SSetW.weakEquivalences.{u}).IsInvertedBy hF.{u} := fun X Y f hf => by
  obtain ⟨g, ⟨H₁⟩, ⟨H₂⟩⟩ := ULiftW.kan_whitehead (Qo.map f) (weak_Qo_map hf)
  refine ⟨⟨(Quotient.functor hRel.{u}).map g, ?_, ?_⟩⟩
  · exact ((Quotient.functor hRel.{u}).map_comp _ _).symm.trans
      ((hF_map_eq_of_homotopy H₁).trans ((Quotient.functor hRel.{u}).map_id _))
  · exact ((Quotient.functor hRel.{u}).map_comp _ _).symm.trans
      ((hF_map_eq_of_homotopy H₂).trans ((Quotient.functor hRel.{u}).map_id _))

/-- **Saturation**: a map inverted by the localization is a weak equivalence. -/
theorem weak_of_isIso_Q {X Y : SSet.{u}} (f : X ⟶ Y) (hf : IsIso ((SSetW.weakEquivalences.{u}).Q.map f)) :
    SSetW.IsWeakEquivalence f := by
  let L := Localization.Construction.lift hF.{u} hF_inverts
  have hL : (SSetW.weakEquivalences.{u}).Q ⋙ L = hF.{u} := Localization.Construction.fac _ _
  have hi : IsIso (hF.{u}.map f) := by
    have h0 : IsIso (((SSetW.weakEquivalences.{u}).Q ⋙ L).map f) :=
      (inferInstance : IsIso (L.map ((SSetW.weakEquivalences.{u}).Q.map f)))
    rw [hL] at h0
    exact h0
  obtain ⟨g, hg⟩ := (Quotient.functor hRel.{u}).map_surjective (@inv _ _ _ _ (hF.{u}.map f) hi)
  have h1 : hRel (Qo.map f ≫ g) (𝟙 _) := by
    refine (Quotient.functor_map_eq_iff (r := hRel.{u}) _ _).1 ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hg]
    exact @IsIso.hom_inv_id _ _ _ _ (hF.{u}.map f) hi
  have h2 : hRel (g ≫ Qo.map f) (𝟙 _) := by
    refine (Quotient.functor_map_eq_iff (r := hRel.{u}) _ _).1 ?_
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id, hg]
    exact @IsIso.inv_hom_id _ _ _ _ (hF.{u}.map f) hi
  have w1 : SSetW.IsWeakEquivalence (Qo.map f ≫ g) :=
    IsWeakHomotopyEquivalence.of_homotopic (ContinuousMap.Homotopic.symm h1) (SSetW.isWeakEquivalence_id _)
  have w2 : SSetW.IsWeakEquivalence (g ≫ Qo.map f) :=
    IsWeakHomotopyEquivalence.of_homotopic (ContinuousMap.Homotopic.symm h2) (SSetW.isWeakEquivalence_id _)
  unfold SSetW.IsWeakEquivalence at w1 w2
  rw [toTop_comp_hom] at w1 w2
  have wQ : SSetW.IsWeakEquivalence (Qo.map f) := IsWeakHomotopyEquivalence.of_comp_of_comp w1 w2
  have e : f ≫ η.app Y = η.app X ≫ Qo.map f := η.naturality f
  have h : SSetW.IsWeakEquivalence (f ≫ η.app Y) := e ▸ (η_weak X).comp wQ
  exact SSetW.IsWeakEquivalence.of_comp_left (η_weak Y) h

end StableAdams.GammaSpaceHomotopyTheory.KanQuillenSaturation
