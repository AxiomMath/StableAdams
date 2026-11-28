module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local finite type of the sphere schemes
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace StableAdams.AlgebraicPermutativeCategories

instance : IsZariskiLocalAtSource @LocallyOfFiniteType :=
  HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.FiniteType)

lemma lft_coprod_desc {X Y Z : Scheme.{0}} {f : X ⟶ Z} {g : Y ⟶ Z} (hf : LocallyOfFiniteType f)
    (hg : LocallyOfFiniteType g) : LocallyOfFiniteType (coprod.desc f g) := by
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType) (coprodOpenCover.{0, 0} X Y)]
  rintro (⟨⟩ | ⟨⟩)
  · change LocallyOfFiniteType (coprod.inl ≫ coprod.desc f g); rwa [coprod.inl_desc]
  · change LocallyOfFiniteType (coprod.inr ≫ coprod.desc f g); rwa [coprod.inr_desc]

variable (B : Scheme.{0})

instance (n : ℕ) : LocallyOfFiniteType ((puncturedOpens B n).ι ≫ AffA B n ↘ B) := by
  infer_instance

lemma lft_cone_p {U V : Scheme.{0}} (pU : U ⟶ B) (pV : V ⟶ B) [LocallyOfFiniteType pU]
    [LocallyOfFiniteType pV] (s : SimplexCategory) :
    LocallyOfFiniteType (coprod.desc pV (Sigma.desc fun _ : Mixed s => pU)) :=
  lft_coprod_desc inferInstance (IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance)

lemma lft_splitStr {X' : Scheme.{0}} (p : X' ⟶ B) (hp : LocallyOfFiniteType p) :
    LocallyOfFiniteType (splitStr p) :=
  lft_coprod_desc inferInstance hp

lemma lft_smashPow_p (K : SplitSimplicial B) (hK : ∀ s, LocallyOfFiniteType (K.p s)) :
    ∀ (n : ℕ) (s : SimplexCategory), LocallyOfFiniteType ((K.smashPow n).p s)
  | 0, s => hK s
  | n + 1, s => by
    have := lft_smashPow_p K hK n s
    have := hK s
    change LocallyOfFiniteType (pullback.fst ((K.smashPow n).p s) (K.p s) ≫ (K.smashPow n).p s)
    infer_instance

lemma lft_sphereSplitS_p (s : SimplexCategory) : LocallyOfFiniteType ((sphereSplitS B).p s) :=
  lft_cone_p B _ _ s

lemma lft_sphereSplitD_p (n : ℕ) (s : SimplexCategory) :
    LocallyOfFiniteType ((sphereSplitD B n).p s) :=
  lft_cone_p B _ _ s

end StableAdams.AlgebraicPermutativeCategories
