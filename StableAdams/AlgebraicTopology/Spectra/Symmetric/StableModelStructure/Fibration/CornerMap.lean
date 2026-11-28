module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Tensor.LevelPushoutProduct
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`- and `J_p`-injective maps: reduction to mapping-object corner maps

The pushout products in `J` and `J_p` are taken for the simplicial tensor `spTensor`
(`E ⊙ F₀^{seq}K`).  It is naturally isomorphic, as a bifunctor, to the module tensor
`TK = (A, K) ↦ A ∧_𝕊 F₀K` (`tkIso`, components `relFreeIso`), which is parametrized left adjoint to the
mapping objects `Map = MapG` (`mapAdj₂`).  Hence (`rlp_genJ_iff`, `rlp_genJp_iff`):

* `q` is `J`-injective iff `q` is a level Kan fibration and, for every `n`, the corner map
  `Map(Cyl λ_n, E) ⟶ Map(F_{n+1}C, E) ×_{Map(F_{n+1}C, B)} Map(Cyl λ_n, B)` (restriction along `c_n`)
  is a trivial Kan fibration of underlying simplicial sets;
* `q` is `J_p`-injective iff additionally the corner maps for the cylinder inclusions of every
  `F_n d_s` (`s > 0` prime to `p`) are trivial Kan fibrations.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty MonoidalCategory

namespace StableAdams.SectionedFibrationClassification.SymStab

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel ModLim RelSmash

local notation "𝕊" => SymmetricSequence.sphere

/-- The module tensor `A ∧_𝕊 F₀K` and the tensor `A ⊙ F₀^{seq}K` agree as bifunctors. -/
noncomputable def tkIso : TK ≅ spTensor :=
  NatIso.ofComponents (fun A => NatIso.ofComponents
      (fun K => relFreeIso 𝕊 A ((seqFree 0).obj K))
      (fun {K L} j => by
        refine (relFree_natK A j).trans ?_
        congr 1
        exact Mod.hom_ext _ _ (by rw [rtModMap_hom]; exact id_tensorHom A.X _)))
    (fun {A A'} f => by
      ext K : 2
      refine (relFree_natA f K).trans ?_
      congr 1
      exact Mod.hom_ext _ _ (by rw [rtModMap_hom, tensorHom_id]; rfl))

/-- Lifting against a pushout product does not depend on the chosen `PushoutObjObj` structure
up to postcomposition with an isomorphism. -/
lemma hasLiftingProperty_comp_iso_iff {X Y Y' Z W : SymmetricSpectrum} (i : X ⟶ Y) (e : Y ≅ Y')
    (q : Z ⟶ W) : HasLiftingProperty (i ≫ e.hom) q ↔ HasLiftingProperty i q := by
  have a : CategoryTheory.Arrow.mk i ≅ CategoryTheory.Arrow.mk (i ≫ e.hom) :=
    CategoryTheory.Arrow.isoMk (Iso.refl _) e (by simp)
  exact ⟨fun h => (HasLiftingProperty.iff_of_arrow_iso_left a q).2 h,
    fun h => (HasLiftingProperty.iff_of_arrow_iso_left a q).1 h⟩

/-- Lifting against `c □ (∂Δ[m]₊ → Δ[m]₊)` (tensor `spTensor`) is lifting of `∂Δ[m] → Δ[m]` against
the underlying corner map of `Map(c, q)`. -/
theorem lift_spTensor_pp_iff {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (m : ℕ) (q : E ⟶ B) :
    HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ι q ↔
      HasLiftingProperty (SSet.boundary.{0} m).ι
        (Functor.PullbackObjObj.ofHasPullback MapG i q).π.right := by
  have h1 := mapAdj₂.hasLiftingProperty_iff
    ((Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ofNatIso tkIso.symm)
    (Functor.PullbackObjObj.ofHasPullback MapG i q)
  have h2 : HasLiftingProperty
      ((Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ofNatIso tkIso.symm).ι q ↔
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout spTensor i (bdryPlus m)).ι q :=
    hasLiftingProperty_comp_iso_iff _ ((tkIso.symm.app A').app _) q
  rw [← h2, h1, bdryPlus, plus_hasLiftingProperty_iff]

/-- The underlying corner map of `Map(i, q)`:
`Map(A', E) ⟶ Map(A, E) ×_{Map(A, B)} Map(A', B)`. -/
noncomputable abbrev cornerMap {A A' E B : SymmetricSpectrum} (i : A ⟶ A') (q : E ⟶ B) :=
  (Functor.PullbackObjObj.ofHasPullback MapG i q).π.right

lemma rlp_sup_iff {C : Type*} [Category C] (P Q : MorphismProperty C) {X Y : C} (q : X ⟶ Y) :
    (P ⊔ Q).rlp q ↔ P.rlp q ∧ Q.rlp q :=
  ⟨fun h => ⟨fun _ _ f hf => h f (Or.inl hf), fun _ _ f hf => h f (Or.inr hf)⟩,
    fun h _ _ f hf => hf.elim (fun hf => h.1 f hf) (fun hf => h.2 f hf)⟩

/-- **`J`-injective maps**: level Kan fibrations whose corner maps `Map(c_n, q)` are underlying
trivial Kan fibrations. -/
theorem rlp_genJ_iff {E B : SymmetricSpectrum} (q : E ⟶ B) :
    J.rlp q ↔ levelF q ∧ ∀ n, SSet.modelCategoryQuillen.I.rlp (cornerMap (c n) q) := by
  rw [show J = genJ0 ⊔ ofHoms arrJc from rfl, rlp_sup_iff, rlp_genJ0_iff]
  refine and_congr Iff.rfl ⟨fun h n _ _ j hj => ?_, fun h _ _ j hj => ?_⟩
  · obtain ⟨m⟩ := hj
    have h' : HasLiftingProperty (arrJc (n, m)) q := h _ (ofHoms.mk (n, m))
    exact (lift_spTensor_pp_iff (c n) m q).1 h'
  · obtain ⟨⟨n, m⟩⟩ := hj
    have h' := (lift_spTensor_pp_iff (c n) m q).2 (h n _ (ofHoms.mk m))
    exact h'

/-- **`J_p`-injective maps**: `J`-injective maps whose corner maps `Map(c(F_n d_s), q)` are
underlying trivial Kan fibrations for all `n` and all `s > 0` prime to `p`. -/
theorem rlp_genJp_iff (p : ℕ) {E B : SymmetricSpectrum} (q : E ⟶ B) :
    (Jp p).rlp q ↔ (levelF q ∧ ∀ n, SSet.modelCategoryQuillen.I.rlp (cornerMap (c n) q)) ∧
      ∀ (n : ℕ) (s : {s : ℕ // 0 < s ∧ Nat.Coprime s p}),
        SSet.modelCategoryQuillen.I.rlp (cornerMap (cylIncl ((freeSpectrum n).map (dPoly s.1 s.2.1))) q) := by
  rw [show Jp p = J ⊔ ofHoms (arrJp p) from rfl, rlp_sup_iff, rlp_genJ_iff]
  refine and_congr Iff.rfl ⟨fun h n s _ _ j hj => ?_, fun h _ _ j hj => ?_⟩
  · obtain ⟨m⟩ := hj
    have h' : HasLiftingProperty (arrJp p (n, m, s)) q := h _ (ofHoms.mk (n, m, s))
    exact (lift_spTensor_pp_iff _ m q).1 h'
  · obtain ⟨⟨n, m, s⟩⟩ := hj
    have h' := (lift_spTensor_pp_iff (cylIncl ((freeSpectrum n).map (dPoly s.1 s.2.1))) m q).2
      (h n s _ (ofHoms.mk m))
    exact h'

end StableAdams.SectionedFibrationClassification.SymStab
