module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.EtaleAcyclic.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Clopen pieces of étale-acyclic schemes

* `etale_coprod_desc`: the map `U ⨿ V ⟶ T` from two étale maps is étale.
* **`exists_clopen_nbhd`**: in an étale-acyclic scheme `T`, a closed point `p` in an open `U`
  has a clopen neighbourhood inside `U`. The Zariski cover `U ⨿ (T ∖ {p}) ⟶ T` splits, and the
  preimage of the first summand is the neighbourhood. This replaces the use of connected
  components (Hübner–Schmidt, Prop. 7.13) in the proof of their Prop. 7.14.
* `isEtaleAcyclic_restrict`: clopen subschemes of acyclic schemes are acyclic.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

variable {T : Scheme.{u}}

lemma etale_coprod_desc {Y Z : Scheme.{u}} (f : Y ⟶ T) (g : Z ⟶ T) [Etale f] [Etale g] :
    Etale (coprod.desc f g) := by
  haveI : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := RingHom.Etale)
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (coprodOpenCover.{u, 0} Y Z)]
  rintro (⟨⟩ | ⟨⟩)
  · change Etale (coprod.inl ≫ coprod.desc f g); rw [coprod.inl_desc]; infer_instance
  · change Etale (coprod.inr ≫ coprod.desc f g); rw [coprod.inr_desc]; infer_instance

lemma coprod_point_cases {Y Z : Scheme.{u}} (w : (Y ⨿ Z : Scheme.{u})) :
    (∃ y, (coprod.inl : Y ⟶ Y ⨿ Z) y = w) ∨ ∃ z, (coprod.inr : Z ⟶ Y ⨿ Z) z = w := by
  have := (isCompl_range_inl_inr Y Z).sup_eq_top
  have hw : w ∈ Set.range (coprod.inl : Y ⟶ Y ⨿ Z) ⊔ Set.range (coprod.inr : Z ⟶ Y ⨿ Z) := by
    rw [this]; trivial
  rcases hw with ⟨y, hy⟩ | ⟨z, hz⟩
  · exact Or.inl ⟨y, hy⟩
  · exact Or.inr ⟨z, hz⟩

/-- **Clopen neighbourhoods of closed points in acyclic schemes.** -/
theorem exists_clopen_nbhd (hT : IsEtaleAcyclic T) (U : T.Opens) {p : T} (hp : IsClosed {p})
    (hpU : p ∈ U) : ∃ C : Set T, IsClopen C ∧ p ∈ C ∧ C ⊆ U := by
  let O' : T.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  let f : U.toScheme ⨿ O'.toScheme ⟶ T := coprod.desc U.ι O'.ι
  haveI : Etale f := etale_coprod_desc _ _
  haveI : Surjective f := ⟨fun t => by
    by_cases ht : t = p
    · subst ht
      let x : U.toScheme := ⟨t, hpU⟩
      refine ⟨(coprod.inl : U.toScheme ⟶ U.toScheme ⨿ O'.toScheme) x, ?_⟩
      change (coprod.inl ≫ f) x = t
      rw [coprod.inl_desc]; rfl
    · let x : O'.toScheme := ⟨t, ht⟩
      refine ⟨(coprod.inr : O'.toScheme ⟶ U.toScheme ⨿ O'.toScheme) x, ?_⟩
      change (coprod.inr ≫ f) x = t
      rw [coprod.inr_desc]; rfl⟩
  obtain ⟨s, hs⟩ := hT f
  let C := s ⁻¹' Set.range (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ O'.toScheme)
  have hfs : ∀ t, f (s t) = t := fun t => by
    rw [← Scheme.Hom.comp_apply, hs]; rfl
  refine ⟨C, ?_, ?_, ?_⟩
  · have hcl : IsClopen (Set.range (coprod.inl : U.toScheme ⟶ U.toScheme ⨿ O'.toScheme)) := by
      refine ⟨?_, (coprod.inl : U.toScheme ⟶ _).isOpenEmbedding.isOpen_range⟩
      rw [← (isCompl_range_inl_inr U.toScheme O'.toScheme).symm.compl_eq]
      exact ((coprod.inr : O'.toScheme ⟶ _).isOpenEmbedding.isOpen_range).isClosed_compl
    exact hcl.preimage s.continuous
  · rcases coprod_point_cases (s p) with ⟨y, hy⟩ | ⟨z, hz⟩
    · exact ⟨y, hy⟩
    · exfalso
      have := hfs p
      rw [← hz, ← Scheme.Hom.comp_apply, coprod.inr_desc] at this
      exact z.2 this
  · rintro t ⟨y, hy⟩
    have := hfs t
    rw [← hy, ← Scheme.Hom.comp_apply, coprod.inl_desc] at this
    rw [← this]; exact y.2

/-- **Clopen subschemes of acyclic schemes are acyclic.** -/
theorem isEtaleAcyclic_restrict (hT : IsEtaleAcyclic T) (C : T.Opens) (hC : IsClosed (C : Set T)) :
    IsEtaleAcyclic C.toScheme := by
  intro W p _ _
  let C' : T.Opens := ⟨(C : Set T)ᶜ, hC.isOpen_compl⟩
  let f : W ⨿ C'.toScheme ⟶ T := coprod.desc (p ≫ C.ι) C'.ι
  haveI : Etale f := etale_coprod_desc _ _
  haveI : Surjective f := ⟨fun t => by
    by_cases ht : t ∈ C
    · obtain ⟨w, hw⟩ := p.surjective ⟨t, ht⟩
      refine ⟨(coprod.inl : W ⟶ W ⨿ C'.toScheme) w, ?_⟩
      change (coprod.inl ≫ f) w = t
      rw [coprod.inl_desc, Scheme.Hom.comp_apply, hw]; rfl
    · let x : C'.toScheme := ⟨t, ht⟩
      refine ⟨(coprod.inr : C'.toScheme ⟶ W ⨿ C'.toScheme) x, ?_⟩
      change (coprod.inr ≫ f) x = t
      rw [coprod.inr_desc]; rfl⟩
  obtain ⟨s, hs⟩ := hT f
  have hfs : ∀ t, f (s t) = t := fun t => by rw [← Scheme.Hom.comp_apply, hs]; rfl
  have hrange : Set.range (C.ι ≫ s) ⊆ Set.range (coprod.inl : W ⟶ W ⨿ C'.toScheme) := by
    rintro _ ⟨c, rfl⟩
    rcases coprod_point_cases (s (C.ι c)) with ⟨y, hy⟩ | ⟨z, hz⟩
    · exact ⟨y, by rw [hy]; rfl⟩
    · exfalso
      have := hfs (C.ι c)
      rw [← hz, ← Scheme.Hom.comp_apply, coprod.inr_desc] at this
      have h1 : z.1 = c.1 := this
      have h2 := z.2
      rw [h1] at h2
      exact h2 c.2
  let g : C.toScheme ⟶ W := IsOpenImmersion.lift coprod.inl (C.ι ≫ s) hrange
  have hg : g ≫ coprod.inl = C.ι ≫ s := IsOpenImmersion.lift_fac _ _ _
  refine ⟨g, ?_⟩
  rw [← cancel_mono C.ι, Category.assoc, Category.id_comp]
  have : g ≫ coprod.inl ≫ f = g ≫ p ≫ C.ι := by rw [coprod.inl_desc]
  rw [← this, ← Category.assoc, hg, Category.assoc, hs, Category.comp_id]

/-- Maps out of a pullback of disjoint open immersions agree. -/
lemma hom_ext_of_disjoint {U V : T.Opens} (h : Disjoint (U : Set T) (V : Set T)) {Y : Scheme.{u}}
    (a b : pullback U.ι V.ι ⟶ Y) : a = b := by
  haveI : IsEmpty ((pullback U.ι V.ι : Scheme.{u}) : Type u) := ⟨fun z => by
    have hc : pullback.fst U.ι V.ι ≫ U.ι = pullback.snd U.ι V.ι ≫ V.ι := pullback.condition
    have hz := congrArg (fun g : pullback U.ι V.ι ⟶ T => g z) hc
    simp only [Scheme.Hom.comp_apply] at hz
    have h1 : (pullback.fst U.ι V.ι z).1 = (pullback.snd U.ι V.ι z).1 := hz
    exact Set.disjoint_iff.mp h ⟨(pullback.fst U.ι V.ι z).2, h1 ▸ (pullback.snd U.ι V.ι z).2⟩⟩
  exact isInitialOfIsEmpty.hom_ext a b

/-- **A quasi-compact scheme covered by acyclic clopens is acyclic.** -/
theorem isEtaleAcyclic_of_clopen_cover [CompactSpace T]
    (hcov : ∀ w : T, ∃ C : T.Opens, IsClosed (C : Set T) ∧ w ∈ C ∧ IsEtaleAcyclic C.toScheme) :
    IsEtaleAcyclic T := by
  classical
  choose C hCc hwC hCa using hcov
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun w => (C w : Set T))
    (fun w => (C w).isOpen) fun w _ => Set.mem_iUnion.mpr ⟨w, hwC w⟩
  obtain ⟨m, e⟩ : ∃ m, Nonempty (Fin m ≃ s) := ⟨_, ⟨(s.equivFin).symm⟩⟩
  let Cf : Fin m → T.Opens := fun k => C (e.some k).1
  let D : Fin m → T.Opens := fun k =>
    ⟨(Cf k : Set T) ∩ ⋂ l ∈ Finset.univ.filter (· < k), ((Cf l : Set T)ᶜ),
      (Cf k).isOpen.inter (isOpen_biInter_finset fun l _ => (hCc _).isOpen_compl)⟩
  have hDC : ∀ k, D k ≤ Cf k := fun k _ h => h.1
  have hDdisj : ∀ k l, k ≠ l → Disjoint (D k : Set T) (D l : Set T) := by
    intro k l hkl
    rw [Set.disjoint_iff]
    rintro t ⟨⟨hk, hk'⟩, ⟨hl, hl'⟩⟩
    rcases lt_or_gt_of_ne hkl with h | h
    · exact (Set.mem_iInter₂.mp hl' k (by simp [h])) hk
    · exact (Set.mem_iInter₂.mp hk' l (by simp [h])) hl
  have hDcov : iSup D = ⊤ := by
    refine top_unique fun t _ => ?_
    obtain ⟨w, hw, htw⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ t))
    let P : Fin m → Prop := fun k => t ∈ Cf k
    have hex : ∃ k, P k := ⟨e.some.symm ⟨w, hw⟩, by
      show t ∈ C (e.some (e.some.symm ⟨w, hw⟩)).1
      rw [Equiv.apply_symm_apply]; exact htw⟩
    let S := Finset.univ.filter P
    have hSne : S.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, by simp [S, hk]⟩
    let k := S.min' hSne
    have hk : P k := (Finset.mem_filter.mp (S.min'_mem hSne)).2
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hk, Set.mem_iInter₂.mpr fun l hl => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    intro ht
    have hlS : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
    exact absurd (S.min'_le l hlS) (not_le.mpr hl)
  intro W p _ _
  choose σ hσ using fun k => (hCa (e.some k).1).lift (Cf k).ι p
  let sk : ∀ k, (D k).toScheme ⟶ W := fun k => T.homOfLE (hDC k) ≫ σ k
  let 𝒰 := T.openCoverOfIsOpenCover D hDcov
  have hf : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ sk x = pullback.snd _ _ ≫ sk y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      congr 1
      exact (cancel_mono (𝒰.f x)).mp pullback.condition
    · exact hom_ext_of_disjoint (hDdisj x y hxy) _ _
  have hsk : ∀ k : Fin m, sk k ≫ p = (D k).ι := fun k => by
    change (T.homOfLE (hDC k) ≫ σ k) ≫ p = (D k).ι
    rw [Category.assoc, hσ, Scheme.homOfLE_ι]
  refine ⟨𝒰.glueMorphisms sk hf, Scheme.Cover.hom_ext 𝒰 _ _ fun k => ?_⟩
  have hι := Scheme.Cover.ι_glueMorphisms 𝒰 sk hf k
  rw [Category.comp_id, ← Category.assoc]
  erw [hι]
  exact hsk k

end StableAdams.EtaleHomotopyType
