module

public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.DescentData
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.FullyFaithful

@[expose] public section

/-!
# Descent of maps into étale schemes along faithfully flat quasi-compact morphisms (E3, maps)

The graph argument of `descend_map`, with the
openness of the graph obtained from the quotient-map property of flat, quasi-compact, surjective morphisms
(`AlgebraicGeometry.Flat.isQuotientMap_of_surjective`) instead of closedness of finite morphisms:

* `FlatMapDescent.descend_map_flat`: maps into an étale scheme descend along a flat, quasi-compact, surjective `q`;
* **`finiteEtaleToDescent_full_of_flat`**: for `p` flat, quasi-compact and surjective the comparison
  functor is full (and faithful by `finiteEtaleToDescent_faithful`).
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FlatMapDescent

open FiniteSurjectiveDescent

section descend

variable {A A' B S : Scheme.{u}} (q : A' ⟶ A) [Flat q] [QuasiCompact q] [Surjective q] (b : B ⟶ S) [Etale b] (a : A ⟶ S)
  (h : A' ⟶ B) (hh : q ≫ a = h ≫ b) (hk : pullback.fst q q ≫ h = pullback.snd q q ≫ h)

/-- The graph `A' ⟶ A ×_S B`. -/
noncomputable abbrev gσ : A' ⟶ pullback a b := pullback.lift q h hh

/-- Its base change, a section of `(A ×_S B) ×_A A' ⟶ A'`. -/
noncomputable abbrev gσ' : A' ⟶ pullback (pullback.fst a b) q :=
  pullback.lift (gσ q b a h hh) (𝟙 _) (by simp)

lemma gσ'_snd : gσ' q b a h hh ≫ pullback.snd _ _ = 𝟙 _ := by simp

include hk in
lemma gσ_kernel : pullback.fst q q ≫ gσ q b a h hh = pullback.snd q q ≫ gσ q b a h hh := by
  ext <;> simp [pullback.condition, hk]

instance gσ'_etale : Etale (gσ' q b a h hh) := by
  have : Etale (gσ' q b a h hh ≫ pullback.snd (pullback.fst a b) q) := by
    rw [gσ'_snd]; infer_instance
  exact Etale.of_comp _ (pullback.snd (pullback.fst a b) q)

instance gσ'_mono : Mono (gσ' q b a h hh) :=
  mono_of_mono_fac (gσ'_snd q b a h hh)

instance gσ'_isOpenImmersion : IsOpenImmersion (gσ' q b a h hh) :=
  IsOpenImmersion.of_flat_of_mono _

lemma gσ'_fst : gσ' q b a h hh ≫ pullback.fst (pullback.fst a b) q = gσ q b a h hh := by simp

include hk in
/-- **Saturation**: a point of `P'` over the graph `Γ` lies on the section. -/
lemma mem_range_gσ' (x : ↑(pullback (pullback.fst a b) q))
    (hx : pullback.fst (pullback.fst a b) q x ∈ Set.range (gσ q b a h hh)) :
    x ∈ Set.range (gσ' q b a h hh) := by
  obtain ⟨a₁, ha₁⟩ := hx
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := pullback.fst (pullback.fst a b) q) (g := pullback.fst (pullback.fst a b) q) (gσ' q b a h hh a₁) x (by
      rw [← Scheme.Hom.comp_apply, gσ'_fst, ha₁])
  have hrange : Set.range (pullback.fst (pullback.fst (pullback.fst (pullback.fst a b) q)
        (pullback.fst (pullback.fst a b) q)) (gσ' q b a h hh)) ⊆
      Set.range (pullback.fst (pullback.snd (pullback.fst (pullback.fst a b) q)
        (pullback.fst (pullback.fst a b) q)) (gσ' q b a h hh)) := by
    rintro _ ⟨w, rfl⟩
    let d₁ := pullback.fst (pullback.fst (pullback.fst a b) q) (pullback.fst (pullback.fst a b) q)
    let d₂ := pullback.snd (pullback.fst (pullback.fst a b) q) (pullback.fst (pullback.fst a b) q)
    let F := pullback.fst d₁ (gσ' q b a h hh)
    let G := pullback.snd d₁ (gσ' q b a h hh)
    let a'' := F ≫ d₂ ≫ pullback.snd (pullback.fst a b) q
    have hcond : F ≫ d₁ = G ≫ gσ' q b a h hh := pullback.condition
    have hd : d₁ ≫ pullback.fst (pullback.fst a b) q = d₂ ≫ pullback.fst (pullback.fst a b) q :=
      pullback.condition
    have hP : pullback.fst (pullback.fst a b) q ≫ pullback.fst a b = pullback.snd (pullback.fst a b) q ≫ q :=
      pullback.condition
    have hFd₂ : F ≫ d₂ ≫ pullback.fst (pullback.fst a b) q = G ≫ gσ q b a h hh := by
      rw [← hd, ← Category.assoc, hcond, Category.assoc, gσ'_fst]
    have hq : G ≫ q = a'' ≫ q := by
      calc G ≫ q = (G ≫ gσ q b a h hh) ≫ pullback.fst a b := by simp
        _ = (F ≫ d₂ ≫ pullback.fst (pullback.fst a b) q) ≫ pullback.fst a b := by rw [hFd₂]
        _ = a'' ≫ q := by simp only [a'', Category.assoc, hP]
    let κ : _ ⟶ pullback q q := pullback.lift G a'' hq
    have hσσ : G ≫ gσ q b a h hh = a'' ≫ gσ q b a h hh := by
      have e1 : G = κ ≫ pullback.fst q q := by simp [κ]
      have e2 : a'' = κ ≫ pullback.snd q q := by simp [κ]
      rw [e1, e2, Category.assoc, Category.assoc, gσ_kernel q b a h hh hk]
    have hfac : F ≫ d₂ = a'' ≫ gσ' q b a h hh := by
      apply pullback.hom_ext
      · rw [Category.assoc, hFd₂, Category.assoc, gσ'_fst, hσσ]
      · simp [a'']
    refine ⟨pullback.lift F a'' hfac w, ?_⟩
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  have hz : z ∈ Set.range (pullback.fst (pullback.fst (pullback.fst (pullback.fst a b) q)
      (pullback.fst (pullback.fst a b) q)) (gσ' q b a h hh)) := by
    rw [Scheme.Pullback.range_fst]; exact ⟨a₁, hz₁.symm⟩
  obtain ⟨w, hw⟩ := hrange hz
  refine ⟨pullback.snd (pullback.snd (pullback.fst (pullback.fst a b) q)
    (pullback.fst (pullback.fst a b) q)) (gσ' q b a h hh) w, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply, hw, hz₂]

include hk in
/-- **The graph is open** (the base change of `q` is a quotient map). -/
lemma isOpen_range_gσ : IsOpen (Set.range (gσ q b a h hh)) := by
  have hsat : pullback.fst (pullback.fst a b) q ⁻¹' Set.range (gσ q b a h hh) = Set.range (gσ' q b a h hh) := by
    ext x
    refine ⟨mem_range_gσ' q b a h hh hk x, ?_⟩
    rintro ⟨y, rfl⟩
    exact ⟨y, by rw [← Scheme.Hom.comp_apply, pullback.lift_fst]⟩
  have hq : Topology.IsQuotientMap (pullback.fst (pullback.fst a b) q) :=
    Flat.isQuotientMap_of_surjective _
  rw [← hq.isOpen_preimage, hsat]
  exact (gσ'_isOpenImmersion q b a h hh).isOpen_range

include hh hk in
/-- **Descent of maps into an étale scheme along a finite surjective morphism.** -/
theorem descend_map_flat : ∃ φ : A ⟶ B, φ ≫ b = a ∧ q ≫ φ = h := by
  let Γ : (pullback a b).Opens := ⟨Set.range (gσ q b a h hh), isOpen_range_gσ q b a h hh hk⟩
  have hΓ : Set.range Γ.ι = Set.range (gσ q b a h hh) := Scheme.Opens.range_ι Γ
  let σΓ := IsOpenImmersion.lift Γ.ι (gσ q b a h hh) hΓ.ge
  have hσΓι : σΓ ≫ Γ.ι = gσ q b a h hh := IsOpenImmersion.lift_fac _ _ _
  let e : Γ.toScheme ⟶ A := Γ.ι ≫ pullback.fst a b
  have hσe : σΓ ≫ e = q := by
    simp only [e]; rw [← Category.assoc, hσΓι]; simp
  have hfact : ∀ {T : Scheme.{u}} (t : T ⟶ A') (w : T ⟶ Γ.toScheme), w ≫ e = t ≫ q → w = t ≫ σΓ := by
    intro T t w hw
    let m : T ⟶ pullback (pullback.fst a b) q := pullback.lift (w ≫ Γ.ι) t (by simpa [e] using hw)
    have hm : Set.range m ⊆ Set.range (gσ' q b a h hh) := by
      rintro _ ⟨y, rfl⟩
      apply mem_range_gσ' q b a h hh hk
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply, ← hΓ]
      exact Set.mem_range_self _
    let l := IsOpenImmersion.lift (gσ' q b a h hh) m hm
    have hl : l ≫ gσ' q b a h hh = m := IsOpenImmersion.lift_fac _ _ _
    have ht : t = l := by
      have := congrArg (· ≫ pullback.snd (pullback.fst a b) q) hl
      simp only [Category.assoc, gσ'_snd, Category.comp_id, m, pullback.lift_snd] at this
      exact this.symm
    have hw' : l ≫ gσ q b a h hh = w ≫ Γ.ι := by
      have := congrArg (· ≫ pullback.fst (pullback.fst a b) q) hl
      simpa only [Category.assoc, gσ'_fst, m, pullback.lift_fst] using this
    rw [← cancel_mono Γ.ι, ← hw', ht, Category.assoc, hσΓι]
  have he_mono : Mono e := ⟨fun {T} u v huv => by
    have h1 := hfact (pullback.snd (u ≫ e) q) (pullback.fst (u ≫ e) q ≫ u) (by
      rw [Category.assoc, pullback.condition])
    have h2 := hfact (pullback.snd (u ≫ e) q) (pullback.fst (u ≫ e) q ≫ v) (by
      rw [Category.assoc, ← huv, pullback.condition])
    exact eq_of_comp_eq_of_surjective e (u ≫ e) u v rfl huv.symm (pullback.fst (u ≫ e) q) (h1.trans h2.symm)⟩
  have he_surj : Surjective e := ⟨fun x => by
    obtain ⟨x', rfl⟩ := q.surjective x
    exact ⟨σΓ x', by rw [← Scheme.Hom.comp_apply, hσe]⟩⟩
  have : IsOpenImmersion e := IsOpenImmersion.of_flat_of_mono e
  have : IsIso e := (isIso_iff_isOpenImmersion_and_surjective e).2 ⟨inferInstance, he_surj⟩
  refine ⟨inv e ≫ Γ.ι ≫ pullback.snd a b, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, ← pullback.condition, ← Category.assoc Γ.ι]
    exact (IsIso.inv_hom_id_assoc e a)
  · have hq' : q ≫ inv e = σΓ := by rw [← hσe, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [← Category.assoc, hq', ← Category.assoc, hσΓι]
    simp

end descend

end FlatMapDescent

namespace FiniteSurjectiveDescent

variable {X Z : Scheme.{u}} (p : X ⟶ Z) [Flat p] [QuasiCompact p] [Surjective p]

/-- **Every morphism of canonical descent data descends** along a flat, quasi-compact, surjective morphism. -/
theorem exists_descend_flat {U₁ U₂ : FiniteEtaleOver Z}
    (g : (finiteEtaleToDescent p).obj U₁ ⟶ (finiteEtaleToDescent p).obj U₂) :
    ∃ φ : U₁ ⟶ U₂, (finiteEtaleToDescent p).map φ = g := by
  have hh : pullback.fst U₁.obj.hom p ≫ U₁.obj.hom =
      ((g : Datum.Hom _ _).f.hom.left ≫ pullback.fst U₂.obj.hom p) ≫ U₂.obj.hom := by
    have hw : (g : Datum.Hom _ _).f.hom.left ≫ pullback.snd U₂.obj.hom p = pullback.snd U₁.obj.hom p :=
      Over.w (g : Datum.Hom _ _).f.hom
    rw [pullback.condition, Category.assoc, pullback.condition, ← Category.assoc]
    erw [hw]
  obtain ⟨φ, hφb, hφq⟩ := FlatMapDescent.descend_map_flat (pullback.fst U₁.obj.hom p) U₂.obj.hom U₁.obj.hom
    ((g : Datum.Hom _ _).f.hom.left ≫ pullback.fst U₂.obj.hom p) hh
    (by simpa only [Category.assoc] using kernel_eq p g)
  refine ⟨ObjectProperty.homMk (Over.homMk φ hφb), ?_⟩
  ext : 1
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  show pullback.lift (pullback.fst U₁.obj.hom p ≫ φ) (pullback.snd _ _) _ = (g : Datum.Hom _ _).f.hom.left
  apply pullback.hom_ext
  · rw [pullback.lift_fst, hφq]; rfl
  · rw [pullback.lift_snd]; exact (Over.w (g : Datum.Hom _ _).f.hom).symm

instance finiteEtaleToDescent_full_of_flat : (finiteEtaleToDescent p).Full where
  map_surjective g := exists_descend_flat p g

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
