module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.Faithful

@[expose] public section

/-!
# Descent of maps into étale schemes along finite surjective morphisms

Stacks 41.20.2/41.20.3(1) (graph argument), in the generality
needed for finite étale targets.

**`descend_map`**: let `q : A' ⟶ A` be finite and surjective, `b : B ⟶ S` étale, `a : A ⟶ S`, and `h : A' ⟶ B` a map
over `S` (`q ≫ a = h ≫ b`) equalized by the kernel pair of `q`. Then there is a map `φ : A ⟶ B` over `S` with
`q ≫ φ = h`.

Proof: the graph `σ = (q, h) : A' ⟶ P = A ×_S B` is, after base change to `A'`, an open-immersion section `σ'` of the
étale `P' = P ×_A A' ⟶ A'`; its range is saturated for `P' ⟶ P` (points of `P' ×_P P'` and the kernel-pair
equation), so `Γ = range σ` is open (`P' ⟶ P` is closed and surjective). The étale map `Γ ⟶ A` is a monomorphism
(maps into `Γ` over `A` factor through `σ` after the surjective base change, and rigidity
`eq_of_comp_eq_of_surjective`) and surjective, hence an isomorphism (`IsOpenImmersion.of_flat_of_mono`).
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

section descend

variable {A A' B S : Scheme.{u}} (q : A' ⟶ A) [IsFinite q] [Surjective q] (b : B ⟶ S) [Etale b] (a : A ⟶ S)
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
/-- **The graph is open.** -/
lemma isOpen_range_gσ : IsOpen (Set.range (gσ q b a h hh)) := by
  have hsat : pullback.fst (pullback.fst a b) q ⁻¹' Set.range (gσ q b a h hh) = Set.range (gσ' q b a h hh) := by
    ext x
    refine ⟨mem_range_gσ' q b a h hh hk x, ?_⟩
    rintro ⟨y, rfl⟩
    exact ⟨y, by rw [← Scheme.Hom.comp_apply, pullback.lift_fst]⟩
  have hcl : IsClosed (pullback.fst (pullback.fst a b) q '' (Set.range (gσ' q b a h hh))ᶜ) :=
    (pullback.fst (pullback.fst a b) q).isClosedMap _ (gσ'_isOpenImmersion q b a h hh).isOpen_range.isClosed_compl
  have : (Set.range (gσ q b a h hh))ᶜ = pullback.fst (pullback.fst a b) q '' (Set.range (gσ' q b a h hh))ᶜ := by
    rw [← hsat, ← Set.preimage_compl, Set.image_preimage_eq _ (pullback.fst (pullback.fst a b) q).surjective]
  rw [← isClosed_compl_iff, this]
  exact hcl

include hh hk in
/-- **Descent of maps into an étale scheme along a finite surjective morphism.** -/
theorem descend_map : ∃ φ : A ⟶ B, φ ≫ b = a ∧ q ≫ φ = h := by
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

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
