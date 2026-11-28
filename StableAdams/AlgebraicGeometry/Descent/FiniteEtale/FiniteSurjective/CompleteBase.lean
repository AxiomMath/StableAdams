module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.BaseChange
public import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.FiniteSurjective.NilpotentThickening
import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.Tactic.Lemma
import StableAdams.RingTheory.Etale.AdicCompleteBaseChange
import StableAdams.AlgebraicGeometry.Descent.FiniteEtale.AffineBase
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The square reduction under full faithfulness; descent over complete bases (E4 step)

* `pullFE_faithful_of_meets`: `pullFE u` is faithful when every nonempty closed subset of the target meets the range
  of `u` (rigidity of maps into étale schemes on a clopen equalizer, finite maps being closed);
* `meets_of_jacobson`: this holds when the target is finite over `Spec T`, the range contains the preimage of `V(I)`
  and `I` is contained in the Jacobson radical;
* `comm_of_pull'`, `pullDatum_full'`, `pullDatum_faithful'`, **`essSurj_of_square'`**: the square reduction with
  `pullFE u` full and faithful and `pullFE uR` faithful (no surjectivity);
* **`essSurj_of_isAdicComplete`**: for `T` Noetherian and `I`-adically complete and `B` a finite `T`-algebra,
  effectivity for `Spec (T ⧸ I → B ⧸ I B)` implies effectivity for `Spec (T → B)`.
-/

universe u

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits AlgebraicGeometry

namespace StableAdams.AlgebraicPermutativeCategories

namespace FiniteSurjectiveDescent

/-! ### A topological faithfulness criterion -/

/-- **`pullFE u` is faithful** when every nonempty closed subset of the target meets the range of `u`. -/
theorem pullFE_faithful_of_meets {Y₀ Y : Scheme.{u}} (u : Y₀ ⟶ Y)
    (hmeet : ∀ Z : Set Y, IsClosed Z → Z.Nonempty → ∃ z ∈ Z, z ∈ Set.range u) : (pullFE u).Faithful where
  map_injective {U₁ U₂} φ φ' h := by
    have hl : ((pullFE u).map φ).hom.left = ((pullFE u).map φ').hom.left := by rw [h]
    have hq : pullback.fst U₁.obj.hom u ≫ φ.hom.left = pullback.fst U₁.obj.hom u ≫ φ'.hom.left := by
      have := congrArg (· ≫ pullback.fst U₂.obj.hom u) hl
      simpa [pullFE] using this
    let b := U₂.obj.hom
    let gg : U₁.obj.left ⟶ pullback b b := pullback.lift φ.hom.left φ'.hom.left
      ((Over.w φ.hom).trans (Over.w φ'.hom).symm)
    have hrange : Set.range gg ⊆ Set.range (pullback.diagonal b) := by
      by_contra hne
      have hF : (gg ⁻¹' Set.range (pullback.diagonal b))ᶜ.Nonempty := by
        rw [Set.not_subset] at hne
        obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hne
        exact ⟨x, hx⟩
      have hFc : IsClosed (gg ⁻¹' Set.range (pullback.diagonal b))ᶜ :=
        (((pullback.diagonal b).isOpenEmbedding.isOpen_range).preimage gg.continuous).isClosed_compl
      obtain ⟨z, ⟨x, hxF, rfl⟩, ⟨y, hy⟩⟩ := hmeet _ (U₁.obj.hom.isClosedMap _ hFc) (hF.image _)
      obtain ⟨w, hw₁, _⟩ := Scheme.Pullback.exists_preimage_pullback x y hy.symm
      apply hxF
      refine ⟨(pullback.fst U₁.obj.hom u ≫ φ.hom.left) w, ?_⟩
      have key : (pullback.fst U₁.obj.hom u ≫ φ.hom.left) ≫ pullback.diagonal b =
          pullback.fst U₁.obj.hom u ≫ gg := by
        apply pullback.hom_ext
        · simp [gg]
        · simp [gg, hq]
      rw [← hw₁, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, key]
    let l := IsOpenImmersion.lift (pullback.diagonal b) gg hrange
    have hlΔ : l ≫ pullback.diagonal b = gg := IsOpenImmersion.lift_fac _ _ _
    have h1 : φ.hom.left = l := by
      have := congrArg (· ≫ pullback.fst b b) hlΔ
      simpa [gg] using this.symm
    have h2 : φ'.hom.left = l := by
      have := congrArg (· ≫ pullback.snd b b) hlΔ
      simpa [gg] using this.symm
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (h1.trans h2.symm))

/-- **The meeting condition over a Jacobson-small ideal.** -/
theorem meets_of_jacobson {T : Type u} [CommRing T] (I : Ideal T) (hI : I ≤ (⊥ : Ideal T).jacobson)
    {Y₀ Y : Scheme.{u}} (u : Y₀ ⟶ Y) (q : Y ⟶ Spec (.of T)) [IsFinite q]
    (hu : ∀ y : Y, I ≤ (q y).asIdeal → y ∈ Set.range u) :
    ∀ Z : Set Y, IsClosed Z → Z.Nonempty → ∃ z ∈ Z, z ∈ Set.range u := by
  intro Z hZ hne
  have hc : IsClosed (q '' Z) := q.isClosedMap _ hZ
  obtain ⟨J, hJ⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hc
  have hJt : J ≠ ⊤ := by
    obtain ⟨z, hz⟩ := hne
    have : q z ∈ q '' Z := ⟨z, hz, rfl⟩
    rw [hJ, PrimeSpectrum.mem_zeroLocus] at this
    intro hJ'
    rw [hJ'] at this
    exact (q z).isPrime.ne_top (Ideal.eq_top_iff_one _ |>.2 (this (Submodule.mem_top)))
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJt
  have hP : (⟨m, hm.isPrime⟩ : PrimeSpectrum T) ∈ q '' Z := by
    rw [hJ, PrimeSpectrum.mem_zeroLocus]; exact hJm
  obtain ⟨z, hz, hqz⟩ := hP
  refine ⟨z, hz, hu z ?_⟩
  rw [hqz]
  exact hI.trans (sInf_le ⟨bot_le, hm⟩)

/-! ### The square reduction under full faithfulness -/

section square

variable {X Z X' Z' : Scheme.{u}} {p : X ⟶ Z} {p' : X' ⟶ Z'} (u : X' ⟶ X) (g : Z' ⟶ Z)
  (hsq : u ≫ p = p' ≫ g)

/-- **Descent compatibility is reflected** when `pullFE uR` is faithful. -/
lemma comm_of_pull' (hR : (pullFE (uR u g hsq)).Faithful) {D D' : Datum p} (f : D.V ⟶ D'.V)
    (hc : (pb (p₁ p')).map ((pb u).map f.hom) ≫ (pullθ u g hsq D'.V.obj D'.θ).hom =
      (pullθ u g hsq D.V.obj D.θ).hom ≫ (pb (p₂ p')).map ((pb u).map f.hom)) :
    (pb (p₁ p)).map f.hom ≫ D'.θ.hom = D.θ.hom ≫ (pb (p₂ p)).map f.hom := by
  let M : (pullFE (p₁ p)).obj D.V ⟶ (pullFE (p₂ p)).obj D'.V :=
    ObjectProperty.homMk ((pb (p₁ p)).map f.hom ≫ D'.θ.hom)
  let M' : (pullFE (p₁ p)).obj D.V ⟶ (pullFE (p₂ p)).obj D'.V :=
    ObjectProperty.homMk (D.θ.hom ≫ (pb (p₂ p)).map f.hom)
  suffices hMM : M = M' from congrArg (fun χ => χ.hom) hMM
  apply hR.map_injective
  refine ObjectProperty.hom_ext _ ?_
  change (pb (uR u g hsq)).map _ = (pb (uR u g hsq)).map _
  apply pb_hom_ext
  simp only [pb_map_left, pullback.lift_fst]
  -- the points `(y, r')` of `p₁^* V ×_{R p} R p'`
  let y := pullback.fst ((pb (p₁ p)).obj D.V.obj).hom (uR u g hsq)
  let r' := pullback.snd ((pb (p₁ p)).obj D.V.obj).hom (uR u g hsq)
  have hyr : y ≫ pullback.snd D.V.obj.hom (p₁ p) = r' ≫ uR u g hsq := pullback.condition
  have hv' : (y ≫ pullback.fst D.V.obj.hom (p₁ p)) ≫ D.V.obj.hom = (r' ≫ p₁ p') ≫ u := by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hyr, Category.assoc, Category.assoc, uR_p₁]
  let v' : _ ⟶ ((pb u).obj D.V.obj).left := pullback.lift (y ≫ pullback.fst _ _) (r' ≫ p₁ p') hv'
  have hv'h : v' ≫ ((pb u).obj D.V.obj).hom = r' ≫ p₁ p' := pullback.lift_snd _ _ _
  have H1 := congrArg (· ≫ pullback.fst D'.V.obj.hom u)
    ((comm_iff_act ((pb u).obj D.V.obj) _ _ ((pb u).map f.hom)).1 hc v' r' hv'h)
  simp only [act_pull_fst, Category.assoc, pb_map_left, pullback.lift_fst, act_pull_fst_assoc] at H1
  have e1 : v' ≫ pullback.fst D.V.obj.hom u = y ≫ pullback.fst _ _ := pullback.lift_fst _ _ _
  change y ≫ ((pb (p₁ p)).map f.hom ≫ D'.θ.hom).left = y ≫ (D.θ.hom ≫ (pb (p₂ p)).map f.hom).left
  have hsnd : ∀ N : (pb (p₁ p)).obj D.V.obj ⟶ (pb (p₂ p)).obj D'.V.obj,
      N.left ≫ pullback.snd D'.V.obj.hom (p₂ p) = pullback.snd D.V.obj.hom (p₁ p) := fun N => Over.w N
  refine pullback.hom_ext (f := D'.V.obj.hom) (g := p₂ p) ?_ ?_
  · simp only [Over.comp_left, Category.assoc]
    rw [left_fst_eq_act D'.V.obj D'.θ.hom, comp_act, comp_act]
    simp only [pb_map_left, pullback.lift_fst, pullback.lift_snd]
    rw [← Category.assoc (D.θ.hom.left), left_fst_eq_act D.V.obj D.θ.hom, comp_act_assoc]
    rw [act_congr _ _ (v' := v' ≫ pullback.fst D.V.obj.hom u ≫ f.hom.left) (by simp [v'])
      hyr, act_congr _ _ (v' := v' ≫ pullback.fst D.V.obj.hom u) (by simp [v']) hyr]
    simpa only [Category.assoc] using H1
  · rw [Category.assoc, hsnd, Category.assoc, hsnd]

theorem pullDatum_faithful' (hF : (pullFE u).Faithful) : (pullDatum u g hsq).Faithful where
  map_injective {D D'} φ ψ hφψ := by
    ext : 1
    exact hF.map_injective (congrArg (fun χ => (χ : Datum.Hom _ _).f) hφψ)

theorem pullDatum_full' (hF : (pullFE u).Full) (hR : (pullFE (uR u g hsq)).Faithful) :
    (pullDatum u g hsq).Full where
  map_surjective {D D'} ψ := by
    obtain ⟨f, hf⟩ := hF.map_surjective (ψ : Datum.Hom _ _).f
    have hc := (ψ : Datum.Hom _ _).comm
    rw [← hf] at hc
    exact ⟨⟨f, comm_of_pull' u g hsq hR f hc⟩, by ext : 1; exact hf⟩

/-- **The square reduction under full faithfulness.** If `pullFE u` is fully faithful, `pullFE uR` faithful and
`pullFE g` essentially surjective, effectivity for `p'` implies effectivity for `p`. -/
theorem essSurj_of_square' (hF : (pullFE u).Full) (hF' : (pullFE u).Faithful)
    (hR : (pullFE (uR u g hsq)).Faithful) [(pullFE g).EssSurj] [(finiteEtaleToDescent p').EssSurj] :
    (finiteEtaleToDescent p).EssSurj where
  mem_essImage D := by
    have := pullDatum_full' u g hsq hF hR
    have := pullDatum_faithful' u g hsq hF'
    let D' := (pullDatum u g hsq).obj D
    let U' := (finiteEtaleToDescent p').objPreimage D'
    let e' : (finiteEtaleToDescent p').obj U' ≅ D' := (finiteEtaleToDescent p').objObjPreimageIso D'
    let U := (pullFE g).objPreimage U'
    let eU : (pullFE g).obj U ≅ U' := (pullFE g).objObjPreimageIso U'
    let E : (pullDatum u g hsq).obj ((finiteEtaleToDescent p).obj U) ≅ (pullDatum u g hsq).obj D :=
      canPull u g hsq U ≪≫ (finiteEtaleToDescent p').mapIso eU ≪≫ e'
    exact ⟨U, ⟨(Functor.FullyFaithful.ofFullyFaithful (pullDatum u g hsq)).preimageIso E⟩⟩

end square

/-! ### Descent over a complete base -/

section complete

variable {T : Type u} [CommRing T] (I : Ideal T)
  (B : Type u) [CommRing B] [Algebra T B]

/-- The closed fibre of the cover `Spec (B ⧸ I B) ⟶ Spec (T ⧸ I)`. -/
noncomputable abbrev fibreHom : Spec (.of (B ⧸ I.map (algebraMap T B))) ⟶ Spec (.of (T ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (Ideal.quotientMap _ (algebraMap T B) Ideal.le_comap_map))

/-- The cover `Spec B ⟶ Spec T`. -/
noncomputable abbrev coverHom : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of T) :=
  Spec.map (CommRingCat.ofHom (algebraMap T B))

lemma fibre_sq : iQ (I.map (algebraMap T B)) ≫ coverHom B = fibreHom I B ≫ iQ I := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

lemma range_iQ_map (y : Spec (CommRingCat.of B)) (hy : I ≤ (coverHom B y).asIdeal) :
    y ∈ Set.range (iQ (I.map (algebraMap T B))) := by
  have : y ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.map (algebraMap T B)))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    intro b hb
    exact (Ideal.map_le_iff_le_comap.2 hy) hb
  obtain ⟨z, hz⟩ := this
  exact ⟨z, hz⟩

/-- **Descent over a complete Noetherian base.** Effectivity for the closed fibre implies effectivity. -/
theorem essSurj_of_isAdicComplete [IsNoetherianRing T] [IsAdicComplete I T] [Module.Finite T B]
    [(finiteEtaleToDescent (fibreHom I B)).EssSurj] :
    (finiteEtaleToDescent (coverHom (T := T) B)).EssSurj := by
  have hB : IsNoetherianRing B := IsNoetherianRing.of_finite T B
  have : IsAdicComplete (I.map (algebraMap T B)) B := isAdicComplete_map_of_finite I B
  have hE := pullFE_iQ_isEquivalence_of_isAdicComplete (I.map (algebraMap T B))
  have hET := pullFE_iQ_isEquivalence_of_isAdicComplete I
  have hjac : I ≤ (⊥ : Ideal T).jacobson := IsAdicComplete.le_jacobson_bot I
  have : IsFinite (coverHom (T := T) B) := (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  have hR : (pullFE (uR (iQ (I.map (algebraMap T B))) (iQ I) (fibre_sq I B))).Faithful := by
    apply pullFE_faithful_of_meets
    refine meets_of_jacobson I hjac _ (p₁ (coverHom (T := T) B) ≫ coverHom (T := T) B) (fun y hy => ?_)
    rw [uR, Scheme.Pullback.range_map]
    refine ⟨range_iQ_map I B _ ?_, range_iQ_map I B _ ?_⟩
    · simpa using hy
    · have hc : (p₂ (coverHom (T := T) B) ≫ coverHom (T := T) B) y =
          (p₁ (coverHom (T := T) B) ≫ coverHom (T := T) B) y := by
        rw [pullback.condition]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at hc
      change I ≤ (coverHom (T := T) B (pullback.snd (coverHom (T := T) B) (coverHom (T := T) B) y)).asIdeal
      rw [hc]
      simpa using hy
  exact essSurj_of_square' (iQ (I.map (algebraMap T B))) (iQ I) (fibre_sq I B) inferInstance inferInstance hR

end complete

end FiniteSurjectiveDescent

end StableAdams.AlgebraicPermutativeCategories
