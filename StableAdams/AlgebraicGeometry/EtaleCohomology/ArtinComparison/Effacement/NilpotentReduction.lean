module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.Effacement.Basic
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.Geometry.ComplexAnalytic.RiemannExistence.Reduction.NilpotentEssSurj
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Higher killing reduces to reduced affine schemes

* `pt_map_bijective`: for a surjection `θ : S ⟶ S'` with nilpotent kernel, `Spec S' → Spec S` is bijective on
  complex points (points of `S` kill nilpotents);
* **`higherKill_of_nil`**: for `ψ : ℂ → S` with nilpotent nilradical, higher killing on
  `Spec (S ⧸ nilradical S)` implies higher killing on `Spec S`. A killing étale surjection `W ⟶ Spec (S ⧸ N)` is
  covered by affine opens `Spec Γⱼ` with `Γⱼ` étale over `S ⧸ N`; each `Γⱼ` lifts to an étale `S`-algebra `Aⱼ`
  (`StableAdams.EtaleHomotopyType.Artin.LiftAlg`, from a submersive presentation of relative dimension `0`) with a surjection
  `Aⱼ → Γⱼ` of nilpotent kernel. The class dies on every `Spec Aⱼ`, and the `Spec Aⱼ` cover `Spec S`;
* `higherKill_iso`: `HigherKill` is invariant under isomorphism over `Spec ℂ`;
* `affCoef`, `affModelIso`: an affine `Z` over `Spec ℂ` is isomorphic to the spectrum of `Γ(Z, ⊤)`
  with its coefficient map `affCoef Z`.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TopCat

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.ConstCoh

/-! ### Points under a nil-surjection -/

section pts

variable {S S' : CommRingCat.{0}} (ψ : CommRingCat.of ℂ ⟶ S) (θ : S ⟶ S')

lemma pt_map_bijective (hs : Function.Surjective θ) (hk : RingHom.ker θ.hom ≤ nilradical S)
    (s' : Spec S' ⟶ SpecC) (hs' : Spec.map θ ≫ Spec.map ψ = s') :
    Function.Bijective (Pt.map s' (Spec.map θ) hs') := by
  constructor
  · intro x₁ x₂ h
    apply Subtype.ext
    have h' : x₁.1 ≫ Spec.map θ = x₂.1 ≫ Spec.map θ := congrArg Subtype.val h
    rw [← Spec.map_preimage x₁.1, ← Spec.map_preimage x₂.1, ← Spec.map_comp, ← Spec.map_comp] at h'
    have h'' := Spec.map_injective h'
    rw [← Spec.map_preimage x₁.1, ← Spec.map_preimage x₂.1]
    congr 1
    ext b
    obtain ⟨a, rfl⟩ := hs b
    exact congrArg (fun φ : S ⟶ CommRingCat.of ℂ => φ.hom a) h''
  · intro y
    set χ := Spec.preimage y.1 with hχ
    have hχψ : ψ ≫ χ = 𝟙 _ := by
      apply Spec.map_injective
      rw [Spec.map_comp, hχ, Spec.map_preimage, y.2, Spec.map_id]
    have hkill : ∀ a ∈ RingHom.ker θ.hom, χ.hom a = 0 := by
      intro a ha
      obtain ⟨n, hn⟩ := hk ha
      have : χ.hom a ^ n = 0 := by rw [← map_pow, hn, map_zero]
      exact IsNilpotent.eq_zero ⟨n, this⟩
    let χ' : S' ⟶ CommRingCat.of ℂ := CommRingCat.ofHom
      ((Ideal.Quotient.lift (RingHom.ker θ.hom) χ.hom hkill).comp
        (RingHom.quotientKerEquivOfSurjective hs).symm.toRingHom)
    have hθχ' : θ ≫ χ' = χ := by
      ext a
      change Ideal.Quotient.lift _ χ.hom hkill ((RingHom.quotientKerEquivOfSurjective hs).symm (θ.hom a)) = _
      have : (RingHom.quotientKerEquivOfSurjective hs).symm (θ.hom a) = Ideal.Quotient.mk _ a := by
        rw [RingEquiv.symm_apply_eq]; rfl
      rw [this, Ideal.Quotient.lift_mk]
    refine ⟨⟨Spec.map χ', ?_⟩, ?_⟩
    · rw [← hs', ← Category.assoc, ← Spec.map_comp, hθχ', ← Spec.map_comp, hχψ, Spec.map_id]
    · apply Subtype.ext
      change Spec.map χ' ≫ Spec.map θ = y.1
      rw [← Spec.map_comp, hθχ', hχ, Spec.map_preimage]

end pts

/-! ### The nil reduction -/

section nil

variable (p : ℕ) [Fact p.Prime] (S : CommRingCat.{0}) (ψ : CommRingCat.of ℂ ⟶ S)

/-- The quotient map `S ⟶ S ⧸ nilradical S`. -/
abbrev mkN : S ⟶ CommRingCat.of (S ⧸ nilradical S) := CommRingCat.ofHom (Ideal.Quotient.mk _)

/-- The affine scheme `Spec S` over `Spec ℂ`. -/
abbrev ZS : Over SpecC := Over.mk (Spec.map ψ)

/-- Its reduction `Spec (S ⧸ nilradical S)`. -/
abbrev Zr : Over SpecC := Over.mk (Spec.map (ψ ≫ mkN S))

/-- The reduction morphism. -/
def redι : Zr S ψ ⟶ ZS S ψ := Over.homMk (Spec.map (mkN S)) (Spec.map_comp _ _).symm

lemma redι_surjective : Function.Surjective (redι S ψ).left := by
  intro z
  have hz : z ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (nilradical S))) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
      Ideal.mk_ker, (PrimeSpectrum.zeroLocus_eq_univ_iff _).2 le_rfl]
    exact Set.mem_univ _
  obtain ⟨z', rfl⟩ := hz
  exact ⟨z', rfl⟩

variable {S ψ}

/-- **Higher killing on `Spec S` from higher killing on its reduction.** -/
theorem higherKill_of_nil (hN : IsNilpotent (nilradical S)) (h : HigherKill p (Zr S ψ)) :
    HigherKill p (ZS S ψ) := by
  intro q c
  obtain ⟨W, g, hge, hgs, hc⟩ := h q (Hmap (ZMod p) (toSSet.map (ptFunctor.map (redι S ψ))) (q + 2) c)
  let 𝒰 := W.left.affineOpenCover
  have key : ∀ j : 𝒰.I₀, ∃ (V : Over SpecC) (u : V ⟶ ZS S ψ), Etale u.left ∧
      Hmap (ZMod p) (toSSet.map (ptFunctor.map u)) (q + 2) c = 0 ∧
      ∀ v : Spec (𝒰.X j), ∃ w : V.left, u.left w = (redι S ψ).left (g.left (𝒰.f j v)) := by
    intro j
    set Γj := 𝒰.X j
    let φ : CommRingCat.of (S ⧸ nilradical S) ⟶ Γj := Spec.preimage (𝒰.f j ≫ g.left)
    have hφ : Spec.map φ = 𝒰.f j ≫ g.left := Spec.map_preimage _
    have hétφ : φ.hom.Etale := by
      have : Etale (𝒰.f j ≫ g.left) := by haveI := hge; infer_instance
      rw [← hφ] at this
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).1 this
    letI : Algebra (S ⧸ nilradical S) Γj := φ.hom.toAlgebra
    haveI hét : Algebra.Etale (S ⧸ nilradical S) Γj := RingHom.etale_algebraMap.1 hétφ
    letI : Algebra S Γj := Algebra.compHom Γj (Ideal.Quotient.mk (nilradical S))
    haveI : IsScalarTower S (S ⧸ nilradical S) Γj := IsScalarTower.of_algebraMap_eq fun _ => rfl
    rw [Algebra.Etale.iff_isStandardSmoothOfRelativeDimension_zero] at hét
    obtain ⟨ι, σ, _, _, P, hP⟩ := hét.out
    let A := Artin.LiftAlg P
    haveI hA : Algebra.Etale S A := Artin.etale_liftAlg hN P hP
    let α : S ⟶ CommRingCat.of A := CommRingCat.ofHom (algebraMap S A)
    let θ : CommRingCat.of A ⟶ Γj := CommRingCat.ofHom (Artin.liftθ P).toRingHom
    have hαθ : α ≫ θ = mkN S ≫ φ := by
      ext a
      exact (Artin.liftθ P).commutes a
    let V : Over SpecC := Over.mk (Spec.map (ψ ≫ α))
    let u : V ⟶ ZS S ψ := Over.homMk (Spec.map α) (Spec.map_comp _ _).symm
    have hWg : W.hom = g.left ≫ Spec.map (ψ ≫ mkN S) := (Over.w g).symm
    have hm : Spec.map θ ≫ Spec.map (ψ ≫ α) = 𝒰.f j ≫ W.hom := by
      rw [hWg, ← Category.assoc, ← hφ, ← Spec.map_comp, ← Spec.map_comp, Category.assoc, hαθ,
        Category.assoc]
    let V' : Over SpecC := Over.mk (𝒰.f j ≫ W.hom)
    let m : V' ⟶ V := Over.homMk (Spec.map θ) hm
    let e : V' ⟶ W := Over.homMk (𝒰.f j) rfl
    have hsq : m ≫ u = e ≫ g ≫ redι S ψ := by
      ext1
      change Spec.map θ ≫ Spec.map α = 𝒰.f j ≫ g.left ≫ Spec.map (mkN S)
      rw [← Spec.map_comp, hαθ, Spec.map_comp, hφ, Category.assoc]
    have hiso : IsIso (ptFunctor.map m) := by
      have hθs : Function.Surjective θ := Artin.liftθ_surjective P
      have hθk : RingHom.ker θ.hom ≤ nilradical (CommRingCat.of A) := by
        obtain ⟨n, hn⟩ := Artin.isNilpotent_ker_liftθ hN P
        intro a ha
        refine ⟨n, ?_⟩
        change a ∈ RingHom.ker (Artin.liftθ P : A →+* Γj) at ha
        have h2 := Ideal.pow_mem_pow ha n
        rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot] at h2
        exact h2
      haveI : IsClosedImmersion (Spec.map θ) := IsClosedImmersion.spec_of_surjective θ hθs
      apply TopCat.isIso_of_bijective_of_isClosedMap
      · exact pt_map_bijective (ψ ≫ α) θ hθs hθk _ hm
      · exact (isClosedEmbedding_Pt_map_of_isClosedImmersion (Spec.map (ψ ≫ α)) (Spec.map θ) _
          hm).isClosedMap
    refine ⟨V, u, ?_, ?_, ?_⟩
    · change Etale (Spec.map α)
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 hA)
    · haveI : IsIso (toSSet.map (ptFunctor.map m)) := Functor.map_isIso _ _
      apply (Hmap_bijective_of_isIso (k := ZMod p) (toSSet.map (ptFunctor.map m)) (q + 2)).1
      rw [← Hmap_comp_apply, ← Functor.map_comp, ← Functor.map_comp, hsq, Functor.map_comp,
        Functor.map_comp, Functor.map_comp, Functor.map_comp, Hmap_comp_apply, Hmap_comp_apply, hc,
        map_zero, map_zero]
    · intro v
      refine ⟨m.left v, ?_⟩
      have := congrArg (fun f : V' ⟶ ZS S ψ => f.left v) hsq
      simp only [Over.comp_left, Scheme.Hom.comp_apply] at this
      exact this
  choose V u hue hu0 hsurj using key
  refine killable_of_cover (m := q + 1) (ZS S ψ) V u hue ?_ c fun j => (hu0 j) ▸ killable_zero _ _
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨z', rfl⟩ := redι_surjective S ψ z
  obtain ⟨w, rfl⟩ := hgs.surj z'
  have hw : w ∈ ⋃ j, Set.range (𝒰.f j) := by
    change w ∈ ⋃ j, Set.range (𝒰.openCover.f j)
    rw [𝒰.openCover.iUnion_range]; exact Set.mem_univ _
  obtain ⟨j, v, rfl⟩ := Set.mem_iUnion.1 hw
  obtain ⟨x, hx⟩ := hsurj j v
  exact Set.mem_iUnion.2 ⟨j, x, hx⟩

end nil

/-! ### Isomorphism invariance and the general affine reduction -/

variable {p : ℕ} [Fact p.Prime]

/-- **`HigherKill` is invariant under isomorphism over `Spec ℂ`.** -/
theorem higherKill_iso {Z Z' : Over SpecC} (e : Z ≅ Z') (h : HigherKill p Z') : HigherKill p Z := by
  haveI : IsIso e.inv.left := (Over.forget SpecC).map_isIso e.inv
  exact fun q c => killable_of_comp e.inv (by infer_instance) (by infer_instance) c (h q _)

/-- The coefficient map of the affine model `Z ≅ Spec Γ(Z, ⊤)`. -/
def affCoef (Z : Over SpecC) [IsAffine Z.left] : CommRingCat.of ℂ ⟶ Γ(Z.left, ⊤) :=
  Spec.preimage (Z.left.isoSpec.inv ≫ Z.hom)

/-- **The affine model** `Z ≅ Spec Γ(Z, ⊤)` over `Spec ℂ`. -/
def affModelIso (Z : Over SpecC) [IsAffine Z.left] : Z ≅ ZS Γ(Z.left, ⊤) (affCoef Z) :=
  Over.isoMk Z.left.isoSpec (by
    change Z.left.isoSpec.hom ≫ Spec.map (affCoef Z) = Z.hom
    rw [affCoef, Spec.map_preimage, Iso.hom_inv_id_assoc])

lemma affCoef_finiteType (Z : Over SpecC) [IsAffine Z.left] [LocallyOfFiniteType Z.hom] :
    (affCoef Z).hom.FiniteType := by
  have : LocallyOfFiniteType (Spec.map (affCoef Z)) := by
    rw [affCoef, Spec.map_preimage]; infer_instance
  exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1 this

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
