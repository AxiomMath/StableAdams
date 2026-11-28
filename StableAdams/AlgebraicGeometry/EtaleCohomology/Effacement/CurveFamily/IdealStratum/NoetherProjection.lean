/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.DegreeRecursion
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.SerreLocus
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.ClosedImmersion
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.MixedDimension.SurfaceCohomologyVanishing
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.CoveringLocus
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Ideal.DegreeZeroFrameLocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.ReducedSerreLocus
import StableAdams.AlgebraicGeometry.Analytification.HypersurfaceComplement
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Noether projections of ideal strata

For a finite curve family `G' : ℂ[x₀, …, x_m] → A` and an ideal `I ⊆ ℂ[x₁, …, x_m]`, let `Q = ℂ[x₁, …, x_m] ⧸ √I`
and let `g : ℂ[y₁, …, y_d] → Q` be any finite map (Noether normalization).
* `idealPtHomeo`: the points of `Q` are `V(I)`;
* `idealPsi : Q → A ⧸ √(I · A)` and the family `idealFam g : ℂ[x₀, y] → A ⧸ √(I · A)`, finite (`idealFam_finite`);
* `idealNu g : V(I) → ℂ^d`, finite-closed (`isFiniteClosed_idealNu`), a covering over a dense Zariski open
  (`exists_isCoveringMapOn_idealNu`), with `ν ∘ ρ = σ_{idealFam g}` (`idealNu_idealRho`);
* **`exists_idealProjComp_serre`**: `ν ∘ ρ` is a Serre fibration over a dense Zariski open inside the covering locus;
* **`idealStratum0_frameLocSys_of_finite`**: for a family with covering data and every finite `g`,
  `ν_*(i_I^*(σ_* 𝔽_p))` is a `FrameLocSys` on `{δ₀ ≠ 0}` for some `δ₀ ≠ 0`.

The original `x₀`, `σ` and all components of `σ⁻¹ V(I)` are kept; no dominance or coordinate hypothesis is added.
-/
noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic StableAdams.EtaleHomotopyType

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ))

/-- The reduced coordinate ring of `V(I)`. -/
abbrev idealQ : Type := MvPolynomial (Fin m) ℂ ⧸ I.radical

/-- The points of `ℂ[x] ⧸ √I` in `ℂ^m`. -/
def idealPtMap : AffPt (idealQ I) → (Fin m → ℂ) :=
  Artin.polyPtHomeo m ∘ AffPt.comap (Ideal.Quotient.mkₐ ℂ I.radical)

theorem isClosedEmbedding_idealPtMap : IsClosedEmbedding (idealPtMap I) :=
  (Artin.polyPtHomeo m).isClosedEmbedding.comp
    (AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).1

theorem range_idealPtMap : Set.range (idealPtMap I) = idealW I := by
  ext z
  constructor
  · rintro ⟨χ, rfl⟩ f hf
    change MvPolynomial.eval (Artin.polyPtHomeo m (AffPt.comap (Ideal.Quotient.mkₐ ℂ I.radical) χ)) f = 0
    rw [RDom.eval_polyPtHomeo]
    change χ (Ideal.Quotient.mk _ f) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.le_radical hf), map_zero]
  · intro hz
    have hmem : (Artin.polyPtHomeo m).symm z ∈ Set.range (AffPt.comap (Ideal.Quotient.mkₐ ℂ I.radical)) := by
      rw [(AffPt.isClosedEmbedding_comap _ Ideal.Quotient.mk_surjective).2]
      intro a ha
      have ha' : a ∈ I.radical := Ideal.Quotient.eq_zero_iff_mem.1 ha
      obtain ⟨n, hn⟩ := ha'
      have hpow : ((Artin.polyPtHomeo m).symm z a) ^ n = 0 := by
        rw [← map_pow, ← RDom.eval_polyPtHomeo, Homeomorph.apply_symm_apply]
        exact hz _ hn
      exact IsReduced.eq_zero _ ⟨n, hpow⟩
    obtain ⟨χ, hχ⟩ := hmem
    refine ⟨χ, ?_⟩
    change Artin.polyPtHomeo m (AffPt.comap (Ideal.Quotient.mkₐ ℂ I.radical) χ) = z
    rw [hχ, Homeomorph.apply_symm_apply]

/-- **The points of `ℂ[x] ⧸ √I` are `V(I)`.** -/
def idealPtHomeo : AffPt (idealQ I) ≃ₜ idealW I :=
  ((isClosedEmbedding_idealPtMap I).isEmbedding.toHomeomorph).trans
    (Homeomorph.setCongr (range_idealPtMap I))

lemma idealPtHomeo_apply (χ : AffPt (idealQ I)) (i : Fin m) :
    (idealPtHomeo I χ : Fin m → ℂ) i = χ (Ideal.Quotient.mk _ (X i)) := rfl

instance isReduced_idealQ : IsReduced (idealQ I) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)

variable {A : Type} [CommRing A] [Algebra ℂ A] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)

lemma idealPsi_mem (a : MvPolynomial (Fin m) ℂ) (ha : a ∈ I.radical) :
    ((Ideal.Quotient.mkₐ ℂ (idealJ G' I)).comp (G'.comp (rename Fin.succ))) a = 0 := by
  obtain ⟨n, hn⟩ := ha
  refine Ideal.Quotient.eq_zero_iff_mem.2 ⟨n, ?_⟩
  rw [← map_pow]
  exact Ideal.mem_map_of_mem _ hn

/-- The map `ℂ[x] ⧸ √I → A ⧸ √(I · A)`. -/
def idealPsi : idealQ I →ₐ[ℂ] A ⧸ idealJ G' I :=
  Ideal.Quotient.liftₐ I.radical ((Ideal.Quotient.mkₐ ℂ (idealJ G' I)).comp (G'.comp (rename Fin.succ)))
    (idealPsi_mem I G')

lemma idealPsi_mk (a : MvPolynomial (Fin m) ℂ) :
    idealPsi I G' (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk (idealJ G' I) (G' (rename Fin.succ a)) := rfl

variable {d : ℕ} (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I)

/-- **The family of the stratum over a Noether projection**: `x₀ ↦ x₀`, `y_j ↦ g(y_j)`. -/
def idealFam : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] A ⧸ idealJ G' I :=
  aeval (Fin.cons (Ideal.Quotient.mk (idealJ G' I) (G' (X 0))) fun j => idealPsi I G' (g (X j)))

lemma idealFam_X_zero : idealFam I G' g (X 0) = Ideal.Quotient.mk (idealJ G' I) (G' (X 0)) := by
  simp [idealFam]

lemma idealFam_rename : (idealFam I G' g).comp (rename Fin.succ) = (idealPsi I G').comp g := by
  refine MvPolynomial.algHom_ext fun j => ?_
  simp [idealFam]

lemma idealFam_X_succ (j : Fin d) : idealFam I G' g (X j.succ) = idealPsi I G' (g (X j)) := by
  simp [idealFam]

/-- **The family of the stratum is finite.** -/
theorem idealFam_finite [Algebra.FiniteType ℂ A] (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    ((idealFam I G' g : MvPolynomial (Fin (d + 1)) ℂ →ₐ[ℂ] A ⧸ idealJ G' I) :
      MvPolynomial (Fin (d + 1)) ℂ →+* A ⧸ idealJ G' I).Finite := by
  set F : MvPolynomial (Fin (d + 1)) ℂ →+* A ⧸ idealJ G' I := (idealFam I G' g).toRingHom
  set f : MvPolynomial (Fin (m + 1)) ℂ →+* A ⧸ idealJ G' I :=
    (Ideal.Quotient.mk (idealJ G' I)).comp (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A)
  have hf : f.Finite := RingHom.Finite.comp (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective) hG'
  have hgen : ∀ i, F.IsIntegralElem (f (X i)) := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h : f (X 0) = F (X 0) := (idealFam_X_zero I G' g).symm
      rw [h]
      exact RingHom.isIntegralElem_map F
    · obtain ⟨p, hp, hpe⟩ := hg.to_isIntegral (Ideal.Quotient.mk _ (X j))
      have h : f (X j.succ) = idealPsi I G' (Ideal.Quotient.mk _ (X j)) := by
        rw [idealPsi_mk, rename_X]
        rfl
      have hc : F.comp (rename Fin.succ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ).toRingHom =
          (idealPsi I G' : idealQ I →+* A ⧸ idealJ G' I).comp (g : MvPolynomial (Fin d) ℂ →+* idealQ I) :=
        congrArg AlgHom.toRingHom (idealFam_rename I G' g)
      refine ⟨p.map (rename Fin.succ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] MvPolynomial (Fin (d + 1)) ℂ).toRingHom,
        hp.map _, ?_⟩
      rw [h, Polynomial.eval₂_map, hc]
      exact (Polynomial.hom_eval₂ p (g : MvPolynomial (Fin d) ℂ →+* idealQ I)
        (idealPsi I G' : idealQ I →+* A ⧸ idealJ G' I) _).symm.trans (by rw [hpe, map_zero])
  have hrange : ∀ q, F.IsIntegralElem (f q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c =>
      have h : f (C c) = F (C c) := by
        change Ideal.Quotient.mk _ (G' (algebraMap ℂ _ c)) = idealFam I G' g (algebraMap ℂ _ c)
        rw [AlgHom.commutes, AlgHom.commutes]
        rfl
      rw [h]
      exact RingHom.isIntegralElem_map F
    | add p q hp hq => rw [map_add]; exact RingHom.IsIntegralElem.add F hp hq
    | mul_X p i hp => rw [map_mul]; exact RingHom.IsIntegralElem.mul F hp (hgen i)
  let _ : Algebra (MvPolynomial (Fin (d + 1)) ℂ) (A ⧸ idealJ G' I) := F.toAlgebra
  let T := integralClosure (MvPolynomial (Fin (d + 1)) ℂ) (A ⧸ idealJ G' I)
  let φ : MvPolynomial (Fin (m + 1)) ℂ →+* T := f.codRestrict T.toSubsemiring fun q => hrange q
  let _ : Algebra (MvPolynomial (Fin (m + 1)) ℂ) T := φ.toAlgebra
  let _ : Algebra (MvPolynomial (Fin (m + 1)) ℂ) (A ⧸ idealJ G' I) := f.toAlgebra
  have : IsScalarTower (MvPolynomial (Fin (m + 1)) ℂ) T (A ⧸ idealJ G' I) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : F.IsIntegral := by
    intro x
    have hx : IsIntegral (MvPolynomial (Fin (m + 1)) ℂ) x := hf.to_isIntegral x
    exact isIntegral_trans (R := MvPolynomial (Fin (d + 1)) ℂ) (A := T) x (IsIntegral.tower_top hx)
  have hft : F.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℂ (MvPolynomial (Fin (d + 1)) ℂ)) ?_
    have e : F.comp (algebraMap ℂ (MvPolynomial (Fin (d + 1)) ℂ)) = algebraMap ℂ (A ⧸ idealJ G' I) :=
      (idealFam I G' g).comp_algebraMap
    rw [e]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  exact hint.to_finite hft

/-- **The Noether projection `ν : V(I) → ℂ^d`.** -/
def idealNu : idealW I → (Fin d → ℂ) := AffPt.coordMap g ∘ (idealPtHomeo I).symm

theorem continuous_idealNu : Continuous (idealNu I g) :=
  continuous_coordMap.comp (idealPtHomeo I).symm.continuous

/-- `ν` in `TopCat`. -/
def idealNuHom : TopCat.of (idealW I) ⟶ TopCat.of (Fin d → ℂ) :=
  TopCat.ofHom ⟨idealNu I g, continuous_idealNu I g⟩

lemma idealPtHomeo_comap (x : AffPt (A ⧸ idealJ G' I)) :
    idealPtHomeo I (AffPt.comap (idealPsi I G') x) = idealRho G' I x := by
  apply Subtype.ext
  funext i
  rw [idealPtHomeo_apply]
  change x (idealPsi I G' (Ideal.Quotient.mk _ (X i))) = x (Ideal.Quotient.mk (idealJ G' I) (G' (X i.succ)))
  rw [idealPsi_mk, rename_X]

/-- **`ν ∘ ρ` is the curve family of `idealFam g`.** -/
theorem idealNu_idealRho (x : AffPt (A ⧸ idealJ G' I)) :
    idealNu I g (idealRho G' I x) = curveSigma (idealFam I G' g) x := by
  rw [← idealPtHomeo_comap I G']
  funext j
  simp only [idealNu, Function.comp_apply, Homeomorph.symm_apply_apply]
  change x (idealPsi I G' (g (X j))) = x (idealFam I G' g (X j.succ))
  rw [idealFam_X_succ]

variable {I g}

/-- **`ν` is finite-closed.** -/
theorem isFiniteClosed_idealNu (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    IsFiniteClosed (idealNuHom I g) := by
  refine IsFiniteClosed.of_t2 ?_ fun b => ?_
  · exact ((isProperMap_coordMap hg).comp (idealPtHomeo I).symm.isProperMap).isClosedMap
  · have h : idealNu I g ⁻¹' {b} = idealPtHomeo I '' {χ | AffPt.coordMap g χ = b} := by
      rw [Homeomorph.image_eq_preimage_symm]
      rfl
    change (idealNu I g ⁻¹' {b}).Finite
    rw [h]
    exact (finite_fibre_coordMap hg b).image _

/-- **`ν` is a covering over a dense Zariski open.** -/
theorem exists_isCoveringMapOn_idealNu (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    ∃ h : MvPolynomial (Fin d) ℂ, h ≠ 0 ∧ IsCoveringMapOn (idealNu I g) {z | MvPolynomial.eval z h ≠ 0} := by
  obtain ⟨h, hh0, hcov⟩ := ConstructibleEffacement.exists_isCoveringMapOn_coordMap g hg
  exact ⟨h, hh0, (IsCoveringMapOn.comp_homeomorph_iff (idealPtHomeo I).symm).2 hcov⟩

/-- **`ν ∘ ρ` is a Serre fibration over a dense Zariski open inside any given one.** -/
theorem exists_idealProjComp_serre [Algebra.FiniteType ℂ A]
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) {γ : MvPolynomial (Fin d) ℂ} (hγ : γ ≠ 0) :
    ∃ δ : MvPolynomial (Fin d) ℂ, δ ≠ 0 ∧ (∀ z, MvPolynomial.eval z δ ≠ 0 → MvPolynomial.eval z γ ≠ 0) ∧
      IsSerreFibration (idealProjComp G' I (idealNu I g) (continuous_idealNu I g)
        (O := {z | MvPolynomial.eval z δ ≠ 0})) := by
  have : IsReduced (A ⧸ idealJ G' I) := (Ideal.isRadical_iff_quotient_reduced _).1 (Ideal.radical_isRadical _)
  obtain ⟨δ, hδ0, hδγ, hS⟩ := serre_nonNP (idealFam I G' g) (idealFam_finite I G' g hG' hg) hγ
  refine ⟨δ, hδ0, hδγ, ?_⟩
  set O : Set (Fin d → ℂ) := {z | MvPolynomial.eval z δ ≠ 0}
  have hset : (idealRho G' I ⁻¹' (idealNu I g ⁻¹' O) : Set (AffPt (A ⧸ idealJ G' I))) =
      fibX (idealFam I G' g) O := by
    ext x
    change idealNu I g (idealRho G' I x) ∈ O ↔ curveSigma (idealFam I G' g) x ∈ O
    rw [idealNu_idealRho]
  have e := serre_precomp_homeo hS (Homeomorph.setCongr hset)
  convert e using 1
  ext x : 1
  apply Subtype.ext
  change idealNu I g (idealRho G' I x.1) = curveSigma (idealFam I G' g) x.1
  exact idealNu_idealRho I G' g x.1

/-- **The degree-zero row on an ideal stratum is a `FrameLocSys` generically, for any Noether projection.** -/
theorem idealStratum0_frameLocSys_of_finite [Algebra.FiniteType ℂ A] (p : ℕ) [Fact p.Prime]
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    ∃ δ₀ : MvPolynomial (Fin d) ℂ, δ₀ ≠ 0 ∧ FrameLocSys p δ₀ ((oPush (idealNuHom I g)).obj
      ((oPull (zIncl (Bs := TopCat.of (Fin m → ℂ)) (idealW I))).obj
        ((oPush (curveSigma G')).obj (kX (ZMod p) A)))) := by
  obtain ⟨h, hh0, hcovν⟩ := exists_isCoveringMapOn_idealNu hg
  obtain ⟨δ, hδ0, hδh, hS⟩ := exists_idealProjComp_serre G' hG' hg hh0
  exact ⟨δ, hδ0, idealStratum0_frameLocSys G' I p (idealNuHom I g) (isFiniteClosed_idealNu hg) δ hG' hH hcov
    (hcovν.mono fun z hz => hδh z hz) hS⟩

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
