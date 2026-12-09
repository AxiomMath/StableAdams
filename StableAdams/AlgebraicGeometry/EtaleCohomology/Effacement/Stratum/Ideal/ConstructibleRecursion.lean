/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Ideal.DegreeOneComparison
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.IdealStratum.NoetherProjection
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.NoetherProjectionDirectImage
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.NoetherPosition
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.IsoInvariance
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.CurveFamily.BaseCoordinateChangeCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.Ideal.DegreeOneFrameLocalSystem
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Stratum.FiniteDirectImage
import StableAdams.AlgebraicGeometry.Analytification.HypersurfaceComplement
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The `ConsLoc` recursion stays inside Noether pushforwards of ideal strata

For a sheaf `S` on `ℂ^m`, an ideal `I`, a finite `g : ℂ[y₀, …, y_{d'}] → ℂ[x] ⧸ √I` with projection
`ν = idealNu I g`, a nonzero `δ ∈ ℂ[y]` and a coordinate change `T` putting `δ` in Noether position:
* `idealLift`, `idealNext I g δ = I + (δ̃)`, where `δ̃` lifts `g δ`, so that `V(I + (δ̃)) = V(I) ∩ ν⁻¹{δ = 0}`
  (`mem_idealW_idealNext`);
* `idealNextH`, `idealNextG`: the induced finite map `ℂ[y₁, …, y_{d'}] → ℂ[x] ⧸ √(I + (δ̃))`
  (`idealNextG_finite`);
* `idealNextHomeo`: the homeomorphism `ν⁻¹{δ = 0} ≅ V(I + (δ̃))`, under which the projection of the `ConsLoc`
  recursion is `idealNu (idealNext I g δ) (idealNextG …)` (`idealNextHomeo_nu`);
* **`idealNextIso`**: the recursive input of `ConsLoc` for `ν_*(i_I^* S)` is `ν'_*(i_{I'}^* S)` for the next ideal and
  its finite projection;
* **`consLoc_idealPush`**: if every Noether pushforward of every ideal stratum restriction of `S` is generically a
  `FrameLocSys`, then all of them are `ConsLoc`;
* **`consLoc_idealPush_sigma`**, **`consLoc_idealPush_rOne`**: with `idealStratum0_frameLocSys_of_finite` and `idealStratum1_frameLocSys_of_finite`, this holds for the actual
  `σ_* 𝔽_p` and `R¹ σ_* 𝔽_p` of a finite curve family;
* `idealBotIso`: for `I = 0` and `g = mk`, the Noether pushforward is the sheaf itself on `ℂ^m`;
* **`consLoc_sigma`**, **`consLoc_rOne`**: the actual `σ_* 𝔽_p` and `R¹ σ_* 𝔽_p` on `ℂ^m` are `ConsLoc`;
* **`etKill_sigma`**, **`etKill_rOne`**: hence, by `etKill_of_consLoc`, they satisfy `EtKill` in every
  positive degree under the dimension hypothesis `IHk p (m + 1)`.

The original `x₀`, `σ` and all strata and components are kept; no dominance or coordinate hypothesis is added.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Topology Abelian MvPolynomial StableAdams.AlgebraicPermutativeCategories
  StableAdams.AlgebraicPermutativeCategories.SheafComparison StableAdams.ArithmeticFractureSquare.Serre StableAdams.AlgebraicPermutativeCategories.HigherKilling StableAdams.EtaleHomotopyType.FiniteAnalytic
  StableAdams.EtaleHomotopyType StableAdams.AlgebraicPermutativeCategories.AffPt

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

lemma idealPtHomeo_eval {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) (χ : AffPt (idealQ I))
    (f : MvPolynomial (Fin m) ℂ) :
    MvPolynomial.eval (idealPtHomeo I χ : Fin m → ℂ) f = χ (Ideal.Quotient.mk _ f) := by
  change MvPolynomial.eval (Artin.polyPtHomeo m (AffPt.comap (Ideal.Quotient.mkₐ ℂ I.radical) χ)) f = _
  rw [RDom.eval_polyPtHomeo]
  rfl

lemma idealNu_eval {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) {d : ℕ}
    (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I) (z : idealW I) (p : MvPolynomial (Fin d) ℂ) :
    MvPolynomial.eval (idealNu I g z) p = (idealPtHomeo I).symm z (g p) :=
  eval_coordMap g _ p

variable {m : ℕ} (I : Ideal (MvPolynomial (Fin m) ℂ)) {d' : ℕ}
  (g : MvPolynomial (Fin (d' + 1)) ℂ →ₐ[ℂ] idealQ I) (δ : MvPolynomial (Fin (d' + 1)) ℂ)

/-- A lift of `g δ` to `ℂ[x]`. -/
def idealLift : MvPolynomial (Fin m) ℂ := (Ideal.Quotient.mk_surjective (g δ)).choose

lemma mk_idealLift : Ideal.Quotient.mk I.radical (idealLift I g δ) = g δ :=
  (Ideal.Quotient.mk_surjective (g δ)).choose_spec

/-- **The next ideal** `I + (δ̃)`. -/
def idealNext : Ideal (MvPolynomial (Fin m) ℂ) := I ⊔ Ideal.span {idealLift I g δ}

lemma eval_idealLift (z : idealW I) :
    MvPolynomial.eval (z : Fin m → ℂ) (idealLift I g δ) = MvPolynomial.eval (idealNu I g z) δ := by
  rw [idealNu_eval]
  have h := idealPtHomeo_eval I ((idealPtHomeo I).symm z) (idealLift I g δ)
  rw [Homeomorph.apply_symm_apply, mk_idealLift] at h
  exact h

/-- `V(I + (δ̃)) = V(I) ∩ ν⁻¹{δ = 0}`. -/
theorem mem_idealW_idealNext (z : Fin m → ℂ) :
    z ∈ idealW (idealNext I g δ) ↔ z ∈ idealW I ∧ MvPolynomial.eval z (idealLift I g δ) = 0 := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (Ideal.mem_sup_left hf),
      h _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))⟩
  · rintro ⟨hI, hl⟩ f hf
    have hle : idealNext I g δ ≤ RingHom.ker (MvPolynomial.eval z) := by
      refine sup_le (fun a ha => RingHom.mem_ker.2 (hI a ha)) ?_
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact RingHom.mem_ker.2 hl
    exact RingHom.mem_ker.1 (hle hf)

lemma radical_le_idealNext : I.radical ≤ (idealNext I g δ).radical := Ideal.radical_mono le_sup_left

/-- The quotient map `ℂ[x] ⧸ √I → ℂ[x] ⧸ √(I + (δ̃))`. -/
def idealQFactor : idealQ I →ₐ[ℂ] idealQ (idealNext I g δ) :=
  Ideal.Quotient.factorₐ ℂ (radical_le_idealNext I g δ)

lemma idealQFactor_mk (f : MvPolynomial (Fin m) ℂ) :
    idealQFactor I g δ (Ideal.Quotient.mk _ f) = Ideal.Quotient.mk _ f := rfl

lemma idealQFactor_g : idealQFactor I g δ (g δ) = 0 := by
  rw [← mk_idealLift, idealQFactor_mk, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))

variable (T : MvPolynomial (Fin (d' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (d' + 1)) ℂ)

lemma idealNextH_mem (a : MvPolynomial (Fin (d' + 1)) ℂ) (ha : a ∈ Ideal.span {T δ}) :
    (((idealQFactor I g δ).comp g).comp T.symm.toAlgHom) a = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  change idealQFactor I g δ (g (T.symm (c * T δ))) = 0
  rw [map_mul, AlgEquiv.symm_apply_apply, map_mul, map_mul, idealQFactor_g, mul_zero]

/-- The map `ℂ[y] ⧸ (T δ) → ℂ[x] ⧸ √(I + (δ̃))` induced by `g ∘ T⁻¹`. -/
def idealNextH : MvPolynomial (Fin (d' + 1)) ℂ ⧸ Ideal.span {T δ} →ₐ[ℂ] idealQ (idealNext I g δ) :=
  Ideal.Quotient.liftₐ (Ideal.span {T δ}) (((idealQFactor I g δ).comp g).comp T.symm.toAlgHom)
    (idealNextH_mem I g δ T)

/-- **The next finite projection** `ℂ[y₁, …, y_{d'}] → ℂ[x] ⧸ √(I + (δ̃))`. -/
def idealNextG : MvPolynomial (Fin d') ℂ →ₐ[ℂ] idealQ (idealNext I g δ) :=
  (idealNextH I g δ T).comp (zeroBaseMap (T δ))

lemma idealNextG_X (j : Fin d') :
    idealNextG I g δ T (X j) = idealQFactor I g δ (g (T.symm (X j.succ))) := by
  change idealNextH I g δ T (Ideal.Quotient.mk _ (rename Fin.succ (X j))) = _
  rw [rename_X]
  rfl

variable {I g δ T}

theorem idealNextG_finite (hg : (g : MvPolynomial (Fin (d' + 1)) ℂ →+* idealQ I).Finite)
    (hT : IsUnit (finSuccEquiv ℂ d' (T δ)).leadingCoeff) :
    ((idealNextG I g δ T : MvPolynomial (Fin d') ℂ →ₐ[ℂ] idealQ (idealNext I g δ)) :
      MvPolynomial (Fin d') ℂ →+* idealQ (idealNext I g δ)).Finite := by
  have h1 : ((((idealQFactor I g δ).comp g).comp T.symm.toAlgHom : MvPolynomial (Fin (d' + 1)) ℂ →ₐ[ℂ] _) :
      MvPolynomial (Fin (d' + 1)) ℂ →+* idealQ (idealNext I g δ)).Finite := by
    have hT' : (T.symm.toAlgHom.toRingHom : MvPolynomial (Fin (d' + 1)) ℂ →+* MvPolynomial (Fin (d' + 1)) ℂ).Finite :=
      RingHom.Finite.of_surjective _ T.symm.surjective
    have hF : ((idealQFactor I g δ).toRingHom : idealQ I →+* idealQ (idealNext I g δ)).Finite :=
      RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective (radical_le_idealNext I g δ))
    exact hF.comp (hg.comp hT')
  have h2 : ((idealNextH I g δ T : MvPolynomial (Fin (d' + 1)) ℂ ⧸ Ideal.span {T δ} →ₐ[ℂ] _) :
      MvPolynomial (Fin (d' + 1)) ℂ ⧸ Ideal.span {T δ} →+* idealQ (idealNext I g δ)).Finite := by
    refine RingHom.Finite.of_comp_finite (f := Ideal.Quotient.mk (Ideal.span {T δ})) ?_
    exact h1
  exact RingHom.Finite.comp h2 (zeroBaseMap_finite (T δ) hT)

variable (I g δ)

lemma idealNextHomeo_mem (w : (idealNu I g ⁻¹' zSet δ : Set (idealW I))) :
    (w.1 : Fin m → ℂ) ∈ idealW (idealNext I g δ) := by
  refine (mem_idealW_idealNext I g δ _).2 ⟨w.1.2, ?_⟩
  rw [eval_idealLift]
  exact not_not.1 w.2

lemma idealNextHomeo_inv_mem (z : idealW (idealNext I g δ)) :
    (z : Fin m → ℂ) ∈ idealW I := ((mem_idealW_idealNext I g δ _).1 z.2).1

lemma idealNextHomeo_inv_mem' (z : idealW (idealNext I g δ)) :
    (⟨z.1, idealNextHomeo_inv_mem I g δ z⟩ : idealW I) ∈ (idealNu I g ⁻¹' zSet δ : Set (idealW I)) := by
  have h := (eval_idealLift I g δ ⟨z.1, idealNextHomeo_inv_mem I g δ z⟩).symm.trans
    ((mem_idealW_idealNext I g δ _).1 z.2).2
  exact not_not.2 h

/-- **The homeomorphism** `ν⁻¹{δ = 0} ≅ V(I + (δ̃))`. -/
def idealNextHomeo : TopCat.of (idealNu I g ⁻¹' zSet δ : Set (idealW I)) ≅ TopCat.of (idealW (idealNext I g δ)) where
  hom := TopCat.ofHom ⟨fun w => ⟨w.1.1, idealNextHomeo_mem I g δ w⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  inv := TopCat.ofHom ⟨fun z => ⟨⟨z.1, idealNextHomeo_inv_mem I g δ z⟩, idealNextHomeo_inv_mem' I g δ z⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  hom_inv_id := by ext w : 2; rfl
  inv_hom_id := by ext z : 2; rfl

variable (T)

lemma idealNextHomeo_comap (w : (idealNu I g ⁻¹' zSet δ : Set (idealW I))) :
    AffPt.comap (idealQFactor I g δ) ((idealPtHomeo (idealNext I g δ)).symm ((idealNextHomeo I g δ).hom w)) =
      (idealPtHomeo I).symm w.1 := by
  apply (idealPtHomeo I).injective
  rw [Homeomorph.apply_symm_apply]
  apply Subtype.ext
  funext i
  rw [idealPtHomeo_apply]
  change ((idealPtHomeo (idealNext I g δ)).symm ((idealNextHomeo I g δ).hom w))
      (Ideal.Quotient.mk _ (X i)) = _
  rw [← idealPtHomeo_apply, Homeomorph.apply_symm_apply]
  rfl

/-- **Under the homeomorphism, the projection of the recursion is the next Noether projection.** -/
theorem idealNextHomeo_nu :
    (idealNextHomeo I g δ).hom ≫ idealNuHom (idealNext I g δ) (idealNextG I g δ T) =
      sigmaZ (idealNuHom I g) (zSet δ) ≫ zBaseMap δ T ≫ tailHom (T δ) := by
  ext w j
  change AffPt.coordMap (idealNextG I g δ T) ((idealPtHomeo (idealNext I g δ)).symm ((idealNextHomeo I g δ).hom w)) j =
    MvPolynomial.eval (idealNu I g w.1) (T.symm (X j.succ))
  rw [idealNu_eval, ← idealNextHomeo_comap I g δ w]
  exact congrArg (fun a => ((idealPtHomeo (idealNext I g δ)).symm ((idealNextHomeo I g δ).hom w)) a)
    (idealNextG_X I g δ T j)

/-- **The recursive input of `ConsLoc` is the Noether pushforward of the next ideal stratum.** -/
@[no_expose] def idealNextIso (S : OSh (TopCat.of (Fin m → ℂ))) :
    (oPush (sigmaZ (idealNuHom I g) (zSet δ) ≫ zBaseMap δ T ≫ tailHom (T δ))).obj
      ((oPull (zIncl (Bs := TopCat.of (idealW I)) (idealNuHom I g ⁻¹' zSet δ))).obj ((oPull (idealIncl I)).obj S)) ≅
    (oPush (idealNuHom (idealNext I g δ) (idealNextG I g δ T))).obj ((oPull (idealIncl (idealNext I g δ))).obj S) := by
  let e := idealNextHomeo I g δ
  have hincl : zIncl (Bs := TopCat.of (idealW I)) (idealNuHom I g ⁻¹' zSet δ) ≫ idealIncl I =
      e.hom ≫ idealIncl (idealNext I g δ) := rfl
  let G := (oPull (idealIncl (idealNext I g δ))).obj S
  have p1 : (oPull (zIncl (Bs := TopCat.of (idealW I)) (idealNuHom I g ⁻¹' zSet δ))).obj
      ((oPull (idealIncl I)).obj S) ≅ (oPull e.hom).obj G :=
    ((pullCompIso _ _).app S).symm ≪≫ eqToIso (congrArg (fun f => (oPull f).obj S) hincl) ≪≫ (pullCompIso _ _).app S
  have p2 : (oPush e.hom).obj ((oPull e.hom).obj G) ≅ G :=
    ((pushIsoPull e).app _) ≪≫ ((pullEquivOfIso e).unitIso.app G).symm
  refine (oPush _).mapIso p1 ≪≫ eqToIso (by rw [← idealNextHomeo_nu I g δ T]) ≪≫ ?_
  exact (oPush (idealNuHom (idealNext I g δ) (idealNextG I g δ T))).mapIso p2

/-- **`ConsLoc` for all Noether pushforwards of ideal stratum restrictions of `S`**, given that each is generically a
`FrameLocSys`. -/
theorem consLoc_idealPush (p : ℕ) {m : ℕ} (S : OSh (TopCat.of (Fin m → ℂ)))
    (hFL : ∀ (d : ℕ) (I : Ideal (MvPolynomial (Fin m) ℂ)) (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I),
      (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite →
        ∃ δ : MvPolynomial (Fin d) ℂ, δ ≠ 0 ∧
          FrameLocSys p δ ((oPush (idealNuHom I g)).obj ((oPull (idealIncl I)).obj S))) :
    ∀ (d : ℕ) (I : Ideal (MvPolynomial (Fin m) ℂ)) (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I),
      (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite →
        ConsLoc p d ((oPush (idealNuHom I g)).obj ((oPull (idealIncl I)).obj S))
  | 0, I, g, hg => hFL 0 I g hg
  | d' + 1, I, g, hg => by
    obtain ⟨δ, hδ, hF⟩ := hFL (d' + 1) I g hg
    obtain ⟨T, hT⟩ := NP.exists_noetherPos δ hδ
    refine consLoc_succ_of_push δ T (idealNuHom I g) hδ (isFiniteClosed_idealNu hg) _ hF hT ?_
    exact consLoc_of_iso p d' (idealNextIso I g δ T S).symm
      (consLoc_idealPush p S hFL d' (idealNext I g δ) (idealNextG I g δ T) (idealNextG_finite hg hT))

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- **`ConsLoc` for every Noether pushforward of every ideal stratum restriction of the actual `σ_* 𝔽_p`.** -/
theorem consLoc_idealPush_sigma (p : ℕ) [Fact p.Prime] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (d : ℕ) (I : Ideal (MvPolynomial (Fin m) ℂ)) (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I)
    (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    ConsLoc p d ((oPush (idealNuHom I g)).obj ((oPull (idealIncl I)).obj
      ((oPush (curveSigma G')).obj (kX (ZMod p) A)))) :=
  consLoc_idealPush p _ (fun _ _ _ hg' => idealStratum0_frameLocSys_of_finite G' p hG' hH hcov hg') d I g hg

/-- **`ConsLoc` for every Noether pushforward of every ideal stratum restriction of the actual `R¹ σ_* 𝔽_p`.** -/
theorem consLoc_idealPush_rOne (p : ℕ) [Fact p.Prime] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0})
    (d : ℕ) (I : Ideal (MvPolynomial (Fin m) ℂ)) (g : MvPolynomial (Fin d) ℂ →ₐ[ℂ] idealQ I)
    (hg : (g : MvPolynomial (Fin d) ℂ →+* idealQ I).Finite) :
    ConsLoc p d ((oPush (idealNuHom I g)).obj ((oPull (idealIncl I)).obj
      (genR.{0} (curveSigma G') (kX (ZMod p) A)))) :=
  consLoc_idealPush p _ (fun _ _ _ hg' => idealStratum1_frameLocSys_of_finite G' p hG' hH hcov hg') d I g hg


section whole

variable {m : ℕ}

lemma mem_idealW_bot (z : Fin m → ℂ) : z ∈ idealW (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) := fun f hf => by
  rw [Ideal.mem_bot.1 hf, map_zero]

/-- The tautological finite projection of the whole space `V(0) = ℂ^m`. -/
abbrev idealIdG : MvPolynomial (Fin m) ℂ →ₐ[ℂ] idealQ (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) :=
  Ideal.Quotient.mkₐ ℂ _

theorem idealIdG_finite :
    ((idealIdG : MvPolynomial (Fin m) ℂ →ₐ[ℂ] idealQ (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) :
      MvPolynomial (Fin m) ℂ →+* idealQ (⊥ : Ideal (MvPolynomial (Fin m) ℂ))).Finite :=
  RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective

/-- `V(0) ≅ ℂ^m`. -/
def idealBotHomeo : TopCat.of (idealW (⊥ : Ideal (MvPolynomial (Fin m) ℂ))) ≅ TopCat.of (Fin m → ℂ) where
  hom := idealIncl ⊥
  inv := TopCat.ofHom ⟨fun z => ⟨z, mem_idealW_bot z⟩, continuous_id.subtype_mk _⟩
  hom_inv_id := by ext w : 2; rfl
  inv_hom_id := by ext z : 2; rfl

lemma idealNuHom_bot : idealNuHom (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) idealIdG = (idealBotHomeo (m := m)).hom := by
  ext w j
  change ((idealPtHomeo ⊥).symm w) (Ideal.Quotient.mk _ (X j)) = (w : Fin m → ℂ) j
  rw [← idealPtHomeo_apply, Homeomorph.apply_symm_apply]

/-- **The Noether pushforward of the whole space is the sheaf itself.** -/
def idealBotIso (S : OSh (TopCat.of (Fin m → ℂ))) :
    (oPush (idealNuHom (⊥ : Ideal (MvPolynomial (Fin m) ℂ)) idealIdG)).obj ((oPull (idealIncl ⊥)).obj S) ≅ S :=
  eqToIso (congrArg (fun f => (oPush f).obj ((oPull (idealIncl ⊥)).obj S)) idealNuHom_bot) ≪≫
    (pushIsoPull idealBotHomeo).app _ ≪≫
    ((pullEquivOfIso (idealBotHomeo (m := m))).unitIso.app S).symm

variable {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]

/-- **The actual `σ_* 𝔽_p` of a finite curve family is a recursively stratified local system.** -/
theorem consLoc_sigma (p : ℕ) [Fact p.Prime] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) :
    ConsLoc p m ((oPush (curveSigma G')).obj (kX (ZMod p) A)) :=
  consLoc_of_iso p m (idealBotIso _)
    (consLoc_idealPush_sigma p G' hG' hH hcov m ⊥ idealIdG idealIdG_finite)

/-- **The actual `R¹ σ_* 𝔽_p` of a finite curve family is a recursively stratified local system.** -/
theorem consLoc_rOne (p : ℕ) [Fact p.Prime] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) :
    ConsLoc p m (genR.{0} (curveSigma G') (kX (ZMod p) A)) :=
  consLoc_of_iso p m (idealBotIso _)
    (consLoc_idealPush_rOne p G' hG' hH hcov m ⊥ idealIdG idealIdG_finite)

/-- **Étale-local killing of the actual `σ_* 𝔽_p` in every positive degree**, under the dimension induction
hypothesis `IHk p (m + 1)`. -/
theorem etKill_sigma (p : ℕ) [Fact p.Prime] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) (hIH : IHk p (m + 1)) (n : ℕ) :
    EtKill ((oPush (curveSigma G')).obj (kX (ZMod p) A)) (n + 1) :=
  etKill_of_consLoc p m _ hIH (consLoc_sigma p G' hG' hH hcov) n

/-- **Étale-local killing of the actual `R¹ σ_* 𝔽_p` in every positive degree**, under `IHk p (m + 1)`. -/
theorem etKill_rOne (p : ℕ) [Fact p.Prime] (G' : MvPolynomial (Fin (m + 1)) ℂ →ₐ[ℂ] A)
    (hG' : (G' : MvPolynomial (Fin (m + 1)) ℂ →+* A).Finite)
    {H : MvPolynomial (Fin (m + 1)) ℂ} (hH : IsUnit (finSuccEquiv ℂ m H).leadingCoeff)
    (hcov : IsCoveringMapOn (AffPt.coordMap G') {z | MvPolynomial.eval z H ≠ 0}) (hIH : IHk p (m + 1)) (n : ℕ) :
    EtKill (genR.{0} (curveSigma G') (kX (ZMod p) A)) (n + 1) :=
  etKill_of_consLoc p m _ hIH (consLoc_rOne p G' hG' hH hcov) n

end whole

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
