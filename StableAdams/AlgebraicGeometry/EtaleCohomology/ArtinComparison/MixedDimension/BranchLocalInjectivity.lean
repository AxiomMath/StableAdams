module

public import Mathlib.RingTheory.RingHom.Etale
public import StableAdams.AlgebraicGeometry.Analytification.ComplexPoints.Quotient
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.FiniteProjection.AnalyticCovering
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.NormalVariety.FullFiberCohomology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Local injectivity on points from étaleness; the branch algebra over the hypersurface algebra

Let `G : ℂ[x₁, …, x_n] → A` be an algebra map and `H ∈ ℂ[x]`.

* `locInj_comap_away`: a map that becomes étale after inverting `h` is locally injective on points off `{h = 0}`;
* `HypAlg`, `hypBranch`: the hypersurface algebra `ℂ[x] ⧸ (H)` and its map to the reduced branch
  algebra `A ⧸ √(G H)`;
* `hypBranch_mk`: the value of `hypBranch` on a class; `mem_zeroSet_rad`: a point `x` with
  `x (G H) = 0` lies in the zero set of `√(G H)`.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.EtaleHomotopyType MvPolynomial

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

open AffPt

/-- **A map that is étale after inverting `h` is locally injective on points off `{h = 0}`.** -/
theorem locInj_comap_away {P S : Type} [CommRing P] [Algebra ℂ P] [CommRing S] [Algebra ℂ S]
    (ψ : P →ₐ[ℂ] S) (h : P)
    (het : ((algebraMap S (Localization.Away (ψ h))).comp (ψ : P →+* S)).Etale) (y : AffPt S)
    (hy : y (ψ h) ≠ 0) : ∃ W ∈ 𝓝 y, Set.InjOn (AffPt.comap ψ) W := by
  let ψ' : P →ₐ[ℂ] Localization.Away (ψ h) := (IsScalarTower.toAlgHom ℂ S (Localization.Away (ψ h))).comp ψ
  have hψ : IsLocalHomeomorph (AffPt.comap ψ') := isLocHomeo_comap_etale ψ' het
  obtain ⟨hemb, hrange⟩ := isOpenEmbedding_restrictAway (ψ h)
  have hyr : y ∈ Set.range (restrictAway (ψ h)) := by rw [hrange]; exact hy
  obtain ⟨z, rfl⟩ := hyr
  obtain ⟨U, hU, hUemb⟩ := (isLocalHomeomorph_iff_isOpenEmbedding_restrict.1 hψ) z
  have hfac : ∀ w, AffPt.comap ψ (restrictAway (ψ h) w) = AffPt.comap ψ' w := fun _ => rfl
  refine ⟨restrictAway (ψ h) '' U, hemb.isOpenMap.image_mem_nhds hU, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [hfac, hfac] at hab
  have := congrArg Subtype.val (hUemb.injective (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)
  exact congrArg _ this

variable {A : Type} [CommRing A] [Algebra ℂ A] {n : ℕ}

/-- The hypersurface algebra `ℂ[x] ⧸ (H)`. -/
abbrev HypAlg (H : MvPolynomial (Fin n) ℂ) : Type := MvPolynomial (Fin n) ℂ ⧸ Ideal.span {H}

/-- The reduced branch algebra `A ⧸ √(G H)` over the hypersurface algebra. -/
def hypBranch (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (H : MvPolynomial (Fin n) ℂ) :
    HypAlg H →ₐ[ℂ] A ⧸ (Ideal.span {G H}).radical :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ ℂ _).comp G) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [AlgHom.comp_apply, map_mul, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_left _ _ (Ideal.le_radical (Ideal.mem_span_singleton_self _))

lemma hypBranch_mk (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (H : MvPolynomial (Fin n) ℂ) (p : MvPolynomial (Fin n) ℂ) :
    hypBranch G H (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ (G p) := rfl

lemma mem_zeroSet_rad (G : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (H : MvPolynomial (Fin n) ℂ)
    {x : AffPt A} (hx : x (G H) = 0) : x ∈ zeroSet (Ideal.span {G H}).radical := by
  rw [← zeroSet_radical]
  intro a ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  rw [map_mul, hx, mul_zero]

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
