module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Basic
public import StableAdams.AlgebraicTopology.Spectra.Sequential.SimplicialEnrichment
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.LongExactSequence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.FilteredColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Stable homotopy groups of binary products and wedges

* `bijective_stableHomotopyGroupMap_prod`: for every actual binary product `P` of strict sequential spectra
  `E, F` (any limit binary fan, with its projections) and every `q : ℤ`,
  `x ↦ (π_q(p₁) x, π_q(p₂) x) : π_q P → π_q E × π_q F` is bijective. Levelwise this is the
  compact-test homeomorphism `|K × M| → |K| × |M|` and the computation of the homotopy groups of
  a product of spaces; the colimit commutes with the pair (`colimMap_pair_bijective`). No level
  fibrancy, connectivity or injectivity hypothesis.
* `bijective_stableHomotopyGroupMap_coprod`: for every actual binary coproduct (wedge) `W` of `E, F`, with its
  injections, `(a, b) ↦ π_q(i₁) a + π_q(i₂) b : π_q E × π_q F → π_q W` is bijective; this is the
  Mayer–Vietoris sequence of `sequential-stable-pushout-mayer-vietoris` for the pushout of the
  levelwise monomorphic basepoint inclusions `0 → E`, `0 → F`, with `π_* 0 = 0`.
-/

open CategoryTheory Limits MonoidalCategory
open scoped Topology.Homotopy unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts

open Spectrum PtSSet RealizationPiZero ProdSimplex

instance : PreservesLimitsOfShape (Discrete WalkingPair) PtSSet.forgetPt.{u} :=
  preservesLimitsOfShape_of_natIso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl) :
    forget Pointed.{u} ≅ PtSSet.forgetPt)

instance : PreservesLimitsOfShape (Discrete WalkingPair) PtSSet.toSSet.{u} := by
  change PreservesLimitsOfShape (Discrete WalkingPair)
    ((Functor.whiskeringRight _ _ _).obj PtSSet.forgetPt)
  infer_instance

variable {P E F : Spectrum.{u}} {p₁ : P ⟶ E} {p₂ : P ⟶ F}

/-- Levelwise, the projections of a binary product of spectra realize to a weak homotopy
equivalence `|Pₙ| → |Eₙ| × |Fₙ|`. -/
theorem isWeakHomotopyEquivalence_level_pair (hc : IsLimit (BinaryFan.mk p₁ p₂)) (n : ℕ) :
    IsWeakHomotopyEquivalence ((realMap p₁ n).f.prodMk (realMap p₂ n).f) := by
  have hl : IsLimit (BinaryFan.mk (toSSet.map (p₁.f n)) (toSSet.map (p₂.f n))) :=
    (isLimitMapConeBinaryFanEquiv (level n ⋙ toSSet) p₁ p₂)
      (isLimitOfPreserves (level n ⋙ toSSet) hc)
  let K := toSSet.obj (E.E n)
  let M := toSSet.obj (F.E n)
  let φ := hl.conePointUniqueUpToIso (CartesianMonoidalCategory.tensorProductIsBinaryProduct K M)
  have h1 : φ.hom ≫ CartesianMonoidalCategory.fst K M = toSSet.map (p₁.f n) :=
    hl.conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.left⟩
  have h2 : φ.hom ≫ CartesianMonoidalCategory.snd K M = toSSet.map (p₂.f n) :=
    hl.conePointUniqueUpToIso_hom_comp _ ⟨WalkingPair.right⟩
  have hct := (isCTHomeo_coord K M).comp
    (Homeomorph.isCTHomeo (TopCat.homeoOfIso (SSet.toTop.mapIso φ)))
  have e : ((realMap p₁ n).f.prodMk (realMap p₂ n).f) =
      ⟨coord K M ∘ TopCat.homeoOfIso (SSet.toTop.mapIso φ), hct.continuous⟩ := by
    ext z
    · change SSet.toTop.map (toSSet.map (p₁.f n)) z = SSet.toTop.map _ (SSet.toTop.map φ.hom z)
      rw [← h1, SSet.toTop.map_comp]; rfl
    · change SSet.toTop.map (toSSet.map (p₂.f n)) z = SSet.toTop.map _ (SSet.toTop.map φ.hom z)
      rw [← h2, SSet.toTop.map_comp]; rfl
  rw [e]
  exact hct.isWeakHomotopyEquivalence

lemma stableDiagramMap_app_apply {E E' : Spectrum.{u}} (f : E ⟶ E') (q : ℤ) (k : ℕ)
    (x : ToType ((E.stableDiagram q).obj k)) :
    (stableDiagramMap f q).app k x =
      Additive.ofMul (levelHom f (stableN0 q + k) (stableS0 q + k) (Additive.toMul x)) := by
  simp [stableDiagramMap]
  rfl

/-- **Stable homotopy groups of a binary product**: the projections induce a bijection
`π_q P ≅ π_q E × π_q F`, for every actual binary product and every integer `q`. -/
theorem bijective_stableHomotopyGroupMap_prod (hc : IsLimit (BinaryFan.mk p₁ p₂)) (q : ℤ) :
    Function.Bijective (fun x : ToType (P.stableHomotopyGroup q) =>
      (stableHomotopyGroupMap p₁ q x, stableHomotopyGroupMap p₂ q x)) := by
  refine colimMap_pair_bijective (stableDiagramMap p₁ q) (stableDiagramMap p₂ q) fun k => ?_
  have hw := isWeakHomotopyEquivalence_level_pair hc (stableN0 q + k)
  have hb := bijective_basedHomotopyGroupMap_pair (stableS0 q + k + 1) (realMap p₁ _).f
    (realMap p₂ _).f (realMap p₁ (stableN0 q + k)).map_pt (realMap p₂ (stableN0 q + k)).map_pt hw
  have e : (fun x : ToType ((P.stableDiagram q).obj k) =>
      ((stableDiagramMap p₁ q).app k x, (stableDiagramMap p₂ q).app k x)) =
      (Prod.map Additive.ofMul Additive.ofMul) ∘ (fun x =>
        (basedHomotopyGroupMap (realMap p₁ (stableN0 q + k)).f
            (realMap p₁ (stableN0 q + k)).map_pt x,
          basedHomotopyGroupMap (realMap p₂ (stableN0 q + k)).f
            (realMap p₂ (stableN0 q + k)).map_pt x)) ∘ Additive.toMul := by
    funext x
    simp only [stableDiagramMap_app_apply]
    rfl
  rw [e]
  exact (Additive.ofMul.bijective.prodMap Additive.ofMul.bijective).comp
    (hb.comp Additive.toMul.bijective)

/-! ### Wedges -/

lemma mono_toSSet_fromZero (E : Spectrum.{u}) (n : ℕ) :
    Mono (toSSet.map ((Spectrum.fromZero E).f n)) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro a b _
  exact Subsingleton.elim (h := (inferInstance : Subsingleton PUnit.{u + 1})) a b

lemma isInitial_to_eq (E : Spectrum.{u}) : Spectrum.isInitialZero.to E = Spectrum.fromZero E :=
  Spectrum.fromZero_ext _

variable {W : Spectrum.{u}} {i₁ : E ⟶ W} {i₂ : F ⟶ W}

/-- **Stable homotopy groups of a binary wedge**: the injections induce a bijection
`π_q E ⊕ π_q F ≅ π_q W`, `(a, b) ↦ i₁_* a + i₂_* b`, for every actual binary coproduct. -/
theorem bijective_stableHomotopyGroupMap_coprod (hc : IsColimit (BinaryCofan.mk i₁ i₂)) (q : ℤ) :
    Function.Bijective (fun x : ToType (E.stableHomotopyGroup q) ×
      ToType (F.stableHomotopyGroup q) => stableHomotopyGroupMap i₁ q x.1 + stableHomotopyGroupMap i₂ q x.2) := by
  have hP : IsPushout (Spectrum.fromZero E) (Spectrum.fromZero F) i₁ i₂ := by
    have := IsPushout.of_is_coproduct' hc Spectrum.isInitialZero
    rwa [isInitial_to_eq, isInitial_to_eq] at this
  have : ∀ n, Mono (toSSet.map ((Spectrum.fromZero F).f n)) := mono_toSSet_fromZero F
  obtain ⟨E1, E2, -, -, -⟩ := StablePushoutMayerVietoris.sequentialStablePushoutMayerVietoris hP q
  have hz : ∀ r, Subsingleton (ToType (Spectrum.zero.{u}.stableHomotopyGroup r)) :=
    fun r => subsingleton_stableHomotopyGroup_of_isZero Spectrum.isZero_zero r
  -- `psiSeq i₁ i₂ q (b, a) = i₂_* b + i₁_* a`
  have hbij : Function.Bijective (StablePushoutMayerVietoris.psiSeq i₁ i₂ q) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨x, hx⟩ := (E1 y).1 hy
      have : x = 0 := Subsingleton.elim _ _
      rw [← hx, this, map_zero]
    · intro z
      exact (E2 z).1 (Subsingleton.elim _ _)
  have e : (fun x : ToType (E.stableHomotopyGroup q) × ToType (F.stableHomotopyGroup q) =>
      stableHomotopyGroupMap i₁ q x.1 + stableHomotopyGroupMap i₂ q x.2) = StablePushoutMayerVietoris.psiSeq i₁ i₂ q ∘ Prod.swap := by
    funext x
    change _ = stableHomotopyGroupMap i₂ q x.2 + stableHomotopyGroupMap i₁ q x.1
    exact add_comm _ _
  rw [e]
  exact hbij.comp Prod.swap_bijective

end StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts
