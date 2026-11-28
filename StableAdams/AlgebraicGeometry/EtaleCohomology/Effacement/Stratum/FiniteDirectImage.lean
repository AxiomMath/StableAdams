/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.EtaleLocal.NoetherProjectionDirectImage
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.EtaleCohomology.Effacement.Frame.IsoInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction of finite direct images, and the `ConsLoc` recursion for them

* `sigmaZ_sq`: the restriction square `σ_Z ≫ i = i' ≫ f` over a subset `Z` of the base (StratumGerm `sigmaZ`);
* `isFiniteClosed_sigmaZ`: the restriction of a finite-closed map is finite-closed;
* `bcFib_bijective_sigmaZ`: its fibres are the fibres of `f`;
* **`restrictPushIso`**: `(f_* F)|_Z ≅ (f_Z)_* (F|_{f⁻¹ Z})`, the FA-B base change (`isIso_bc_app`) for the
  restriction square;
* **`npPushPushIso`**: `npPush δ T (f_* F) ≅ (ν_{T δ} ∘ zBaseMap δ T ∘ f_Z)_* (F|_{f⁻¹{δ = 0}})` (`npPushTailIso` and `restrictPushIso`);
* **`consLoc_succ_of_push`**: for a finite direct image `f_* F`, the recursive input of `ConsLoc` is again a finite
  direct image, now of the restriction of `F` to `f⁻¹{δ = 0}`.

So the class of finite direct images of restrictions of a fixed sheaf to closed subsets is stable under the
`ConsLoc` recursion. Applied to `F = i'^* R^q σ_* k` on the stratum, every deeper level of the recursion is a
finite direct image of a restriction of the actual `R^q σ_* k`.
-/
noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite Topology Abelian StableAdams.AlgebraicPermutativeCategories
  StableAdams.EtaleHomotopyType.FiniteAnalytic

namespace StableAdams.EtaleHomotopyType.ConstructibleEffacement

variable {X Y : TopCat.{0}} (f : X ⟶ Y) (Z : Set Y)

/-- The restriction square `σ_Z ≫ i = i' ≫ f`. -/
lemma sigmaZ_sq : sigmaZ f Z ≫ zIncl (Bs := Y) Z = zIncl (Bs := X) (f ⁻¹' Z) ≫ f := rfl

/-- **The restriction of a finite-closed map over a closed set is finite-closed.** -/
theorem isFiniteClosed_sigmaZ (hf : IsFiniteClosed f) : IsFiniteClosed (sigmaZ f Z) where
  isClosedMap := hf.isClosedMap.restrictPreimage Z
  fibreSeparated := by
    intro x₁ x₂ h hne
    obtain ⟨U, V, hU, hV, h1, h2, hUV⟩ := hf.fibreSeparated (congrArg Subtype.val h)
      (fun e => hne (Subtype.ext e))
    exact ⟨Subtype.val ⁻¹' U, Subtype.val ⁻¹' V, hU.preimage continuous_subtype_val,
      hV.preimage continuous_subtype_val, h1, h2, hUV.preimage _⟩
  finite_fib z := by
    have := hf.finite_fib z.1
    refine Finite.of_injective (fun x : Fib (sigmaZ f Z) z => (⟨x.1.1, congrArg Subtype.val x.2⟩ : Fib f z.1)) ?_
    intro a b hab
    have h := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h)

/-- The fibres of the restriction are the fibres of `f`. -/
theorem bcFib_bijective_sigmaZ (z : Z) : Function.Bijective (bcFib (sigmaZ_sq f Z) z) := by
  constructor
  · intro a b hab
    have h := congrArg Subtype.val hab
    exact Subtype.ext (Subtype.ext h)
  · rintro ⟨x, hx⟩
    refine ⟨⟨⟨x, show f x ∈ Z from hx ▸ z.2⟩, Subtype.ext hx⟩, rfl⟩

/-- **Restriction of a finite direct image to a subset of the base** (FA-B base change):
`(f_* F)|_Z ≅ (f_Z)_* (F|_{f⁻¹ Z})`. -/
def restrictPushIso (hf : IsFiniteClosed f) (F : OSh X) :
    (oPull (zIncl (Bs := Y) Z)).obj ((oPush f).obj F) ≅
      (oPush (sigmaZ f Z)).obj ((oPull (zIncl (Bs := X) (f ⁻¹' Z))).obj F) :=
  have := isIso_bc_app (sigmaZ_sq f Z) hf (isFiniteClosed_sigmaZ f Z hf) (bcFib_bijective_sigmaZ f Z) F
  asIso ((bc (sigmaZ_sq f Z)).app F)

section recursion

variable {m' : ℕ} (δ : MvPolynomial (Fin (m' + 1)) ℂ)
  (T : MvPolynomial (Fin (m' + 1)) ℂ ≃ₐ[ℂ] MvPolynomial (Fin (m' + 1)) ℂ)
  {X : TopCat.{0}} (f : X ⟶ TopCat.of (Fin (m' + 1) → ℂ))

/-- **`npPush` of a finite direct image is a finite direct image of a restriction.** -/
def npPushPushIso (hf : IsFiniteClosed f) (F : OSh X) :
    npPush δ T ((oPush f).obj F) ≅ (oPush (sigmaZ f (zSet δ) ≫ zBaseMap δ T ≫ tailHom (T δ))).obj
      ((oPull (zIncl (Bs := X) (f ⁻¹' zSet δ))).obj F) :=
  npPushTailIso δ T _ ≪≫ (oPush (zBaseMap δ T ≫ tailHom (T δ))).mapIso (restrictPushIso f (zSet δ) hf F)

/-- **The `ConsLoc` recursion for finite direct images.** -/
theorem consLoc_succ_of_push {p : ℕ} (hδ0 : δ ≠ 0) (hf : IsFiniteClosed f) (F : OSh X)
    (hF : FrameLocSys p δ ((oPush f).obj F)) (hT : IsUnit (MvPolynomial.finSuccEquiv ℂ m' (T δ)).leadingCoeff)
    (hC : ConsLoc p m' ((oPush (sigmaZ f (zSet δ) ≫ zBaseMap δ T ≫ tailHom (T δ))).obj
      ((oPull (zIncl (Bs := X) (f ⁻¹' zSet δ))).obj F))) :
    ConsLoc p (m' + 1) ((oPush f).obj F) :=
  ⟨δ, hδ0, hF, T, hT, consLoc_of_iso p m' (npPushPushIso δ T f hf F).symm hC⟩

end recursion

end StableAdams.EtaleHomotopyType.ConstructibleEffacement
