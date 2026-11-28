module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.TensorInvariance
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Limits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.TrivialCofibration
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.TrivialCofiber
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential cone `C E = (E ⊗ Δ[1]) ⊔_{E ⊗ {1}} *` is stably trivial

For a strict sequential spectrum `E` and the tensor `E ⊗ K` (levels `Eₙ ∧ K₊`):

* `plus_mono`: `K ↦ K₊` preserves monomorphisms; `tensorRight_mono_level`: `E ⊗ j` is a levelwise
  monomorphism for every monomorphism `j` of simplicial sets;
* `endIncl E = E ⊗ (last vertex) : E ⊗ * ⟶ E ⊗ Δ[1]` is levelwise mono (`endIncl_mono`) and a level, hence
  stable, weak equivalence (`endIncl_stable`; `smash_plus_weak`, `vtx_weak`);
* `cone E := pushout (E ⊗ * ⟶ 0) (endIncl E)`, the actual pushout of strict sequential spectra, with
  `cone_isPushout`;
* **`cone_isZero`**: every sequential stable group of `cone E` vanishes (`cofiber_isZero`; the zero
  spectrum is stably trivial).
-/

open CategoryTheory Limits MonoidalCategory Simplicial

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet

/-- `K ↦ K₊` preserves monomorphisms. -/
theorem plus_mono {K L : SSet.{0}} (j : K ⟶ L) [Mono j] : Mono (plus.map j) := by
  rw [PtSSet.mono_iff_injective]
  intro k x y h
  have hj : Function.Injective (j.app k) := (NatTrans.mono_iff_mono_app j).1 inferInstance k |>
    (CategoryTheory.mono_iff_injective _).1
  cases x <;> cases y
  · rfl
  · exact absurd h (by simp [plus, typeToPointed])
  · exact absurd h (by simp [plus, typeToPointed])
  · simp only [plus, typeToPointed] at h
    exact congrArg some (hj (Option.some.inj h))

/-- `E ⊗ j` is a levelwise monomorphism. -/
theorem tensorRight_mono_level (E : Spectrum.{0}) {K L : SSet.{0}} (j : K ⟶ L) [Mono j] (n : ℕ) :
    Mono (PtSSet.toSSet.map ((tensorMapRight E j).f n)) := by
  rw [DegreewiseHammockComparison.StrictDet.mono_toSSet_iff]
  have := plus_mono j
  change Mono (smashMap (𝟙 (E.E n)) (plus.map j))
  infer_instance

/-- The end inclusion `E ⊗ * ⟶ E ⊗ Δ[1]` at the last vertex. -/
noncomputable abbrev endIncl (E : Spectrum.{0}) : tensor E (𝟙_ SSet.{0}) ⟶ tensor E Δ[1] :=
  tensorMapRight E (StablePushoutMayerVietoris.vtx 1)

instance endIncl_mono (E : Spectrum.{0}) (n : ℕ) : Mono (PtSSet.toSSet.map ((endIncl E).f n)) :=
  tensorRight_mono_level E (StablePushoutMayerVietoris.vtx 1) n

/-- The end inclusion is a stable weak equivalence. -/
theorem endIncl_stable (E : Spectrum.{0}) : IsStableWeakEquivalence (endIncl E) :=
  RelativeCategoryHammocks.levelWeak_le_stableWeak fun n => StablePushoutMayerVietoris.smash_plus_weak (E.E n) (StablePushoutMayerVietoris.vtx 1) (StablePushoutMayerVietoris.vtx_weak 1)

/-- The map to the zero spectrum. -/
noncomputable abbrev toZ (E : Spectrum.{0}) : tensor E (𝟙_ SSet.{0}) ⟶ Spectrum.zero :=
  Spectrum.toZero _

/-- **The cone** `C E = (E ⊗ Δ[1]) ⊔_{E ⊗ *} 0`. -/
noncomputable abbrev cone (E : Spectrum.{0}) : Spectrum.{0} := Limits.pushout (toZ E) (endIncl E)

theorem cone_isPushout (E : Spectrum.{0}) :
    IsPushout (toZ E) (endIncl E) (pushout.inl (toZ E) (endIncl E)) (pushout.inr (toZ E) (endIncl E)) :=
  IsPushout.of_hasPushout _ _

lemma zero_subsingleton (p : ℤ) : Subsingleton (ToType ((Spectrum.zero : Spectrum.{0}).stableHomotopyGroup p)) :=
  AddCommGrpCat.subsingleton_of_isZero (StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero Spectrum.isZero_zero p)

/-- **The cone is stably trivial.** -/
theorem cone_isZero (E : Spectrum.{0}) (q : ℤ) : IsZero ((cone E).stableHomotopyGroup q) :=
  SeqCofTrivial.cofiber_isZero (cone_isPushout E) (endIncl_stable E) zero_subsingleton q

end StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone
