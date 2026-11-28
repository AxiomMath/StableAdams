module

public import StableAdams.AlgebraicTopology.Spectra.Homology.EilenbergMacLane
import StableAdams.AlgebraicTopology.Localization.Spectra.EilenbergMacLane
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Monoidal.Flat
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.LevelFibrationComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfCofibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coefficient homology with `p`-local coefficients inverts `p`-local equivalences

Let `A` be a commutative ring in which every `s > 0` prime to `p` acts bijectively (`PLocalCoef p A`; this holds for
`R = ℤ_(p)` and, for `p` prime, for `k = 𝔽_p`; `p = 2` included).

* **`homology_jpLocal`**: the `ω`-representative of `HA ∧ QE` is `J_p`-fibrant, because its stable groups
  are the `A`-modules `H_*(E; A)` (criterion `rlp_genJp_terminal_iff_smul`);
* **`hmapA_bijective_of_WJp`**: for every `p`-local equivalence `f` (`WJp p f`, not only stable equivalences)
  and every `i : ℤ`, `H_i(f; A)` is bijective. The proof is `WOmega_of_WJp_of_local`
  applied to `HA ◁ Q f`, made `p`-local through `QHA ◁ Qf` (`whiskerLeft_WJp_of_cof`).

This is the transfer of the ordinary finite-cell homology calculations to the `p`-local category (localized cells
and `W_{J_p}` equivalences); it asserts nothing about `p`-local compactness.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj

set_option backward.isDefEq.respectTransparency false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.ModStab
open StableAdams.SectionedFibrationClassification.CWedge StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel
open StableAdams.SmashingLocalization StableAdams.MonoidalStableHomotopyCategory StableAdams.SymmetricMonoidalLocalization.CentralMonoidal
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric

/-- `A` is `p`-local: every `s > 0` prime to `p` acts bijectively on `A`. -/
def PLocalCoef (p : ℕ) (A : Type) [CommRing A] : Prop :=
  ∀ s : ℕ, 0 < s → Nat.Coprime s p → Function.Bijective (fun x : A => s • x)

theorem plocal_R (p : ℕ) [Fact p.Prime] : PLocalCoef p (StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
  fun s hs hsp => StableAdams.AlgebraicPermutativeCategories.RankLocal.smul_bijective_R p s hs hsp

/-- Multiplication by a unit of `A` is bijective on every `A`-module. -/
theorem unit_smul_bijective {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M] (u : A) (hu : IsUnit u) :
    Function.Bijective (fun x : M => u • x) := by
  obtain ⟨v, hv⟩ := hu.exists_left_inv
  have hv' : u * v = 1 := by rw [mul_comm]; exact hv
  refine ⟨fun x y hxy => ?_, fun y => ⟨v • y, ?_⟩⟩
  · have h := congrArg (fun z : M => v • z) hxy
    simp only [smul_smul, hv, one_smul] at h
    exact h
  · change u • v • y = y
    rw [smul_smul, hv', one_smul]

/-- On an `A`-module over a `p`-local ring, every `s > 0` prime to `p` acts bijectively. -/
theorem module_smul_bijective {p : ℕ} {A : Type} [CommRing A] (hA : PLocalCoef p A) {M : Type} [AddCommGroup M]
    [Module A M] (s : ℕ) (hs : 0 < s) (hsp : Nat.Coprime s p) : Function.Bijective (fun x : M => s • x) := by
  obtain ⟨t, ht⟩ := (hA s hs hsp).2 1
  have ht' : (s : A) * t = 1 := by rw [← nsmul_eq_mul]; exact ht
  have hu : IsUnit (s : A) := IsUnit.of_mul_eq_one _ ht'
  have e : (fun x : M => s • x) = fun x => (s : A) • x := by
    funext x; rw [Nat.cast_smul_eq_nsmul]
  rw [e]
  exact unit_smul_bijective _ hu

variable (p : ℕ)

/-- The replacement map of a `p`-local equivalence is a `p`-local equivalence. -/
theorem cofRep_map_WJp {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WJp p f) : WJp p (cofRep.map f) := by
  have hq : ∀ Z : SymmetricSpectrum, WJp p (cofRepπ.app Z) := fun Z =>
    levelW_le_WJp p _ (levelW_of_rlp_genI (cofRepπ_rlp Z))
  refine (WJp p).of_postcomp _ (cofRepπ.app Y) (hq Y) ?_
  rw [cofRepπ.naturality]
  exact (WJp p).comp_mem _ _ (hq X) hf

/-- `K ◁ Qf` is a `p`-local equivalence for every spectrum `K`. -/
theorem whiskerHom_WJp (K : SymmetricSpectrum) {X Y : SymmetricSpectrum} (f : X ⟶ Y) (hf : WJp p f) :
    WJp p (K ◁ cofRep.map f) := by
  have h1 : WJp p (cofRep.obj K ◁ cofRep.map f) :=
    whiskerLeft_WJp_of_cof p (cofRep_cofibrant K) _ (cofRep_cofibrant X) (cofRep_cofibrant Y) (cofRep_map_WJp p f hf)
  have hq : ∀ Z : SymmetricSpectrum, WJp p (cofRepπ.app K ▷ cofRep.obj Z) := fun Z =>
    WOmega_le_WJp p _ (whiskerRight_WOmega_of_cof' (cofRep_cofibrant Z) _ (q_WOmega K))
  have sq : cofRep.obj K ◁ cofRep.map f ≫ cofRepπ.app K ▷ cofRep.obj Y =
      cofRepπ.app K ▷ cofRep.obj X ≫ K ◁ cofRep.map f := whisker_exchange (cofRepπ.app K : cofRep.obj K ⟶ K) (cofRep.map f)
  have h2 : WJp p (cofRepπ.app K ▷ cofRep.obj X ≫ K ◁ cofRep.map f) := by
    rw [← sq]; exact (WJp p).comp_mem _ _ h1 (hq Y)
  exact (WJp p).of_precomp _ _ (hq X) h2

variable {p}

/-- **The `ω`-representative of `HA ∧ QE` is `J_p`-fibrant** for a `p`-local ring `A`. -/
theorem homology_jpLocal {A : Type} [CommRing A] (hA : PLocalCoef p A) (E : SymmetricSpectrum) :
    (Jp p).rlp (terminal.from (omegaRep.obj (Spec.HA A ⊗ cofRep.obj E))) := by
  refine (rlp_genJp_terminal_iff_smul p _).2 ⟨⟨omegaRep_levelKan _, omegaRep_omega _⟩, fun s q => ?_⟩
  exact module_smul_bijective (M := Spec.H A q E) hA s.1 s.2.1 s.2.2

/-- **Homology with `p`-local coefficients inverts every `p`-local equivalence**, in every degree. -/
theorem hmapA_bijective_of_WJp {A : Type} [CommRing A] (hA : PLocalCoef p A) (i : ℤ) {E E' : SymmetricSpectrum}
    (f : E ⟶ E') (hf : WJp p f) : Function.Bijective (Spec.hmapA A i f) := by
  have hw : WOmega (Spec.HA A ◁ cofRep.map f) :=
    WOmega_of_WJp_of_local p _ (whiskerHom_WJp p (Spec.HA A) f hf) (homology_jpLocal hA E) (homology_jpLocal hA E')
  exact Hom.trueGroups_bij _ hw i

/-- The same, for `R = ℤ_(p)`. -/
theorem hmapA_bijective_of_WJp_R [Fact p.Prime] (i : ℤ) {E E' : SymmetricSpectrum} (f : E ⟶ E') (hf : WJp p f) :
    Function.Bijective (Spec.hmapA (StableAdams.ArithmeticFractureSquare.PLocal.R p) i f) :=
  hmapA_bijective_of_WJp (plocal_R p) i f hf

end StableAdams.PLocalPicardGroup.InvertibleSpectra
