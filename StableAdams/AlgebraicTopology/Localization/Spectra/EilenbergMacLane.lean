module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.OmegaSpectrumReplacement
public import StableAdams.RingTheory.Localization.Int.AtPrime
public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.LeftAdjoint
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.TypeStar
public import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.Cofibrant
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
public import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.OmegaSpectrum
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PositiveStableHomotopy
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnitCounit
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Prime-to-`p` integers act bijectively on the homotopy of `HM`

For an abelian group `M` on which every positive integer prime to `p` acts bijectively, and the actual
Eilenberg–MacLane spectrum `HM = ∇Γ(M)`:

* `LHM M := omegaRep (V HM)`, `jHM M : V HM ⟶ LHM M` (functorial `Ω`-replacement, `J`-fibrant, `W_Ω`);
* **`unitHM_stable`**: the adjunct `HM ⟶ U(LHM M)` is a stable weak equivalence (`HM` strictly cofibrant by `nabla_strictCof`; derived unit `VUEquiv.derivedUnit_cofibrant`, `UnitAsm.derivedUnit_iff`);
  **`piHMEquiv`**: `π_q(HM) ≃+ π_q(U LHM M)`;
* **`smul_bijective_HM`**: every prime-to-`p` integer acts bijectively on every `π_q(HM)`
  (`isZero_stableHomotopyGroup_gammaSpace_of_pos`, `isZero_stableHomotopyGroup_nabla`, `stablePiZeroAddEquivHM`);
* **`smul_bijective_R`**: the hypothesis on `M` holds for `M = ℤ_(p) = PLocal.R p`.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab
  StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (M : Type) [AddCommGroup M]

/-- The actual symmetric stable model of `HM`: the functorial `Ω`-replacement of `V(HM)`. -/
abbrev LHM : SymmetricSpectrum := omegaRep.obj (forgetSeqLeft.obj (gammaSpace M).nabla)

/-- Its unit. -/
abbrev jHM : forgetSeqLeft.obj (gammaSpace M).nabla ⟶ LHM M := omegaRepη.app _

/-- The adjunct `HM ⟶ U(LHM M)`. -/
abbrev unitHM : (gammaSpace M).nabla ⟶ forgetSeq.obj (LHM M) := forgetSeqAdj.unit.app _ ≫ forgetSeq.map (jHM M)

/-- **The adjunct `HM ⟶ U(LHM M)` is a stable weak equivalence** (`HM` is strictly cofibrant, `nabla_strictCof`). -/
theorem unitHM_stable : Spectrum.IsStableWeakEquivalence (unitHM M) :=
  (UnitAsm.derivedUnit_iff _ (omegaRep_rlp _) (jHM M) (omegaRepη_WOmega _)).1
    (VUEquiv.derivedUnit_cofibrant (nabla_strictCof (gammaSpace M)))

/-- `π_q(HM) ≃+ π_q(U LHM M)`. -/
def piHMEquiv (q : ℤ) : (gammaSpace M).nabla.stableHomotopyGroup q ≃+
    (forgetSeq.obj (LHM M)).stableHomotopyGroup q :=
  AddEquiv.ofBijective (Spectrum.stableHomotopyGroupMap (unitHM M) q).hom
    ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (unitHM_stable M) q)

theorem smul_bijective_of_addEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (s : ℕ)
    (h : Function.Bijective (fun a : A => s • a)) : Function.Bijective (fun b : B => s • b) := by
  have key : (fun b : B => s • b) = e ∘ (fun a : A => s • a) ∘ e.symm := by
    funext b
    simp [map_nsmul]
  rw [key]
  exact e.bijective.comp (h.comp e.symm.bijective)

theorem smul_bijective_of_subsingleton (A : Type*) [AddCommGroup A] [Subsingleton A] (s : ℕ) :
    Function.Bijective (fun a : A => s • a) :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun b => ⟨b, Subsingleton.elim _ _⟩⟩

variable {M}

/-- **Prime-to-`p` integers act bijectively on every `π_q(HM)`.** -/
theorem smul_bijective_HM (p : ℕ) (hM : ∀ s : ℕ, 0 < s → Nat.Coprime s p → Function.Bijective (fun m : M => s • m))
    (s : ℕ) (hs : 0 < s) (hsp : Nat.Coprime s p) (q : ℤ) :
    Function.Bijective (fun x : (gammaSpace M).nabla.stableHomotopyGroup q => s • x) := by
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have := (AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla (gammaSpace M) q hq))
    exact smul_bijective_of_subsingleton _ s
  · exact smul_bijective_of_addEquiv (StableAdams.ConnectiveComplexKTheory.HZ.stablePiZeroAddEquivHM M).symm s (hM s hs hsp)
  · have := (AddCommGrpCat.isZero_iff_subsingleton.1
      (StableAdams.ConnectiveComplexKTheory.HZ.isZero_stableHomotopyGroup_gammaSpace_of_pos M q hq))
    exact smul_bijective_of_subsingleton _ s

variable (p : ℕ) [Fact p.Prime]

/-- **Prime-to-`p` integers act bijectively on `ℤ_(p)`.** -/
theorem smul_bijective_R (s : ℕ) (_hs : 0 < s) (hsp : Nat.Coprime s p) :
    Function.Bijective (fun m : StableAdams.ArithmeticFractureSquare.PLocal.R p => s • m) := by
  have hmem : (s : ℤ) ∈ (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl := by
    change (s : ℤ) ∉ StableAdams.ArithmeticFractureSquare.PLocal.P p
    rw [StableAdams.ArithmeticFractureSquare.PLocal.P, Ideal.mem_span_singleton]
    intro h
    have h' : p ∣ s := by exact_mod_cast h
    have := Nat.Coprime.eq_one_of_dvd hsp.symm h'
    exact (Fact.out : p.Prime).one_lt.ne' this
  have hu : IsUnit (algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) s) :=
    IsLocalization.map_units (StableAdams.ArithmeticFractureSquare.PLocal.R p) ⟨(s : ℤ), hmem⟩
  have key : (fun m : StableAdams.ArithmeticFractureSquare.PLocal.R p => s • m) = fun m => algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) s * m := by
    funext m
    simp [nsmul_eq_mul]
  rw [key]
  convert (Units.mulLeft hu.unit).bijective using 1
  funext m
  simp

end StableAdams.AlgebraicPermutativeCategories.RankLocal
