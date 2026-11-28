module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.CentralFactorization
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.FiberExactSequenceUniverseZero
import StableAdams.AlgebraicTopology.GammaSpace.SegalSpectrum.Cofibrant
import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyPullback.LevelFibrationLowDegrees
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.NonpositiveComparison
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Homology.StableGroupsLocal
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Connectivity
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.PositiveHomotopyGroup
import StableAdams.AlgebraicTopology.Localization.Spectra.FiveLemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalenceOfFibrant
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.NaiveStableGroups
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnitCounit
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The central replacement of `E = kuLoc 𝒫_p` over `HR(ℤ_(p))`: homotopy groups and the rank-cartesian square

Notation of `centralFact`: `V E --ι--> LE --π--> LH_R` is the central factorization of
`V f ≫ j_H` (`f = rank ≫ coef`), `e₀ = η ≫ U ι`.

* `omC := ω(V coef) : LHℤ ⟶ LH_R`, **`omC_WJp`** (`V_coef_WJp`);
* `stabFact`: the stable `(J.rlp.llp, J.rlp)` factorization `V E --i₁--> E₁ --π₁--> LHℤ` of
  `V(rank) ≫ j_{Hℤ}`; **`thetaS`**: a lift `E₁ ⟶ LE` over `ω` with `i₁ ≫ θ = ι` (**`thetaS_WJp`**);
* the strict fibres `P₁ = E₁ ×_{LHℤ} ∗`, `P₂ = LE ×_{LH_R} ∗`, the fibre map `aF`, the cofibre map `dF`;
  **`dF_WJp`** (cofibre comparisons `cofiberComparisonInput`, `cofiberComparisonInputP`) and
  **`aF_WJp`** (`SymFiveP.WJp_of_cofiberMap`);
* `P₁` is `J_p`-fibrant (**`P1_jpFibrant`**: its groups are those of the rank fibre of `E`, `p`-local by `isLocal_kuLoc_pos`), so `aF` is a `π_*`-isomorphism;
* **`LEc_neg`**, **`centralπ_zero`**, **`e₀_pos`**: `π_q(U LE) = 0` for `q < 0`, `π₀(U π)` is bijective, `π_q(e₀)` is
  bijective for `q ≥ 1`;
* **`kSup_neg`**, **`aSup_zero`**, **`eSup_pos`** and **`isRankCartesian_sup`**: the triple `(k, a, e)`
  satisfies the hypotheses of `isRankCartesian_of_pos_pU` and its rank square is homotopy cartesian (`E ≃ C`).
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
  StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.HZ.Postnikov StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.ArithmeticFractureSquare.ModP

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

/-! ### Strict fibres under `U` -/

/-- **`U` of the strict fibre of a symmetric map is the strict fibre of its image.** -/
theorem forgetSeq_fib_isPullback {E B : SymmetricSpectrum} (q : E ⟶ B) :
    IsPullback (forgetSeq.map (pullback.fst q (spBasePt B))) (Spectrum.toZero _) (forgetSeq.map q)
      (Spectrum.fromZero _) := by
  have := forgetSeqAdj.rightAdjoint_preservesLimits
  have hT := isZero_forgetSeq_terminal (terminalIsTerminal (C := SymmetricSpectrum))
  exact IsPullback.of_iso ((IsPullback.of_hasPullback q (spBasePt B)).map forgetSeq)
    (Iso.refl _) (Iso.refl _) (hT.isTerminal.uniqueUpToIso Spectrum.isTerminalZero) (Iso.refl _)
    (by simp) (Spectrum.isTerminalZero.hom_ext _ _) (by simp) (hT.eq_of_src _ _)

theorem levelFib_of_J {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q) :
    Spectrum.IsLevelFibration (forgetSeq.map q) := fun n => ((rlp_genJ_iff q).1 hq).1 n

theorem sub_of_bij' {A B : Type*} (f : A → B) (hf : Function.Bijective f) [Subsingleton A] : Subsingleton B :=
  ⟨fun x y => by
    obtain ⟨x, rfl⟩ := hf.2 x
    obtain ⟨y, rfl⟩ := hf.2 y
    rw [Subsingleton.elim x y]⟩

variable (p : ℕ) [Fact p.Prime]

/-! ### The coefficient map of the stable models -/

/-- `ω(V coef) : LHℤ ⟶ LH_R`. -/
abbrev omC : LHM ℤ ⟶ LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p) := omegaRep.map (forgetSeqLeft.map (coefMap (coefP p)))

theorem jHM_omC : jHM ℤ ≫ omC p = forgetSeqLeft.map (coefMap (coefP p)) ≫ jHM (StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
  (omegaRepη.naturality _).symm

theorem omC_WJp : WJp p (omC p) := by
  have h1 : WJp p (jHM ℤ) := WOmega_le_WJp p _ (omegaRepη_WOmega _)
  have h2 : WJp p (jHM ℤ ≫ omC p) := by
    rw [jHM_omC]
    exact (WJp p).comp_mem _ _ (V_coef_WJp p) (WOmega_le_WJp p _ (omegaRepη_WOmega _))
  exact (WJp p).of_precomp _ _ h1 h2

theorem spBasePt_omC : spBasePt (LHM ℤ) ≫ omC p = spBasePt _ :=
  (CofRed.isInitial_of_isTerminal terminalIsTerminal).hom_ext _ _

/-! ### The stable factorization of the integral rank and the lift `θ` -/

/-- `V(rank) ≫ j_{Hℤ} : V E ⟶ LHℤ`. -/
abbrev gZ : forgetSeqLeft.obj (kuLoc (pUFunctor p)) ⟶ LHM ℤ :=
  forgetSeqLeft.map (kuLocToHZ (pUFunctor p)) ≫ jHM ℤ

theorem gZ_omC : gZ p ≫ omC p = gSup p := by
  rw [Category.assoc, jHM_omC, ← Category.assoc, ← Functor.map_comp]

/-- The stable factorization `V E --i₁--> E₁ --π₁--> LHℤ`. -/
abbrev stabFact : MapFactorizationData J.rlp.llp J.rlp (gZ p) :=
  (functorialFactorizationData J.rlp.llp J.rlp).factorizationData (gZ p)

/-- `E₁`. -/
abbrev E1 : SymmetricSpectrum := (stabFact p).Z

theorem stabι_WOmega : WOmega (stabFact p).i := (llp_rlp_genJ_le_cof_inf_WOmega _ (stabFact p).hi).2

theorem E1_fib : J.rlp (terminal.from (E1 p)) := by
  have h := J.rlp.comp_mem _ _ (stabFact p).hp (omegaRep_rlp _)
  rwa [Subsingleton.elim ((stabFact p).p ≫ terminal.from _) (terminal.from (E1 p))] at h

theorem stab_llp_central : (Jp p).rlp.llp (stabFact p).i := fun _ _ q hq =>
  (stabFact p).hi q (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hq)

theorem sq_cond : (centralFact p).i ≫ (centralFact p).p = (stabFact p).i ≫ ((stabFact p).p ≫ omC p) := by
  rw [(centralFact p).fac, ← Category.assoc, (stabFact p).fac, gZ_omC]

/-- **The lift `θ : E₁ ⟶ LE`** of the central factorization along the stable one. -/
def thetaS : E1 p ⟶ LEc p :=
  haveI := stab_llp_central p _ (centralFact p).hp
  (CommSq.mk (sq_cond p)).lift

theorem thetaS_fac_left : (stabFact p).i ≫ thetaS p = (centralFact p).i := by
  have := stab_llp_central p _ (centralFact p).hp
  exact (CommSq.mk (sq_cond p)).fac_left

theorem thetaS_fac_right : thetaS p ≫ (centralFact p).p = (stabFact p).p ≫ omC p := by
  have := stab_llp_central p _ (centralFact p).hp
  exact (CommSq.mk (sq_cond p)).fac_right

theorem thetaS_WJp : WJp p (thetaS p) :=
  (WJp p).of_precomp _ _ (WOmega_le_WJp p _ (stabι_WOmega p)) (by rw [thetaS_fac_left]; exact centralι_WJp p)

/-! ### Fibres and cofibres -/

/-- `P₁ = E₁ ×_{LHℤ} ∗`. -/
abbrev P1 : SymmetricSpectrum := pullback (stabFact p).p (spBasePt (LHM ℤ))
/-- `P₂ = LE ×_{LH_R} ∗`. -/
abbrev P2 : SymmetricSpectrum := pullback (centralFact p).p (spBasePt (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)))

/-- The fibre map `P₁ ⟶ P₂`. -/
abbrev aF : P1 p ⟶ P2 p :=
  pullback.lift (pullback.fst _ _ ≫ thetaS p) (pullback.snd _ _) (by
    rw [Category.assoc, thetaS_fac_right, ← Category.assoc, pullback.condition, Category.assoc, spBasePt_omC])

/-- The cofibre `C₁ = E₁ ⊔_{P₁} ∗`. -/
abbrev C1 : SymmetricSpectrum :=
  pushout (pullback.fst (stabFact p).p (spBasePt (LHM ℤ))) (pullback.snd (stabFact p).p (spBasePt (LHM ℤ)))
/-- The cofibre `C₂ = LE ⊔_{P₂} ∗`. -/
abbrev C2 : SymmetricSpectrum :=
  pushout (pullback.fst (centralFact p).p (spBasePt (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))))
    (pullback.snd (centralFact p).p (spBasePt (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))))

/-- The cofibre map `C₁ ⟶ C₂`. -/
abbrev dF : C1 p ⟶ C2 p :=
  pushout.desc (thetaS p ≫ pushout.inl _ _) (pushout.inr _ _) (by
    have e1 : pullback.fst _ _ ≫ thetaS p = aF p ≫ pullback.fst _ _ := (pullback.lift_fst _ _ _).symm
    have e2 : pullback.snd (stabFact p).p (spBasePt (LHM ℤ)) = aF p ≫ pullback.snd _ _ :=
      (pullback.lift_snd _ _ _).symm
    rw [← Category.assoc, e1, Category.assoc, pushout.condition, ← Category.assoc, ← e2])

theorem dF_cc : dF p ≫ cofiberComparison (centralFact p).p = cofiberComparison (stabFact p).p ≫ omC p := by
  apply pushout.hom_ext
  · simp only [cofiberComparison, pushout.inl_desc_assoc, pushout.inl_desc, Category.assoc, thetaS_fac_right]
  · simp only [cofiberComparison, pushout.inr_desc_assoc, pushout.inr_desc, spBasePt_omC]

theorem dF_WJp : WJp p (dF p) :=
  (WJp p).of_postcomp _ _ (cofiberComparisonInputP p _ (centralFact p).hp) (by
    rw [dF_cc]
    exact (WJp p).comp_mem _ _ (WOmega_le_WJp p _ (cofiberComparisonInput _ (stabFact p).hp)) (omC_WJp p))

/-- **The fibre map is a `p`-local equivalence.** -/
theorem aF_WJp : WJp p (aF p) :=
  SymFiveP.WJp_of_cofiberMap p
    (levelMono_of_isPullback_terminal terminalIsTerminal (IsPullback.of_hasPullback _ _))
    (levelMono_of_isPullback_terminal terminalIsTerminal (IsPullback.of_hasPullback _ _))
    (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _) terminalIsTerminal terminalIsTerminal
    (aF p) (thetaS p) (dF p) (pullback.lift_fst _ _ _) (pushout.inl_desc _ _ _).symm (thetaS_WJp p) (dF_WJp p)

/-! ### Homotopy of `E₁`, `LHℤ` and `P₁` -/

/-- `u_E := η ≫ U i₁ : E ⟶ U E₁`. -/
abbrev uE : kuLoc (pUFunctor p) ⟶ forgetSeq.obj (E1 p) := forgetSeqAdj.unit.app _ ≫ forgetSeq.map (stabFact p).i

theorem uE_stable : Spectrum.IsStableWeakEquivalence (uE p) :=
  (UnitAsm.derivedUnit_iff _ (E1_fib p) _ (stabι_WOmega p)).1 (VUEquiv.derivedUnit_cofibrant (nabla_strictCof _))

theorem uE_bij (q : ℤ) : Function.Bijective (Spectrum.stableHomotopyGroupMap (uE p) q) :=
  (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (uE_stable p) q

theorem uE_square : uE p ≫ forgetSeq.map (stabFact p).p = kuLocToHZ (pUFunctor p) ≫ unitHM ℤ := by
  have h1 : forgetSeq.map (stabFact p).i ≫ forgetSeq.map (stabFact p).p =
      forgetSeq.map (forgetSeqLeft.map (kuLocToHZ (pUFunctor p))) ≫ forgetSeq.map (jHM ℤ) := by
    rw [← Functor.map_comp, ← Functor.map_comp, (stabFact p).fac]
  have h2 : kuLocToHZ (pUFunctor p) ≫ forgetSeqAdj.unit.app _ =
      forgetSeqAdj.unit.app _ ≫ forgetSeq.map (forgetSeqLeft.map (kuLocToHZ (pUFunctor p))) :=
    forgetSeqAdj.unit.naturality (kuLocToHZ (pUFunctor p))
  change (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (stabFact p).i) ≫ forgetSeq.map (stabFact p).p =
    kuLocToHZ (pUFunctor p) ≫ (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (jHM ℤ))
  rw [Category.assoc, h1]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ forgetSeq.map (jHM ℤ)) h2.symm)).trans
    (Category.assoc _ _ _)

theorem LHM_sub (M : Type) [AddCommGroup M] (q : ℤ) (hq : q ≠ 0) :
    Subsingleton ((forgetSeq.obj (LHM M)).stableHomotopyGroup q) := by
  have := sub_HR M q hq
  exact (piHMEquiv M q).symm.toEquiv.subsingleton

theorem E1_neg (q : ℤ) (hq : q < 0) : Subsingleton ((forgetSeq.obj (E1 p)).stableHomotopyGroup q) := by
  have := sub_of_isZero (isZero_stableHomotopyGroup_kuLoc (pUFunctor p) q hq)
  exact sub_of_bij' _ (uE_bij p q)

theorem stabπ_zero : Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (stabFact p).p) 0) := by
  have hc := comp_fun_eq (uE p) (forgetSeq.map (stabFact p).p) _ (uE_square p) 0
  have hr := comp_fun_eq (kuLocToHZ (pUFunctor p)) (unitHM ℤ) _ rfl 0
  have hb : Function.Bijective (⇑(Spectrum.stableHomotopyGroupMap (forgetSeq.map (stabFact p).p) 0) ∘
      ⇑(Spectrum.stableHomotopyGroupMap (uE p) 0)) := by
    rw [hc, ← hr]
    exact ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (unitHM_stable ℤ) 0).comp (kuLocToHZ_pU_bij p)
  exact (Function.Bijective.of_comp_iff _ (uE_bij p 0)).1 hb

theorem P1_le_zero (r : ℤ) (hr : r ≤ 0) : Subsingleton ((forgetSeq.obj (P1 p)).stableHomotopyGroup r) :=
  fibA_le_zero (forgetSeq.map (stabFact p).p) (levelFib_of_J _ (stabFact p).hp) _
    (forgetSeq_fib_isPullback _) (E1_neg p) (LHM_sub ℤ) (stabπ_zero p) r hr

theorem fst1_pos (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (pullback.fst (stabFact p).p (spBasePt (LHM ℤ)))) q) :=
  fibIncl_bij _ (levelFib_of_J _ (stabFact p).hp) _ (forgetSeq_fib_isPullback _) q
    (LHM_sub ℤ q (by omega)) (LHM_sub ℤ (q + 1) (by omega))

theorem smul_bij_of_isLocal {M : Type*} [AddCommGroup M]
    (h : StableAdams.ArithmeticFractureSquare.LocalizationCalculus.IsLocal (StableAdams.ArithmeticFractureSquare.ArithmeticFracture.SP p) M)
    (s : ℕ) (hs : 0 < s) (hsp : Nat.Coprime s p) : Function.Bijective (fun m : M => s • m) := by
  have hnd : ¬ (p : ℤ) ∣ (s : ℤ) := fun hd =>
    ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).1 hsp.symm) (Int.natCast_dvd_natCast.1 hd)
  have := h (s : ℤ) ⟨by exact_mod_cast hs, hnd⟩
  simpa only [natCast_zsmul] using this

theorem P1_smul (s : ℕ) (hs : 0 < s) (hsp : Nat.Coprime s p) (q : ℤ) :
    Function.Bijective (fun x : (forgetSeq.obj (P1 p)).stableHomotopyGroup q => s • x) := by
  rcases le_or_gt q 0 with hq | hq
  · have := P1_le_zero p q hq
    exact smul_bijective_of_subsingleton _ s
  · have e : (kuLoc (pUFunctor p)).stableHomotopyGroup q ≃+ (forgetSeq.obj (P1 p)).stableHomotopyGroup q :=
      (AddEquiv.ofBijective (Spectrum.stableHomotopyGroupMap (uE p) q).hom (uE_bij p q)).trans
        (AddEquiv.ofBijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (pullback.fst _ _)) q).hom
          (fst1_pos p q (by omega))).symm
    exact smul_bijective_of_addEquiv e s
      (smul_bij_of_isLocal p (isLocal_kuLoc_pos p q (by omega)) s hs hsp)

theorem P1_jpFibrant : (Jp p).rlp (terminal.from (P1 p)) := by
  have hJ : J.rlp (terminal.from (P1 p)) := by
    have := MorphismProperty.pullback_snd (P := J.rlp) (stabFact p).p (spBasePt (LHM ℤ)) (stabFact p).hp
    rwa [terminal.hom_ext (pullback.snd (stabFact p).p (spBasePt (LHM ℤ))) (terminal.from _)] at this
  exact (rlp_genJp_terminal_iff_smul p _).2
    ⟨(rlp_genJ_terminal_iff_omega _).1 hJ, fun s q => P1_smul p s.1 s.2.1 s.2.2 q⟩

theorem P2_jpFibrant : (Jp p).rlp (terminal.from (P2 p)) := by
  have := MorphismProperty.pullback_snd (P := (Jp p).rlp) (centralFact p).p
    (spBasePt (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) (centralFact p).hp
  rwa [terminal.hom_ext (pullback.snd (centralFact p).p (spBasePt (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))))
    (terminal.from _)] at this

/-- **The fibre map is bijective on every `π_q`.** -/
theorem aF_bij (q : ℤ) : Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (aF p)) q) :=
  (ConcreteCategory.isIso_iff_bijective _).1
    ((WJp_iff_piSeq_of_rlp_terminal p (aF p) (P1_jpFibrant p) (P2_jpFibrant p)).1 (aF_WJp p) q)

/-! ### Homotopy of the central replacement `LE` -/

theorem centralFib_lev : Spectrum.IsLevelFibration (forgetSeq.map (centralFact p).p) :=
  levelFib_of_J _ (MorphismProperty.antitone_rlp (J_le_Jp' p) _ (centralFact p).hp)

theorem P2_le_zero (r : ℤ) (hr : r ≤ 0) : Subsingleton ((forgetSeq.obj (P2 p)).stableHomotopyGroup r) := by
  have := P1_le_zero p r hr
  exact sub_of_bij' _ (aF_bij p r)

/-- **`π_q(U LE) = 0` for `q < 0`.** -/
theorem LEc_neg (q : ℤ) (hq : q < 0) : Subsingleton ((forgetSeq.obj (LEc p)).stableHomotopyGroup q) := by
  have := P2_le_zero p q hq.le
  have := LHM_sub (StableAdams.ArithmeticFractureSquare.PLocal.R p) q hq.ne
  exact exact_subsingleton (fib_exact₁ _ (centralFib_lev p) _ (forgetSeq_fib_isPullback _) q)
    (fun a => by rw [Subsingleton.elim a 0, map_zero]) (fun _ => Subsingleton.elim _ _)

/-- **`π₀(U π) : π₀(U LE) ⟶ π₀(U LH_R)` is bijective.** -/
theorem centralπ_zero : Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (centralFact p).p) 0) := by
  have := P2_le_zero p 0 le_rfl
  have := P2_le_zero p (0 - 1) (by norm_num)
  refine ⟨exact_injective_of_subsingleton (g := (Spectrum.stableHomotopyGroupMap (forgetSeq.map (centralFact p).p) 0).hom)
    (fib_exact₁ _ (centralFib_lev p) _ (forgetSeq_fib_isPullback _) 0)
    (fun a => by rw [Subsingleton.elim a 0, map_zero]), fun y => ?_⟩
  exact ((fib_exact₂ _ (centralFib_lev p) _ (forgetSeq_fib_isPullback _) 0) y).1 (Subsingleton.elim _ _)

theorem e₀_eq : e₀ p = uE p ≫ forgetSeq.map (thetaS p) := by
  change forgetSeqAdj.unit.app _ ≫ forgetSeq.map (centralFact p).i =
    (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (stabFact p).i) ≫ forgetSeq.map (thetaS p)
  rw [Category.assoc, ← Functor.map_comp, thetaS_fac_left]

/-- **`π_q(e₀)` is bijective for every `q ≥ 1`.** -/
theorem e₀_pos (q : ℤ) (hq : 1 ≤ q) : Function.Bijective (Spectrum.stableHomotopyGroupMap (e₀ p) q) := by
  have hf2 : Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map
      (pullback.fst (centralFact p).p (spBasePt (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))))) q) :=
    fibIncl_bij _ (centralFib_lev p) _ (forgetSeq_fib_isPullback _) q
      (LHM_sub _ q (by omega)) (LHM_sub _ (q + 1) (by omega))
  have hab : forgetSeq.map (aF p) ≫ forgetSeq.map (pullback.fst _ _) =
      forgetSeq.map (pullback.fst (stabFact p).p (spBasePt (LHM ℤ))) ≫ forgetSeq.map (thetaS p) := by
    rw [← Functor.map_comp, ← Functor.map_comp, pullback.lift_fst]
  have hc1 := comp_fun_eq _ _ _ hab q
  have hc2 := comp_fun_eq (forgetSeq.map (pullback.fst (stabFact p).p (spBasePt (LHM ℤ))))
    (forgetSeq.map (thetaS p)) _ rfl q
  have hθ : Function.Bijective (⇑(Spectrum.stableHomotopyGroupMap (forgetSeq.map (thetaS p)) q) ∘
      ⇑(Spectrum.stableHomotopyGroupMap (forgetSeq.map (pullback.fst (stabFact p).p (spBasePt (LHM ℤ)))) q)) := by
    rw [hc2, ← hc1]
    exact hf2.comp (aF_bij p q)
  have hθ' := (Function.Bijective.of_comp_iff _ (fst1_pos p q hq)).1 hθ
  have hc3 := comp_fun_eq (uE p) (forgetSeq.map (thetaS p)) _ (e₀_eq p).symm q
  rw [← hc3]
  exact hθ'.comp (uE_bij p q)

/-! ### The hypotheses of `isRankCartesian_of_pos_pU` and the rank-cartesian square -/

/-- **The spectrum `k` is connective.** -/
theorem kSup_neg (q : ℤ) (hq : q < 0) : Subsingleton ((kSup p : Spectrum.{0}).stableHomotopyGroup q) := by
  have := LEc_neg p q hq
  exact (kSupPiEquiv p q).toEquiv.subsingleton

/-- **`π₀(a)` is bijective.** -/
theorem aSup_zero : Function.Bijective (Spectrum.stableHomotopyGroupMap (aSup p : (kSup p : Spectrum.{0}) ⟶ Hp p) 0) :=
  (bijective_aSup_iff p 0).2 (centralπ_zero p)

/-- **`π_q(e)` is bijective for every `q ≥ 1`.** -/
theorem eSup_pos (q : ℤ) (hq : 1 ≤ q) :
    Function.Bijective (Spectrum.stableHomotopyGroupMap (eSup p : (kuLoc (pUFunctor p) : Spectrum.{0}) ⟶ (kSup p : Spectrum.{0})) q) :=
  (bijective_eSup_iff p q).2 (e₀_pos p q hq)

/-- **The actual geometric `p`-local rank square of the triple `(k, a, e)` is homotopy cartesian** (`E ≃ C`). -/
theorem isRankCartesian_sup : IsRankCartesian (coefP p) (aSup p) (eSup p) (eSup_aSup p) :=
  isRankCartesian_of_pos_pU (c := coefP p) (a := aSup p) (hk := kSup_neg p) (ha0 := aSup_zero p) (p := p)
    (e := eSup p) (w := eSup_aSup p)
    (hpos := fun q hq => (rankPbCmp_pos_iff (coefP p) (aSup p) (eSup p) (eSup_aSup p) q hq).2 (eSup_pos p q hq))

end StableAdams.AlgebraicPermutativeCategories.RankLocal
