module

public import StableAdams.AlgebraicTopology.Localization.Spectra.EilenbergMacLane
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.RankPullback.Cospan
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Basic
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.LocalEquivalence
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StableWeakEquivalence
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.ModelStructure
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The actual geometric `p`-local rank data `k, a, e` with the literal rank square

`E = kuLoc 𝒫_p` (strictly cofibrant, `nabla_strictCof`), `H = HR(ℤ_(p))`, `f = kuLocToHZ ≫ coefMap (coefP p)`,
`V ⊣ U` the adjunction, `LH = omegaRep (V H)` (`J_p`-fibrant, `u_H : H ⟶ U LH` stable).

* **`centralFact`**: the functorial `(J_p.rlp.llp, J_p.rlp)` factorization of `V f ≫ j_H : V E ⟶ LH`,
  `V E --ι--> LE --π--> LH`; `ι ∈ W_{J_p}` (**`centralι_WJp`**):
  `LE` is the actual central (`p`-local) replacement of `V(kuLoc 𝒫_p)` over `LH`;
* `e₀ := η_E ≫ U ι : E ⟶ U LE` and the strict square **`e₀_square`**: `e₀ ≫ U π = f ≫ u_H`;
* `stFact`: the SpQ factorization `U π = c' ≫ t'` (`c'` trivial cofibration, `t'` fibration);
* **`kSup := H ×_{U LH} M'`** (the strict pullback of `t'` along `u_H` in `SpQ`), **`aSup`** its projection to
  `H`, **`eSup`** the induced map from `spQ E`, and **`eSup_aSup`**: `eSup ≫ aSup = rankQ 𝒫_p ≫ coefQ (coefP p)`,
  the literal rank square;
* **`kSup_fst_weak`**: `kSup ⟶ M'` is a stable weak equivalence (right properness of `SpQ`), `c'` is one, and
  **`eSup_fst`**: `eSup ≫ fst = e₀ ≫ c'`; hence **`bijective_eSup_iff`**: `π_q(eSup)` is bijective iff `π_q(e₀)` is.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra
  StableAdams.ConnectiveComplexKTheory.HZ StableAdams.ConnectiveComplexKTheory.HZ.Postnikov StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace StableAdams.ArithmeticFractureSquare.ModP

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory

variable (p : ℕ) [Fact p.Prime]

/-- `H = HR(ℤ_(p))`. -/
abbrev Hp : Spectrum.{0} := HR (StableAdams.ArithmeticFractureSquare.PLocal.R p)

/-- The actual integral rank followed by the coefficient map, `E ⟶ HR(ℤ_(p))`. -/
abbrev fSup : kuLoc (pUFunctor p) ⟶ Hp p := kuLocToHZ (pUFunctor p) ≫ coefMap (coefP p)

/-- `V f ≫ j_H : V E ⟶ LH`. -/
abbrev gSup : forgetSeqLeft.obj (kuLoc (pUFunctor p)) ⟶ LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p) :=
  forgetSeqLeft.map (fSup p) ≫ jHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)

/-- **The functorial central factorization of `V f ≫ j_H`.** -/
abbrev centralFact : MapFactorizationData (Jp p).rlp.llp (Jp p).rlp (gSup p) :=
  (functorialFactorizationData (Jp p).rlp.llp (Jp p).rlp).factorizationData (gSup p)

/-- The central replacement `LE`. -/
abbrev LEc : SymmetricSpectrum := (centralFact p).Z

theorem centralι_WJp : WJp p (centralFact p).i :=
  (llp_rlp_genJp_le_cof_inf_WJp p _ (centralFact p).hi).2

/-- `e₀ := η_E ≫ U ι : E ⟶ U LE`. -/
abbrev e₀ : kuLoc (pUFunctor p) ⟶ forgetSeq.obj (LEc p) :=
  forgetSeqAdj.unit.app _ ≫ forgetSeq.map (centralFact p).i

/-- **The strict square** `e₀ ≫ U π = f ≫ u_H`. -/
theorem e₀_square : e₀ p ≫ forgetSeq.map (centralFact p).p = fSup p ≫ unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p) := by
  have h1 : forgetSeq.map (centralFact p).i ≫ forgetSeq.map (centralFact p).p =
      forgetSeq.map (forgetSeqLeft.map (fSup p)) ≫ forgetSeq.map (jHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, (centralFact p).fac]
  have h2 : fSup p ≫ forgetSeqAdj.unit.app _ =
      forgetSeqAdj.unit.app _ ≫ forgetSeq.map (forgetSeqLeft.map (fSup p)) :=
    forgetSeqAdj.unit.naturality (fSup p)
  change (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (centralFact p).i) ≫ forgetSeq.map (centralFact p).p =
    fSup p ≫ (forgetSeqAdj.unit.app _ ≫ forgetSeq.map (jHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)))
  rw [Category.assoc, h1]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ forgetSeq.map (jHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) h2.symm)).trans
    (Category.assoc _ _ _)

/-- The `SpQ` factorization `U π = c' ≫ t'`. -/
abbrev stFact : MapFactorizationData (trivialCofibrations SpQ.{0}) (fibrations SpQ.{0})
    (spQMap (forgetSeq.map (centralFact p).p)) := stF.factorizationData (spQMap (forgetSeq.map (centralFact p).p))

/-- **The spectrum** `k := H ×_{U LH} M'`. -/
abbrev kSup : SpQ.{0} := pullback (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)))

/-- **The rank map** `a : k ⟶ spQ (HR(ℤ_(p)))`. -/
abbrev aSup : kSup p ⟶ spQ (HR (StableAdams.ArithmeticFractureSquare.PLocal.R p)) :=
  pullback.snd (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)))

theorem e_cond : (spQMap (e₀ p) ≫ (stFact p).i) ≫ (stFact p).p =
    spQMap (fSup p) ≫ spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)) := by
  rw [Category.assoc, (stFact p).fac]
  exact e₀_square p

/-- **The comparison** `e : spQ (kuLoc 𝒫_p) ⟶ k`. -/
abbrev eSup : spQ (kuLoc (pUFunctor p)) ⟶ kSup p :=
  pullback.lift (spQMap (e₀ p) ≫ (stFact p).i) (spQMap (fSup p)) (e_cond p)

/-- **The literal rank square.** -/
theorem eSup_aSup : eSup p ≫ aSup p = rankQ (pUFunctor p) ≫ coefQ (coefP p) :=
  pullback.lift_snd _ _ _

theorem eSup_fst : eSup p ≫ pullback.fst (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) = spQMap (e₀ p) ≫ (stFact p).i :=
  pullback.lift_fst _ _ _

/-- **`k ⟶ M'` is a stable weak equivalence** (right properness of `SpQ`). -/
theorem kSup_fst_weak :
    Spectrum.IsStableWeakEquivalence ((pullback.fst (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) :
      kSup p ⟶ (stFact p).Z) : (kSup p : Spectrum.{0}) ⟶ ((stFact p).Z : Spectrum.{0})) := by
  have : WeakEquivalence (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) :=
    (weakEquivalence_iff_stable _).2 (unitHM_stable _)
  have : Fibration (stFact p).p := (fibration_iff _).2 (stFact p).hp
  have h := ProperModelDerivedPullback.IsRightProper.weakEquivalence_of_isPullback
    (IsPullback.of_hasPullback (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)))).flip
  exact (weakEquivalence_iff_stable _).1 h

theorem stFact_i_weak : Spectrum.IsStableWeakEquivalence ((stFact p).i : (forgetSeq.obj (LEc p) : Spectrum.{0}) ⟶ _) :=
  (weakEquivalence_iff_stable _).1 ((weakEquivalence_iff _).2 (stFact p).hi.2)

/-- **`π_q(e)` is bijective iff `π_q(e₀)` is.** -/
theorem bijective_eSup_iff (q : ℤ) :
    Function.Bijective (Spectrum.stableHomotopyGroupMap (eSup p : (kuLoc (pUFunctor p) : Spectrum.{0}) ⟶ (kSup p : Spectrum.{0})) q) ↔
      Function.Bijective (Spectrum.stableHomotopyGroupMap (e₀ p) q) := by
  have h1 := (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (kSup_fst_weak p) q
  have h2 := (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (stFact_i_weak p) q
  have e : Spectrum.stableHomotopyGroupMap (eSup p : (kuLoc (pUFunctor p) : Spectrum.{0}) ⟶ (kSup p : Spectrum.{0})) q ≫
      Spectrum.stableHomotopyGroupMap (pullback.fst (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) : kSup p ⟶ (stFact p).Z) q =
      Spectrum.stableHomotopyGroupMap (e₀ p) q ≫ Spectrum.stableHomotopyGroupMap ((stFact p).i) q := by
    have h := congrArg (fun φ : (kuLoc (pUFunctor p) : Spectrum.{0}) ⟶ ((stFact p).Z : Spectrum.{0}) =>
      Spectrum.stableHomotopyGroupMap φ q) (eSup_fst p)
    exact (Spectrum.stableHomotopyGroupMap_comp _ _ q).symm.trans (h.trans (Spectrum.stableHomotopyGroupMap_comp _ _ q))
  constructor
  · intro h
    have hc : Function.Bijective (Spectrum.stableHomotopyGroupMap (e₀ p) q ≫ Spectrum.stableHomotopyGroupMap ((stFact p).i) q) := by
      rw [← e]; exact h1.comp h
    exact (Function.Bijective.of_comp_iff' h2 _).1 hc
  · intro h
    have hc : Function.Bijective (Spectrum.stableHomotopyGroupMap (eSup p : (kuLoc (pUFunctor p) : Spectrum.{0}) ⟶ (kSup p : Spectrum.{0})) q ≫
        Spectrum.stableHomotopyGroupMap (pullback.fst (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) : kSup p ⟶ (stFact p).Z) q) := by
      rw [e]; exact h2.comp h
    exact (Function.Bijective.of_comp_iff' h1 _).1 hc

/-- `π_q(k) ≅ π_q(U LE)` along the zigzag `k ⟶ M' ⟵ U LE`. -/
def kSupPiEquiv (q : ℤ) : (kSup p : Spectrum.{0}).stableHomotopyGroup q ≃+
    (forgetSeq.obj (LEc p)).stableHomotopyGroup q :=
  (AddEquiv.ofBijective (Spectrum.stableHomotopyGroupMap (pullback.fst (stFact p).p
      (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) : kSup p ⟶ (stFact p).Z) q).hom
      ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (kSup_fst_weak p) q)).trans
    (AddEquiv.ofBijective (Spectrum.stableHomotopyGroupMap ((stFact p).i) q).hom
      ((RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (stFact_i_weak p) q)).symm

/-- **`π_q(a)` is bijective iff `π_q(U π)` is.** -/
theorem bijective_aSup_iff (q : ℤ) :
    Function.Bijective (Spectrum.stableHomotopyGroupMap (aSup p : (kSup p : Spectrum.{0}) ⟶ Hp p) q) ↔
      Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (centralFact p).p) q) := by
  have hf := (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (kSup_fst_weak p) q
  have hc := (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (stFact_i_weak p) q
  have hu := (RelativeCategoryHammocks.isStableWeakEquivalence_iff_bijective _).1 (unitHM_stable (StableAdams.ArithmeticFractureSquare.PLocal.R p)) q
  have sq : Spectrum.stableHomotopyGroupMap (pullback.fst (stFact p).p (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) :
        kSup p ⟶ (stFact p).Z) q ≫ Spectrum.stableHomotopyGroupMap ((stFact p).p : ((stFact p).Z : Spectrum.{0}) ⟶ _) q =
      Spectrum.stableHomotopyGroupMap (aSup p : (kSup p : Spectrum.{0}) ⟶ Hp p) q ≫
        Spectrum.stableHomotopyGroupMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)) q := by
    have h := congrArg (fun φ : (kSup p : Spectrum.{0}) ⟶ (forgetSeq.obj (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) =>
      Spectrum.stableHomotopyGroupMap φ q) (pullback.condition (f := (stFact p).p)
        (g := spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))))
    exact (Spectrum.stableHomotopyGroupMap_comp _ _ q).symm.trans (h.trans (Spectrum.stableHomotopyGroupMap_comp _ _ q))
  have fc : Spectrum.stableHomotopyGroupMap ((stFact p).i : (forgetSeq.obj (LEc p) : Spectrum.{0}) ⟶ _) q ≫
      Spectrum.stableHomotopyGroupMap ((stFact p).p : ((stFact p).Z : Spectrum.{0}) ⟶ _) q =
      Spectrum.stableHomotopyGroupMap (forgetSeq.map (centralFact p).p) q := by
    have h := congrArg (fun φ : (forgetSeq.obj (LEc p) : Spectrum.{0}) ⟶ (forgetSeq.obj (LHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) =>
      Spectrum.stableHomotopyGroupMap φ q) (stFact p).fac
    exact (Spectrum.stableHomotopyGroupMap_comp _ _ q).symm.trans h
  have ht : Function.Bijective (Spectrum.stableHomotopyGroupMap ((stFact p).p : ((stFact p).Z : Spectrum.{0}) ⟶ _) q) ↔
      Function.Bijective (Spectrum.stableHomotopyGroupMap (forgetSeq.map (centralFact p).p) q) := by
    rw [← fc]
    exact (Function.Bijective.of_comp_iff _ hc).symm
  rw [← ht]
  constructor
  · intro ha
    have : Function.Bijective (Spectrum.stableHomotopyGroupMap (pullback.fst (stFact p).p
        (spQMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p))) : kSup p ⟶ (stFact p).Z) q ≫
        Spectrum.stableHomotopyGroupMap ((stFact p).p : ((stFact p).Z : Spectrum.{0}) ⟶ _) q) := by
      rw [sq]; exact hu.comp ha
    exact (Function.Bijective.of_comp_iff _ hf).1 this
  · intro ht'
    have : Function.Bijective (Spectrum.stableHomotopyGroupMap (aSup p : (kSup p : Spectrum.{0}) ⟶ Hp p) q ≫
        Spectrum.stableHomotopyGroupMap (unitHM (StableAdams.ArithmeticFractureSquare.PLocal.R p)) q) := by
      rw [← sq]; exact ht'.comp hf
    exact (Function.Bijective.of_comp_iff' hu _).1 this

end StableAdams.AlgebraicPermutativeCategories.RankLocal
