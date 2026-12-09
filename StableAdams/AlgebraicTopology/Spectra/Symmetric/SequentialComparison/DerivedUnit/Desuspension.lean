module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.Suspension
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.SourceOfCofiberEquivalence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SequentialColimit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.UniversePolymorphic
import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.ZeroSpectrum
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.StableFibrationComparison
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.StablyTrivial
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.Cofiber.NaiveStableGroups
import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.FiveLemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.FiberSequence.QuotientStableEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sequential half of desuspending the derived unit

For a strict sequential spectrum `Y`, the actual pushout square `Y ⊗ * ⟶ C Y`, `Y ⊗ * ⟶ 0`, `Σ Y`
is compared with `U` of the fibre/cofibre square of a `J`-fibration `q : L_B ⟶ L_D` of symmetric
spectra: `L_A = L_B ×_{L_D} *`, `Q = L_B ⊔_{L_A} *` (the cofiber comparison square).

* `U_cofiberComparison_stable`: `U` of the cofiber comparison `Q ⟶ L_D` of a `J`-fibration is a
  stable weak equivalence (sequential fibre-quotient theorem);
* `fst_levelMono`: the fibre inclusion `L_A ⟶ L_B` is a level monomorphism;
* **`stable_unit_fib`**: given symmetric maps `k_A : V(Y ⊗ *) ⟶ L_A`, `k_B : V(C Y) ⟶ L_B`,
  `k_Q : V(Σ Y) ⟶ Q` compatible with the two squares, if the unit composites at `C Y` and at `Σ Y`
  (the latter followed by the comparison `Q ⟶ L_D`) are stable weak equivalences, so is the unit
  composite `Y ⊗ * ⟶ U V(Y ⊗ *) ⟶ U L_A` (fibre five lemma, `coneIncl_mono`).
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.UnitDesusp

open StableAdams.GammaSpaceHomotopyTheory (Spectrum PtSSet)
open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp

attribute [-instance] CategoryTheory.catToReflQuiver

lemma unit_nat {X X' : Spectrum.{0}} (f : X ⟶ X') :
    f ≫ forgetSeqAdj.unit.app X' = forgetSeqAdj.unit.app X ≫ forgetSeq.map (forgetSeqLeft.map f) :=
  forgetSeqAdj.unit.naturality f

/-- **`U` of the cofiber comparison of a `J`-fibration is a stable weak equivalence.** -/
theorem U_cofiberComparison_stable {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q) :
    Spectrum.IsStableWeakEquivalence (forgetSeq.map (cofiberComparison q)) := by
  have := forgetSeqAdj.rightAdjoint_preservesLimits
  have hT : IsTerminal (forgetSeq.obj (⊤_ SymmetricSpectrum)) :=
    (isZero_forgetSeq_terminal terminalIsTerminal).isTerminal
  have hlev : levelF q := ((rlp_genJ_iff q).1 hq).1
  have hp : StableAdams.GammaSpaceHomotopyTheory.Spectrum.IsLevelFibration (forgetSeq.map q) := fun n => hlev n
  have hpb := (IsPullback.of_hasPullback q (spBasePt B)).map forgetSeq
  have hpo := forgetSeq_isPushout (IsPushout.of_hasPushout (pullback.fst q (spBasePt B))
    (pullback.snd q (spBasePt B)))
  have hS := StableAdams.FiberQuotientStableEquivalence.sequential_level_fibration_stable_fiber_quotient _ _ _ _ _ _
    (forgetSeq.map (cofiberComparison q)) hT hp hpb hpo
    (by rw [← Functor.map_comp, cofiberComparison, pushout.inl_desc])
    (by rw [← Functor.map_comp, cofiberComparison, pushout.inr_desc])
  exact fun k => hS k

instance spBasePt_mono (B : SymmetricSpectrum) : Mono (spBasePt B) :=
  ⟨fun _ _ _ => terminalIsTerminal.hom_ext _ _⟩

/-- The fibre inclusion is a level monomorphism. -/
theorem fst_levelMono {E B : SymmetricSpectrum} (q : E ⟶ B) : levelMono (pullback.fst q (spBasePt B)) :=
  fun n => by
    have : (evSpectrum n).IsRightAdjoint := ⟨_, ⟨freeSpectrumAdj n⟩⟩
    have : Mono ((evSpectrum n).map (pullback.fst q (spBasePt B))) := inferInstance
    exact inferInstanceAs (Mono ((Under.forget _).map ((evSpectrum n).map (pullback.fst q (spBasePt B)))))

variable {Y : Spectrum.{0}} {LB LD : SymmetricSpectrum} (q : LB ⟶ LD)
  (kA : forgetSeqLeft.obj (Spectrum.tensor Y (𝟙_ SSet.{0})) ⟶ pullback q (spBasePt LD))
  (kB : forgetSeqLeft.obj (cone Y) ⟶ LB)
  (kQ : forgetSeqLeft.obj (susp Y) ⟶ pushout (pullback.fst q (spBasePt LD)) (pullback.snd q (spBasePt LD)))
  (hAB : forgetSeqLeft.map (coneIncl Y) ≫ kB = kA ≫ pullback.fst q (spBasePt LD))
  (hBQ : forgetSeqLeft.map (pushout.inr (toZ Y) (coneIncl Y)) ≫ kQ =
    kB ≫ pushout.inl (pullback.fst q (spBasePt LD)) (pullback.snd q (spBasePt LD)))

include hAB hBQ in
/-- **The sequential half of desuspension.** -/
theorem stable_unit_fib (hq : J.rlp q)
    (hb : Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app (cone Y) ≫ forgetSeq.map kB))
    (hd : Spectrum.IsStableWeakEquivalence
      (forgetSeqAdj.unit.app (susp Y) ≫ forgetSeq.map (kQ ≫ cofiberComparison q))) :
    Spectrum.IsStableWeakEquivalence
      (forgetSeqAdj.unit.app (Spectrum.tensor Y (𝟙_ SSet.{0})) ≫ forgetSeq.map kA) := by
  have : ∀ n, Mono (StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map
      ((forgetSeq.map (pullback.fst q (spBasePt LD))).f n)) :=
    forgetSeq_mono_level (fst_levelMono q)
  have hT : IsTerminal (forgetSeq.obj (⊤_ SymmetricSpectrum)) :=
    (isZero_forgetSeq_terminal terminalIsTerminal).isTerminal
  have hP₂ := (forgetSeq_isPushout (IsPushout.of_hasPushout (pullback.fst q (spBasePt LD))
    (pullback.snd q (spBasePt LD)))).flip
  have hd' : Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app (susp Y) ≫ forgetSeq.map kQ) := by
    rw [Functor.map_comp, ← Category.assoc] at hd
    exact Spectrum.IsStableWeakEquivalence.of_comp_left (U_cofiberComparison_stable q hq) hd
  have hc : Spectrum.IsStableWeakEquivalence (hT.from (Spectrum.zero : Spectrum.{0})) :=
    DerivedUnitTrivial.stable_of_zero _ SeqSusp.zero_isZero fun k =>
      StableAdams.GammaSpaceHomotopyTheory.StableHomotopyFiniteProducts.isZero_stableHomotopyGroup_of_isZero
        (isZero_forgetSeq_terminal terminalIsTerminal) k
  refine SeqFiveFib.stable_of_squareMap_fib (susp_isPushout Y) hP₂
    (forgetSeqAdj.unit.app _ ≫ forgetSeq.map kA) (forgetSeqAdj.unit.app _ ≫ forgetSeq.map kB)
    (hT.from _) (forgetSeqAdj.unit.app _ ≫ forgetSeq.map kQ) ?_ (hT.hom_ext _ _) ?_ ?_ hb hc hd'
  · have h1 := congrArg (· ≫ forgetSeq.map kB) (unit_nat (coneIncl Y))
    simp only [Category.assoc] at h1 ⊢
    rw [← Functor.map_comp, hAB, Functor.map_comp] at h1
    exact h1
  · exact (Spectrum.isInitialZero).hom_ext _ _
  · have h1 := congrArg (· ≫ forgetSeq.map kQ) (unit_nat (pushout.inr (toZ Y) (coneIncl Y)))
    simp only [Category.assoc] at h1 ⊢
    rw [← Functor.map_comp, hBQ, Functor.map_comp] at h1
    exact h1


omit kA kB kQ in
/-- The fibre of a `J`-fibration into a `J`-fibrant object is `J`-fibrant. -/
theorem fib_rlp (hq : J.rlp q) (hLD : J.rlp (terminal.from LD)) :
    J.rlp (terminal.from (pullback q (spBasePt LD))) := by
  have h1 : J.rlp (pullback.snd q (spBasePt LD)) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback q (spBasePt LD)) hq
  have : IsIso (terminal.from (⊤_ SymmetricSpectrum)) := by
    rw [show terminal.from (⊤_ SymmetricSpectrum) = 𝟙 _ from terminalIsTerminal.hom_ext _ _]
    infer_instance
  have h2 : J.rlp (pullback.snd q (spBasePt LD) ≫ terminal.from (⊤_ SymmetricSpectrum)) :=
    MorphismProperty.comp_mem _ _ _ h1 (MorphismProperty.rlp_of_isIso _ _)
  rwa [terminal.comp_from] at h2

include hAB hBQ in
/-- **Desuspension of the derived unit, sequential half**: under the two compatible squares, the
derived unit at `Y ⊗ *` holds as soon as the fibre map `k_A` is a stable equivalence. -/
theorem derivedUnit_tensor_of_fib (hq : J.rlp q) (hLD : J.rlp (terminal.from LD)) (hkA : WOmega kA)
    (hb : Spectrum.IsStableWeakEquivalence (forgetSeqAdj.unit.app (cone Y) ≫ forgetSeq.map kB))
    (hd : Spectrum.IsStableWeakEquivalence
      (forgetSeqAdj.unit.app (susp Y) ≫ forgetSeq.map (kQ ≫ cofiberComparison q))) :
    UnitAsm.DerivedUnit (Spectrum.tensor Y (𝟙_ SSet.{0})) :=
  ⟨_, kA, fib_rlp q hq hLD, hkA, stable_unit_fib q kA kB kQ hAB hBQ hq hb hd⟩


/-! ### The construction from a `J`-fibrant replacement of `V(Σ Y)` -/

section Construction

variable (Y : Spectrum.{0})

/-- The `J`-fibrant replacement `V(Σ Y) ⟶ L_D`. -/
abbrev jD : forgetSeqLeft.obj (susp Y) ⟶ jRep.obj (forgetSeqLeft.obj (susp Y)) :=
  jRepη.app (forgetSeqLeft.obj (susp Y))

/-- The factorization `V(C Y) ⟶ L_B ⟶ L_D` of `V(C Y) ⟶ V(Σ Y) ⟶ L_D`. -/
abbrev fac : MorphismProperty.MapFactorizationData J.rlp.llp J.rlp
    (forgetSeqLeft.map (pushout.inr (toZ Y) (coneIncl Y)) ≫ jD Y) :=
  fJt.factorizationData _

/-- `V` of the zero spectrum is initial. -/
def vZeroInitial : IsInitial (forgetSeqLeft.obj (Spectrum.zero : Spectrum.{0})) :=
  have := forgetSeqAdj.leftAdjoint_preservesColimits
  Spectrum.isInitialZero.isInitialObj forgetSeqLeft _

/-- The terminal symmetric spectrum is initial. -/
def topInitial : IsInitial (⊤_ SymmetricSpectrum) := CofRed.isInitial_of_isTerminal terminalIsTerminal

lemma coneIncl_kB :
    (forgetSeqLeft.map (coneIncl Y) ≫ (fac Y).i) ≫ (fac Y).p =
      terminal.from _ ≫ spBasePt (jRep.obj (forgetSeqLeft.obj (susp Y))) := by
  rw [Category.assoc, (fac Y).fac, ← Category.assoc, ← Functor.map_comp,
    ← (susp_isPushout Y).w, Functor.map_comp, Category.assoc,
    (vZeroInitial).hom_ext (forgetSeqLeft.map (pushout.inl _ _) ≫ jD Y)
      ((vZeroInitial).to _ ≫ spBasePt _), ← Category.assoc]
  congr 1
  exact terminalIsTerminal.hom_ext _ _

/-- **The fibre map** `k_A : V(Y ⊗ *) ⟶ L_A = L_B ×_{L_D} *`. -/
def kAc : forgetSeqLeft.obj (Spectrum.tensor Y (𝟙_ SSet.{0})) ⟶
    pullback (fac Y).p (spBasePt (jRep.obj (forgetSeqLeft.obj (susp Y)))) :=
  pullback.lift (forgetSeqLeft.map (coneIncl Y) ≫ (fac Y).i) (terminal.from _) (coneIncl_kB Y)

lemma kAc_fst : forgetSeqLeft.map (coneIncl Y) ≫ (fac Y).i = kAc Y ≫ pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).symm

/-- The `V`-image of the suspension pushout. -/
lemma hPV : IsPushout (forgetSeqLeft.map (toZ Y)) (forgetSeqLeft.map (coneIncl Y))
    (forgetSeqLeft.map (pushout.inl (toZ Y) (coneIncl Y)))
    (forgetSeqLeft.map (pushout.inr (toZ Y) (coneIncl Y))) :=
  have := forgetSeqAdj.leftAdjoint_preservesColimits
  (susp_isPushout Y).map forgetSeqLeft

lemma kQ_cond :
    forgetSeqLeft.map (toZ Y) ≫ (vZeroInitial).to (pushout (pullback.fst (fac Y).p
      (spBasePt (jRep.obj (forgetSeqLeft.obj (susp Y))))) (pullback.snd _ _)) =
    forgetSeqLeft.map (coneIncl Y) ≫ (fac Y).i ≫ pushout.inl _ _ := by
  rw [← Category.assoc, kAc_fst, Category.assoc, pushout.condition, ← Category.assoc,
    (vZeroInitial).hom_ext ((vZeroInitial).to _) ((vZeroInitial).to (⊤_ SymmetricSpectrum) ≫
      (topInitial).to _), ← Category.assoc]
  congr 1
  · exact terminalIsTerminal.hom_ext _ _
  · exact (topInitial).hom_ext _ _

/-- The map `k_Q : V(Σ Y) ⟶ Q = L_B ⊔_{L_A} *`. -/
def kQc : forgetSeqLeft.obj (susp Y) ⟶ pushout (pullback.fst (fac Y).p
    (spBasePt (jRep.obj (forgetSeqLeft.obj (susp Y))))) (pullback.snd _ _) :=
  (hPV Y).desc _ _ (kQ_cond Y)

lemma kQc_inr : forgetSeqLeft.map (pushout.inr (toZ Y) (coneIncl Y)) ≫ kQc Y =
    (fac Y).i ≫ pushout.inl _ _ := (hPV Y).inr_desc _ _ _

lemma kQc_comp : kQc Y ≫ cofiberComparison (fac Y).p = jD Y := by
  refine (hPV Y).hom_ext ((vZeroInitial).hom_ext _ _) ?_
  rw [← Category.assoc, kQc_inr, Category.assoc, cofiberComparison, pushout.inl_desc, (fac Y).fac]

/-- **Desuspension of the derived unit, reduced to the fibre map.** If the derived units at `C Y` and
`Σ Y` hold and the fibre map `kAc Y` is a stable equivalence, the derived unit at `Y ⊗ *` holds. -/
theorem derivedUnit_tensor_of_susp (hC : UnitAsm.DerivedUnit (cone Y))
    (hS : UnitAsm.DerivedUnit (susp Y)) (hk : WOmega (kAc Y)) :
    UnitAsm.DerivedUnit (Spectrum.tensor Y (𝟙_ SSet.{0})) := by
  have hLD : J.rlp (terminal.from (jRep.obj (forgetSeqLeft.obj (susp Y)))) := jRep_rlp _
  have hLB : J.rlp (terminal.from (fac Y).Z) := by
    rw [← terminal.comp_from (fac Y).p]
    exact MorphismProperty.comp_mem _ _ _ (fac Y).hp hLD
  have hb := (UnitAsm.derivedUnit_iff (cone Y) hLB (fac Y).i
    (llp_rlp_genJ_le_WOmega _ (fac Y).hi)).1 hC
  have hd := (UnitAsm.derivedUnit_iff (susp Y) hLD (jD Y)
    (llp_rlp_genJ_le_WOmega _ (jRepη_llp _))).1 hS
  rw [← kQc_comp] at hd
  exact derivedUnit_tensor_of_fib (fac Y).p (kAc Y) (fac Y).i (kQc Y) (kAc_fst Y) (kQc_inr Y)
    (fac Y).hp hLD hk hb hd

end Construction

end StableAdams.ConnectiveComplexKTheory.SymStab.UnitDesusp
