module

public import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.Stage
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.FibrantReplacementSequence
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.FilteredColimit.SequentialLevelEquivalence
public import StableAdams.RingTheory.Localization.Int.AtPrime
import StableAdams.AlgebraicTopology.Localization.Spectra.Telescope.SequentialColimit
import StableAdams.AlgebraicTopology.Spectra.Sequential.SequentialColimitHomotopy
import StableAdams.AlgebraicTopology.Spectra.Symmetric.FiniteCell.FilteredColimitLifting
import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.UniversePolymorphic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.JCofibration
import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.FibrantScalarInvertible
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Free.SuspensionShift.CircleInverse
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Basic
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.OmegaSpectrum
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The localization theorem: the strict prime-to-`p` telescope computes `π_* ⊗ ℤ_(p)`

For a cofibrant `Y`, with the telescope `Q` and the `J`-fibrant replacement sequence
(`FiltRep.repC`, `repc`, `repg`) with `J`-fibrant colimit `T` (`repColim_fibrant`):

* `ColimProp` (jointly surjective cocone, identifications realized at a later stage) and **`colimProp_fwd`**,
  **`colimProp_bwd`**: transfer along objectwise bijective natural maps;
* the cocone `φ k : Q k ⟶ T` (`φ_w`, `φ_nat`), **`φ0_WJp`**: `Y ⟶ T` is a `p`-local equivalence (`seq_ι_WJp`, `repColim_WOmega`);
* **`colimProp_tel`**: the true stable groups `π_q(U jRep φ k)` satisfy `ColimProp` (`stable_surj`,
  `stable_eventually` on the level-monic replacement `seqRep`, through `seqRepπ_levelW`,
  `FilteredRLP.rlp_colimMap`, `jRepη`);
* **`tel_isLocalizedModule'`**: `π_q(U jRep φ 0) : π_q(U jRep Y) → π_q(U jRep T)` is
  `IsLocalizedModule (Ideal.span {p}).primeCompl`; **`T_jpFibrant`**: `T` is `J_p`-fibrant.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
  StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal.TelColim

open TelStage StableSum TelAlg StableAdams.ConnectiveComplexKTheory.SymStab.FiltRep StableAdams.ConnectiveComplexKTheory.SymStab.RelCell
open StableAdams.SectionedFibrationClassification.SymSp.ProjLevel

/-! ### Transfer of the colimit properties -/

section Transfer

/-- A jointly surjective cocone whose identifications are realized at a later stage. -/
def ColimProp {A : ℕ ⥤ AddCommGrpCat.{0}} {C : AddCommGrpCat.{0}} (ℓ : ∀ k, A.obj k ⟶ C) : Prop :=
  (∀ y : C, ∃ (k : ℕ) (x : A.obj k), ℓ k x = y) ∧
    (∀ (k : ℕ) (x x' : A.obj k), ℓ k x = ℓ k x' → ∃ (j : ℕ) (a : k ⟶ j), A.map a x = A.map a x')

variable {A A' : ℕ ⥤ AddCommGrpCat.{0}} {C C' : AddCommGrpCat.{0}} (ℓ : ∀ k, A.obj k ⟶ C)
  (ℓ' : ∀ k, A'.obj k ⟶ C') (α : A ⟶ A') (hα : ∀ k, Function.Bijective (α.app k)) (β : C ⟶ C')
  (hβ : Function.Bijective β) (sq : ∀ k (x : A.obj k), ℓ' k (α.app k x) = β (ℓ k x))

include hα hβ sq in
theorem colimProp_fwd (h : ColimProp ℓ) : ColimProp ℓ' := by
  refine ⟨fun y' => ?_, fun k x' x'' hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hβ.2 y'
    obtain ⟨k, x, rfl⟩ := h.1 y
    exact ⟨k, α.app k x, sq k x⟩
  · obtain ⟨x1, rfl⟩ := (hα k).2 x'
    obtain ⟨x2, rfl⟩ := (hα k).2 x''
    rw [sq, sq] at hx
    obtain ⟨j, a, ha⟩ := h.2 k x1 x2 (hβ.1 hx)
    refine ⟨j, a, ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← α.naturality, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ha]

include hα hβ sq in
theorem colimProp_bwd (h : ColimProp ℓ') : ColimProp ℓ := by
  refine ⟨fun y => ?_, fun k x x' hx => ?_⟩
  · obtain ⟨k, x', hx'⟩ := h.1 (β y)
    obtain ⟨x, rfl⟩ := (hα k).2 x'
    refine ⟨k, x, ?_⟩
    exact hβ.1 ((sq k x).symm.trans hx')
  · have hx' : ℓ' k (α.app k x) = ℓ' k (α.app k x') := by rw [sq, sq, hx]
    obtain ⟨j, a, ha⟩ := h.2 k _ _ hx'
    refine ⟨j, a, (hα j).1 ?_⟩
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, α.naturality, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ha]

end Transfer

/-! ### The telescope colimit -/

section Tel

set_option linter.unusedSectionVars false

variable (p : ℕ) [Fact p.Prime] {Y : SymmetricSpectrum} (hY : genI.rlp.llp (initial.to Y))

/-- The `J`-fibrant replacement sequence of the telescope. -/
abbrev Cs : ℕ ⥤ SymmetricSpectrum := Functor.ofSequence (repg (tr p hY))

/-- **The telescope colimit `T`** (`J`-fibrant). -/
abbrev T : SymmetricSpectrum := colimit (Cs p hY)

/-- The comparison `Q ⟶ Cs`. -/
abbrev σ : Q p hY ⟶ Cs p hY := seqMap (tr p hY) (repg (tr p hY)) (repc (tr p hY)) (rep_comm (tr p hY))

/-- The cocone `φ k : Q k ⟶ T`. -/
abbrev φ (k : ℕ) : (Q p hY).obj k ⟶ T p hY := (σ p hY).app k ≫ colimit.ι (Cs p hY) k

theorem φ_nat {i j : ℕ} (hij : i ≤ j) : (Q p hY).map (homOfLE hij) ≫ φ p hY j = φ p hY i := by
  rw [← Category.assoc, (σ p hY).naturality, Category.assoc, colimit.w]

theorem T_fib : J.rlp (terminal.from (T p hY)) := repColim_fibrant (tr p hY)

/-- **`Y ⟶ T` is a `p`-local equivalence.** -/
theorem φ0_WJp : WJp p (φ p hY 0) := by
  have h0 := seq_ι_WJp p (Q p hY) (Q_map_WJp p hY)
  have hc : WJp p (colimMap (σ p hY)) := WOmega_le_WJp p _ (repColim_WOmega (tr p hY))
  have e : colimit.ι (Q p hY) 0 ≫ colimMap (σ p hY) = φ p hY 0 := ι_colimMap _ _
  rw [← e]
  exact (WJp p).comp_mem _ _ h0 hc

theorem R_levelMono : ∀ {i j : ℕ} (a : i ⟶ j), levelMono ((seqRep (Cs p hY)).map a) := by
  intro i j a
  have hij : i ≤ j := leOfHom a
  rw [Subsingleton.elim a (homOfLE hij)]
  induction j, hij using Nat.le_induction with
  | base => intro n; rw [show homOfLE (le_refl i) = 𝟙 i from rfl, CategoryTheory.Functor.map_id]; exact inferInstance
  | succ j hij ih =>
    intro n
    rw [show homOfLE (Nat.le_succ_of_le hij) = homOfLE hij ≫ homOfLE (Nat.le_succ j) from rfl, Functor.map_comp]
    have h1 := ih (homOfLE hij) n
    have h2 : Mono ((levF n).map ((seqRep (Cs p hY)).map (homOfLE (Nat.le_succ j)))) := by
      rw [Functor.ofSequence_map_homOfLE_succ]; exact seqTr_levelMono (Cs p hY) j n
    change Mono ((levF n).map _) at h1 ⊢
    rw [Functor.map_comp]
    exact mono_comp _ _

theorem colimProp_R (q : ℤ) : ColimProp (A := seqRep (Cs p hY) ⋙ piSeq q)
    (C := (piSeq q).obj (colimit (seqRep (Cs p hY)))) (fun k => (piSeq q).map (colimit.ι (seqRep (Cs p hY)) k)) := by
  have hc := isColimitOfPreserves forgetSeq (colimit.isColimit (seqRep (Cs p hY)))
  have hD : ∀ (n : ℕ) ⦃i j : ℕ⦄ (f : i ⟶ j),
      Mono (PtSSet.toSSet.map (((seqRep (Cs p hY) ⋙ forgetSeq).map f).f n)) :=
    fun n i j f => R_levelMono p hY f n
  exact ⟨fun y => SeqColimPi.stable_surj hD hc q y, fun k x x' h => SeqColimPi.stable_eventually hD hc q k x x' h⟩

theorem levelW_colimMap_seqRepπ : levelW (colimMap (seqRepπ (Cs p hY))) :=
  ((levelF_levelW_iff _).2 ((rlp_genI_iff _).1
    (StableAdams.FiniteCellSpectra.FilteredRLP.rlp_colimMap (seqRepπ (Cs p hY)) (seqRepπ_rlp (Cs p hY))))).2

theorem colimProp_Cn (q : ℤ) : ColimProp (A := Cs p hY ⋙ piSeq q) (C := (piSeq q).obj (T p hY))
    (fun k => (piSeq q).map (colimit.ι (Cs p hY) k)) :=
  colimProp_fwd _ _ (Functor.whiskerRight (seqRepπ (Cs p hY)) (piSeq q))
    (fun k => (ConcreteCategory.isIso_iff_bijective _).1 (isIso_piSeq_of_levelW (seqRepπ_levelW _ k) q))
    ((piSeq q).map (colimMap (seqRepπ (Cs p hY))))
    ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_piSeq_of_levelW (levelW_colimMap_seqRepπ p hY) q))
    (fun k x => by
      change (piSeq q).map _ ((piSeq q).map _ x) = (piSeq q).map _ ((piSeq q).map _ x)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ι_colimMap])
    (colimProp_R p hY q)

/-- `π_q(jη)` on the replacement sequence. -/
def jα (q : ℤ) : Cs p hY ⋙ piSeq q ⟶ Cs p hY ⋙ jRep ⋙ piSeq q where
  app k := (piSeq q).map (jRepη.app ((Cs p hY).obj k))
  naturality i j f := by
    change (piSeq q).map _ ≫ (piSeq q).map _ = (piSeq q).map _ ≫ (piSeq q).map (jRep.map _)
    rw [← Functor.map_comp, ← Functor.map_comp, jη_nat]

theorem colimProp_Cj (q : ℤ) : ColimProp (A := Cs p hY ⋙ jRep ⋙ piSeq q) (C := (piSeq q).obj (jRep.obj (T p hY)))
    (fun k => (piSeq q).map (jRep.map (colimit.ι (Cs p hY) k))) :=
  colimProp_fwd _ _ (jα p hY q)
    (fun k => piSeq_bij_of_WOmega_fib _ (jη_WOmega _) (repC_rlp (tr p hY) k) (jRep_rlp _) q)
    ((piSeq q).map (jRepη.app (T p hY)))
    (piSeq_bij_of_WOmega_fib _ (jη_WOmega _) (T_fib p hY) (jRep_rlp _) q)
    (fun k x => by
      change (piSeq q).map _ ((piSeq q).map _ x) = (piSeq q).map _ ((piSeq q).map _ x)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        jη_nat])
    (colimProp_Cn p hY q)

/-- `π_q(U jRep σ)`. -/
def tα (q : ℤ) : A p hY q ⟶ Cs p hY ⋙ jRep ⋙ piSeq q where
  app k := (piSeq q).map (jRep.map ((σ p hY).app k))
  naturality i j f := by
    change (piSeq q).map (jRep.map _) ≫ (piSeq q).map (jRep.map _) =
      (piSeq q).map (jRep.map _) ≫ (piSeq q).map (jRep.map _)
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, (σ p hY).naturality]

theorem σ_WOmega (k : ℕ) : WOmega ((σ p hY).app k) := by
  change WOmega (repc (tr p hY) k)
  exact llp_rlp_genJ_le_WOmega _ (repc_llp (tr p hY) k)

/-- **The true stable groups of the telescope have the colimit properties along `φ`.** -/
theorem colimProp_tel (q : ℤ) : ColimProp (A := A p hY q) (C := (piSeq q).obj (jRep.obj (T p hY)))
    (fun k => (piSeq q).map (jRep.map (φ p hY k))) :=
  colimProp_bwd _ _ (tα p hY q) (fun k => jbij_of_WOmega _ (σ_WOmega p hY k) q) (𝟙 _)
    Function.bijective_id
    (fun k x => by
      change (piSeq q).map _ ((piSeq q).map _ x) = (piSeq q).map _ x
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp])
    (colimProp_Cj p hY q)

theorem hℓ (q : ℤ) (k j : ℕ) (a : k ⟶ j) (x : (A p hY q).obj k) :
    (piSeq q).map (jRep.map (φ p hY j)) ((A p hY q).map a x) = (piSeq q).map (jRep.map (φ p hY k)) x := by
  change (piSeq q).map _ ((piSeq q).map (jRep.map ((Q p hY).map a)) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp,
    Subsingleton.elim a (homOfLE (leOfHom a)), φ_nat]

/-- **The localization theorem**: `π_q(U jRep Y) → π_q(U jRep T)` along `φ 0` is the localization at `(p)`. -/
theorem tel_isLocalizedModule' (q : ℤ) :
    IsLocalizedModule (Ideal.span {(p : ℤ)}).primeCompl
      (((piSeq q).map (jRep.map (φ p hY 0))).hom.toIntLinearMap.comp
        (eqv p hY q 0).toAddMonoidHom.toIntLinearMap) :=
  tel_isLocalizedModule p (A p hY q) (eqv p hY q) (he p hY q)
    (fun k => (piSeq q).map (jRep.map (φ p hY k))) (hℓ p hY q) (colimProp_tel p hY q).1 (colimProp_tel p hY q).2

/-- **`T` is `J_p`-fibrant.** -/
theorem T_jpFibrant : (Jp p).rlp (terminal.from (T p hY)) := by
  refine (rlp_genJp_terminal_iff_smul p _).2 ⟨(rlp_genJ_terminal_iff_omega _).1 (T_fib p hY), fun s q => ?_⟩
  have hb := piSeq_bij_of_WOmega_fib _ (jη_WOmega (T p hY)) (T_fib p hY) (jRep_rlp _) q
  have hs := tel_smul_bijective p (A p hY q) (eqv p hY q) (he p hY q)
    (fun k => (piSeq q).map (jRep.map (φ p hY k))) (hℓ p hY q) (colimProp_tel p hY q).1 (colimProp_tel p hY q).2
    s.1 s.2.1 s.2.2
  let e := AddEquiv.ofBijective ((piSeq q).map (jRepη.app (T p hY))).hom hb
  have key : (fun x : (forgetSeq.obj (T p hY)).stableHomotopyGroup q => s.1 • x) =
      e.symm ∘ (fun y => s.1 • y) ∘ e := by
    funext x
    exact (e.symm_apply_apply (s.1 • x)).symm.trans (congrArg e.symm (map_nsmul e s.1 x))
  rw [key]
  exact e.symm.bijective.comp (hs.comp e.bijective)

end Tel

end StableAdams.AlgebraicPermutativeCategories.RankLocal.TelColim
